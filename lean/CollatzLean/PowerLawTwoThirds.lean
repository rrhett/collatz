import CollatzLean.PowerLawDensity
import CollatzLean.H2Cycles

/-!
# CollatzLean.PowerLawTwoThirds

Formalization of **Theorem 42 (Unconditional $\Omega(N^{2/3})$ Power-Law Lower Bound in `k`-CC)**:
Extending Theorem 41 (`α = 1/2`, expanding-only mod 9) to **both expanding and shrinking**
primitive `k`-CC reverse maps modulo `81` (`L₁`–`L₄`, 46 maps including the 4 shrinking maps
`L2_d0_t0`, `L3_d0_t0`, `L4_d0_t0`, `L4_d1_t0`), mod-27 periodic integer weights in `[30, 71]`,
and exact geometric grid `r = 21/20` (`D = 64`, `S = 6`, `G0 = 1824`), we prove unconditionally
in pure Lean 4 Core (zero `Mathlib`, zero calculus, zero `sorry`s):

  `∃ C N0 : Nat, C > 0 ∧ ∀ N ≥ N0, C * (reachableCount N) ^ 3 ≥ N ^ 2`,

i.e. `|{1 ≤ k ≤ N : k ∈ ⋃ Aᵢ}| = Ω(N^(2/3))` (`α = 0.6667`, a major jump beyond Theorem 41's
`1/2` and Krasikov 1989's `0.4286`, incorporating negative-lag shrinking terms via a pure-`Nat`
boundary-excess certificate with a 26.27× margin).
-/

namespace CollatzLean.TwoThirds

open Classical

set_option maxRecDepth 10000

/-! ### 1. General Modulo-`M` Counting & Reachability Up to `G0 = 1824` -/

def G0 : Nat := 1824
def D : Nat := 64
def S : Nat := 6
def M81 : Nat := 81

/-- Mod-27 periodic weight vector (values in `[30, 71]`), extended to `r mod 81`. -/
def wt27List : List Nat :=
  [41, 31, 71, 32, 30, 47, 47, 30, 49, 39, 34, 43, 31, 34, 47, 40, 30, 57, 44, 32, 38, 34, 30, 51, 48, 31, 61]

def wt27 (r : Nat) : Nat := (wt27List.getD (r % 27) 30)

theorem wt27_le_71 (r : Nat) : wt27 r ≤ 71 := by
  have h : (List.range 27).all (fun i => decide (wt27 i ≤ 71)) = true := by decide
  have hr : r % 27 ∈ List.range 27 := List.mem_range.mpr (Nat.mod_lt r (by decide))
  have h1 := of_decide_eq_true (List.all_eq_true.mp h (r % 27) hr)
  simpa [wt27, Nat.mod_mod] using h1

theorem wt27_ge_30 (r : Nat) : 30 ≤ wt27 r := by
  have h : (List.range 27).all (fun i => decide (30 ≤ wt27 i)) = true := by decide
  have hr : r % 27 ∈ List.range 27 := List.mem_range.mpr (Nat.mod_lt r (by decide))
  have h1 := of_decide_eq_true (List.all_eq_true.mp h (r % 27) hr)
  simpa [wt27, Nat.mod_mod] using h1

/-- Number of reachable `k ∈ {1, ..., N}` with `k ≡ r (mod 81)`. -/
noncomputable def resCount81 (r N : Nat) : Nat :=
  countUpTo (fun k => ReachesZero k ∧ k % 81 = r) N

/-- Weighted count over residues `0..80`. -/
noncomputable def WCount81 (N : Nat) : Nat :=
  ((List.range 81).map fun r => wt27 r * resCount81 r N).sum

private theorem list_sum_indicator {M x : Nat} (hx : x < M) (f : Nat → Nat) :
    ((List.range M).map fun r => if x = r then f r else 0).sum = f x := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    cases Nat.lt_or_ge x M with
    | inl hlt =>
      have hne : ¬ (x = M) := by omega
      rw [ih hlt]
      simp only [hne, ↓reduceIte, Nat.add_zero]
    | inr hge =>
      have heq : x = M := by omega
      subst heq
      have hzero : ((List.range x).map fun r => if x = r then f r else 0).sum = 0 := by
        have hgen : ∀ (L : List Nat), (∀ r ∈ L, r < x) →
            (L.map fun r => if x = r then f r else 0).sum = 0 := by
          intro L hL
          induction L with
          | nil => rfl
          | cons a tl ihtl =>
            have hne : ¬ (x = a) := by have := hL a (List.mem_cons_self ..); omega
            rw [List.map_cons, List.sum_cons, ihtl (fun r hr => hL r (List.mem_cons_of_mem _ hr))]
            simp only [hne, ↓reduceIte]
        exact hgen (List.range x) (fun r hr => List.mem_range.mp hr)
      rw [hzero, Nat.zero_add]
      simp only [↓reduceIte]

theorem weightedCount_eq_WCount81 (N : Nat) :
    weightedCount (fun k => wt27 (k % 81)) ReachesZero N = WCount81 N := by
  induction N with
  | zero =>
    unfold WCount81 resCount81
    have h0 : ∀ (L : List Nat), (L.map fun r => wt27 r * countUpTo (fun k => ReachesZero k ∧ k % 81 = r) 0).sum = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, countUpTo, Nat.mul_zero, Nat.zero_add]
        exact ih
    rw [weightedCount, h0]
  | succ N ih =>
    rw [weightedCount, ih]
    unfold WCount81 resCount81
    have hsplit : ∀ (L : List Nat),
        (L.map fun r => wt27 r * countUpTo (fun k => ReachesZero k ∧ k % 81 = r) (N + 1)).sum =
        (L.map fun r => wt27 r * countUpTo (fun k => ReachesZero k ∧ k % 81 = r) N).sum +
        (L.map fun r => wt27 r * (if ReachesZero (N + 1) ∧ (N + 1) % 81 = r then 1 else 0)).sum := by
      intro L; induction L with
      | nil => rfl
      | cons a tl ihtl =>
        rw [List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, ihtl]
        have hstep : wt27 a * countUpTo (fun k => ReachesZero k ∧ k % 81 = a) (N + 1) =
            wt27 a * countUpTo (fun k => ReachesZero k ∧ k % 81 = a) N +
            wt27 a * (if ReachesZero (N + 1) ∧ (N + 1) % 81 = a then 1 else 0) := by
          rw [countUpTo, Nat.mul_add]
          apply congrArg (wt27 a * countUpTo (fun k => ReachesZero k ∧ k % 81 = a) N + ·)
          by_cases hc : ReachesZero (N + 1) ∧ (N + 1) % 81 = a
          · simp only [hc]
          · simp only [hc]
        omega
    rw [hsplit]
    apply congrArg (((List.range 81).map fun r => wt27 r * countUpTo (fun k => ReachesZero k ∧ k % 81 = r) N).sum + ·)
    by_cases hR : ReachesZero (N + 1)
    · simp only [hR, true_and, ↓reduceIte]
      have hrew : ((List.range 81).map fun r => wt27 r * if (N + 1) % 81 = r then 1 else 0) =
          ((List.range 81).map fun r => if (N + 1) % 81 = r then wt27 r else 0) := by
        apply List.map_congr_left
        intro r _
        split <;> simp
      rw [hrew, list_sum_indicator (Nat.mod_lt _ (by decide))]
    · simp only [hR, false_and, ↓reduceIte, Nat.mul_zero]
      have h0 : ∀ (L : List Nat), (L.map fun _ => (0 : Nat)).sum = 0 := by
        intro L; induction L with
        | nil => rfl
        | cons _ tl ihtl => simp [ihtl]
      exact (h0 (List.range 81)).symm

theorem WCount81_le_71_mul (N : Nat) : WCount81 N ≤ 71 * reachableCount N := by
  rw [← weightedCount_eq_WCount81]
  exact weightedCount_le_const_mul (fun k => wt27_le_71 (k % 81)) N

private theorem list_le_sum_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => cases h
  | cons x tl ih =>
    rw [List.sum_cons]
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)

theorem resCount81_le_WCount81 {r : Nat} (hr : r < 81) (N : Nat) : resCount81 r N ≤ WCount81 N := by
  unfold WCount81
  have hmem : wt27 r * resCount81 r N ∈ (List.range 81).map fun r => wt27 r * resCount81 r N :=
    List.mem_map_of_mem (List.mem_range.mpr hr)
  have h1 : resCount81 r N ≤ wt27 r * resCount81 r N :=
    Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0 < 30) (wt27_ge_30 r))
  exact Nat.le_trans h1 (list_le_sum_of_mem hmem)

/-- Exact count of `k ∈ {1, ..., N}` with `k ≡ r (mod 81)`. -/
def exactResCount81 (r N : Nat) : Nat :=
  let rPos := if r = 0 then 81 else r
  if N < rPos then 0 else (N - rPos) / 81 + 1

theorem countUpTo_mod81_eq {r : Nat} (hr : r < 81) (N : Nat) :
    countUpTo (fun k => k % 81 = r) N = exactResCount81 r N := by
  induction N with
  | zero =>
    unfold exactResCount81
    have hpos : 0 < (if r = 0 then 81 else r) := by split <;> omega
    simp only [countUpTo, hpos, ↓reduceIte]
  | succ N ih =>
    rw [countUpTo, ih]
    unfold exactResCount81
    dsimp only
    let rPos := if r = 0 then 81 else r
    have hrPos_bounds : 1 ≤ rPos ∧ rPos ≤ 81 := by dsimp [rPos]; split <;> omega
    have hrMod : rPos % 81 = r := by
      dsimp [rPos]; split
      · rename_i h0; subst h0; decide
      · exact Nat.mod_eq_of_lt hr
    have hite_eq :
        @ite Nat ((N + 1) % 81 = r) (Classical.propDecidable _) 1 0 =
        if (N + 1) % 81 = r then 1 else 0 := by
      by_cases hm : (N + 1) % 81 = r
      · simp only [hm, ↓reduceIte]
      · simp only [hm, ↓reduceIte]
    rw [hite_eq]
    change (if N < rPos then 0 else (N - rPos) / 81 + 1) +
        (if (N + 1) % 81 = r then 1 else 0) =
      if N + 1 < rPos then 0 else (N + 1 - rPos) / 81 + 1
    by_cases hlt1 : N + 1 < rPos
    · have hlt0 : N < rPos := by omega
      have hne : ¬ ((N + 1) % 81 = r) := by
        have hlt81 : N + 1 < 81 := by omega
        rw [Nat.mod_eq_of_lt hlt81]
        dsimp [rPos] at hlt1
        split at hlt1 <;> omega
      simp only [hlt0, hlt1, hne, ↓reduceIte]
    · by_cases heq : N + 1 = rPos
      · have hlt0 : N < rPos := by omega
        simp only [hlt0, heq, hrMod, Nat.sub_self, Nat.zero_div, Nat.zero_add,
          Nat.lt_irrefl, ↓reduceIte]
      · have hnot0 : ¬ (N < rPos) := by omega
        simp only [hnot0, hlt1, ↓reduceIte]
        have hsub : N + 1 - rPos = (N - rPos) + 1 := by omega
        rw [hsub]
        have hrem : ((N - rPos) + 1) % 81 = 0 ↔ (N + 1) % 81 = r := by
          have hadd : N + 1 = ((N - rPos) + 1) + rPos := by omega
          have hmod_rhs : (N + 1) % 81 = (((N - rPos) + 1) % 81 + r) % 81 := by
            rw [hadd, Nat.add_mod, hrMod]
          rw [hmod_rhs]
          have hlt : ((N - rPos) + 1) % 81 < 81 := Nat.mod_lt _ (by decide)
          constructor
          · intro h0; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hr]
          · intro h1; omega
        by_cases hm : (N + 1) % 81 = r
        · have h0 := hrem.mpr hm
          simp only [hm, ↓reduceIte]
          omega
        · have hne0 : ¬ (((N - rPos) + 1) % 81 = 0) := fun h => hm (hrem.mp h)
          simp only [hm, ↓reduceIte]
          omega

private theorem countUpTo_le_of_imp {P Q : Nat → Prop} (himp : ∀ k, 1 ≤ k → P k → Q k) (N : Nat) :
    countUpTo P N ≤ countUpTo Q N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    rw [countUpTo, countUpTo]
    by_cases hp : P (N + 1)
    · have hq := himp (N + 1) (by omega) hp
      simp only [hp, hq, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]; split <;> omega

/-- Trivial upper bound on `resCount81 r N` for ALL `N`. -/
theorem resCount81_le_div {r : Nat} (hr : r < 81) (N : Nat) :
    resCount81 r N ≤ N / 81 + 1 := by
  have h1 : resCount81 r N ≤ countUpTo (fun k => k % 81 = r) N :=
    countUpTo_le_of_imp (fun _ _ h => h.2) N
  rw [countUpTo_mod81_eq hr] at h1
  unfold exactResCount81 at h1
  dsimp only at h1
  by_cases hlt : N < (if r = 0 then 81 else r)
  · simp only [hlt, ↓reduceIte] at h1
    omega
  · simp only [hlt, ↓reduceIte] at h1
    have hsub : N - (if r = 0 then 81 else r) ≤ N := Nat.sub_le _ _
    have hdiv := Nat.div_le_div_right (c := 81) hsub
    omega

/-- Structurally-recursive binary-tree check that every `k ∈ [lo, lo + 2^d)` with `k ≤ G0` reaches `0`. -/
def checkReachesTree : Nat → Nat → Bool
  | 0, lo => decide (G0 < lo) || reachesOneFast 100 (8 * lo + 1)
  | d + 1, lo => checkReachesTree d lo && checkReachesTree d (lo + 2 ^ d)

theorem checkReachesTree_q1 : checkReachesTree 9 1 = true := by decide
theorem checkReachesTree_q2 : checkReachesTree 9 513 = true := by decide
theorem checkReachesTree_q3 : checkReachesTree 9 1025 = true := by decide
theorem checkReachesTree_q4 : checkReachesTree 9 1537 = true := by decide

theorem checkReachesTree_1824 : checkReachesTree 11 1 = true := by
  have h10a : checkReachesTree 10 1 = true := by
    rw [checkReachesTree]
    simp only [Nat.reducePow, Nat.reduceAdd, checkReachesTree_q1, checkReachesTree_q2, Bool.and_self]
  have h10b : checkReachesTree 10 1025 = true := by
    rw [checkReachesTree]
    simp only [Nat.reducePow, Nat.reduceAdd, checkReachesTree_q3, checkReachesTree_q4, Bool.and_self]
  rw [checkReachesTree]
  simp only [Nat.reducePow, Nat.reduceAdd, h10a, h10b, Bool.and_self]

private theorem checkReachesTree_sound : ∀ d lo, checkReachesTree d lo = true →
    ∀ k, lo ≤ k → k < lo + 2 ^ d → k ≤ G0 → reachesOneFast 100 (8 * k + 1) = true := by
  intro d
  induction d with
  | zero =>
    intro lo h k hk1 hk2 hkG
    have heq : k = lo := by simp at hk2; omega
    subst heq
    unfold checkReachesTree at h
    rw [Bool.or_eq_true] at h
    cases h with
    | inl hgt => have := of_decide_eq_true hgt; omega
    | inr hok => exact hok
  | succ d ih =>
    intro lo h k hk1 hk2 hkG
    unfold checkReachesTree at h
    rw [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    cases Nat.lt_or_ge k (lo + 2 ^ d) with
    | inl hlt => exact ih lo h.1 k hk1 hlt hkG
    | inr hge => exact ih (lo + 2 ^ d) h.2 k hge (by omega) hkG

private theorem reaches_one_in_floor_aux :
    ∀ t k x, InLayer 1 k x → iter collatzOdd t x = 1 → ReachesZero k := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro k x hx ht
    cases k with
    | zero => exact ⟨0, InFloor.zero⟩
    | succ k' =>
      have h1_L1 : InLayer 1 0 1 := ⟨0, by decide⟩
      have hge : forwardSteps (k' + 1) ≤ t := by
        cases Nat.lt_or_ge t (forwardSteps (k' + 1)) with
        | inl hlt =>
          cases t with
          | zero =>
            rw [iter_zero] at ht; rw [ht] at hx
            have := (inLayer_unique (by omega) (by omega) hx h1_L1).2
            omega
          | succ t' =>
            have hnot := forwardK_first_L1 hx (by omega : 0 < t' + 1) hlt 0
            rw [ht] at hnot
            exact absurd h1_L1 hnot
        | inr hge => exact hge
      let s := forwardSteps (k' + 1)
      have hs_pos : s ≥ 1 := forwardSteps_pos (k' + 1)
      have hy_L1 : InLayer 1 (forwardK (k' + 1)) (iter collatzOdd s x) := forwardK_hits_L1 hx
      have hy_reach : iter collatzOdd (t - s) (iter collatzOdd s x) = 1 := by
        rw [← iter_add]
        have : s + (t - s) = t := by omega
        rw [this]; exact ht
      rcases ih (t - s) (by omega) (forwardK (k' + 1)) (iter collatzOdd s x) hy_L1 hy_reach with ⟨i, hi⟩
      exact ⟨i + 1, InFloor.step hi ⟨by omega, rfl⟩⟩

theorem reachesZero_of_le_G0 {k : Nat} (hk1 : 1 ≤ k) (hkG : k ≤ G0) : ReachesZero k := by
  have hfast := checkReachesTree_sound 11 1 checkReachesTree_1824 k hk1 (by unfold G0 at hkG; omega) hkG
  rcases reachesOneFast_sound 100 (8 * k + 1) hfast with ⟨t, ht⟩
  have hL1 : InLayer 1 k (8 * k + 1) := by
    refine ⟨0, ?_⟩
    unfold layerNode layerPrincipal layerMod layerRes
    simp only [Nat.reduceAdd, Nat.reducePow, Nat.one_mod, ↓reduceIte]
  exact reaches_one_in_floor_aux t k (8 * k + 1) hL1 ht

/-- Exact lower bound on `resCount81 r N` for all `N ≤ G0`. -/
theorem exactResCount81_le_resCount81 {r N : Nat} (hr : r < 81) (hN : N ≤ G0) :
    exactResCount81 r N ≤ resCount81 r N := by
  rw [← countUpTo_mod81_eq hr]
  have heq : countUpTo (fun k => k % 81 = r) N = resCount81 r N := by
    unfold resCount81
    apply countUpTo_congr
    intro k hk1 hkN
    exact ⟨fun hmod => ⟨reachesZero_of_le_G0 hk1 (Nat.le_trans hkN hN), hmod⟩, fun h => h.2⟩
  rw [heq]
  exact Nat.le_refl _

/-! ### 2. The 46 Primitive `k`-CC Reverse Maps (`m ∈ {1..4}`, `a ≤ 14`, Including 4 Shrinking Maps) -/

structure PrimMap46 where
  m : Nat        -- layer 1, 2, 3, or 4
  param1 : Nat   -- `j` if `m = 1`, `t` if `m ≥ 2`
  param2 : Nat   -- `0` if `m = 1`, `d ∈ {0, 1}` if `m ≥ 2`
  a : Nat        -- exponent of 2 in numerator
  h : Int        -- signed constant term
  domR : Nat     -- domain residue mod `3^m`
  isShrink : Bool -- `true` iff shrinking (`2^a < 3^m`, negative lag `-shift`)
  shift : Nat    -- `d_f ∈ [1, D]` if expanding, `s_f ∈ [0, S]` if shrinking
deriving DecidableEq

def primMaps46 : List PrimMap46 := [
  ⟨1,  0, 0,  2,     0,  0, false,  2⟩, -- L1_j0
  ⟨1,  1, 0,  3,     1,  1, false,  7⟩, -- L1_j1
  ⟨1,  2, 0,  4,     2,  1, false, 12⟩, -- L1_j2
  ⟨1,  3, 0,  5,     6,  0, false, 17⟩, -- L1_j3
  ⟨1,  4, 0,  6,    10,  2, false, 21⟩, -- L1_j4
  ⟨1,  5, 0,  7,    26,  2, false, 26⟩, -- L1_j5
  ⟨1,  6, 0,  8,    42,  0, false, 31⟩, -- L1_j6
  ⟨1,  7, 0,  9,   106,  1, false, 36⟩, -- L1_j7
  ⟨1,  8, 0, 10,   170,  1, false, 41⟩, -- L1_j8
  ⟨1,  9, 0, 11,   426,  0, false, 46⟩, -- L1_j9
  ⟨1, 10, 0, 12,   682,  2, false, 51⟩, -- L1_j10
  ⟨1, 11, 0, 13,  1706,  2, false, 57⟩, -- L1_j11
  ⟨1, 12, 0, 14,  2730,  0, false, 64⟩, -- L1_j12
  ⟨2,  0, 0,  3,    -1,  8, true ,  0⟩, -- L2_d0_t0
  ⟨2,  1, 0,  5,     2,  5, false,  9⟩, -- L2_d0_t1
  ⟨2,  2, 0,  7,    14,  2, false, 19⟩, -- L2_d0_t2
  ⟨2,  3, 0,  9,    62,  8, false, 28⟩, -- L2_d0_t3
  ⟨2,  4, 0, 11,   254,  5, false, 38⟩, -- L2_d0_t4
  ⟨2,  5, 0, 13,  1022,  2, false, 47⟩, -- L2_d0_t5
  ⟨2,  0, 1,  4,     1,  5, false,  4⟩, -- L2_d1_t0
  ⟨2,  1, 1,  6,    10,  8, false, 14⟩, -- L2_d1_t1
  ⟨2,  2, 1,  8,    46,  2, false, 23⟩, -- L2_d1_t2
  ⟨2,  3, 1, 10,   190,  5, false, 33⟩, -- L2_d1_t3
  ⟨2,  4, 1, 12,   766,  8, false, 43⟩, -- L2_d1_t4
  ⟨2,  5, 1, 14,  3070,  2, false, 53⟩, -- L2_d1_t5
  ⟨3,  0, 0,  4,    -5,  2, true ,  3⟩, -- L3_d0_t0
  ⟨3,  1, 0,  6,    -2, 11, false,  6⟩, -- L3_d0_t1
  ⟨3,  2, 0,  8,    10, 20, false, 16⟩, -- L3_d0_t2
  ⟨3,  3, 0, 10,    58,  2, false, 25⟩, -- L3_d0_t3
  ⟨3,  4, 0, 12,   250, 11, false, 35⟩, -- L3_d0_t4
  ⟨3,  5, 0, 14,  1018, 20, false, 44⟩, -- L3_d0_t5
  ⟨3,  0, 1,  5,    -1, 11, false,  2⟩, -- L3_d1_t0
  ⟨3,  1, 1,  7,    14,  2, false, 11⟩, -- L3_d1_t1
  ⟨3,  2, 1,  9,    74, 20, false, 21⟩, -- L3_d1_t2
  ⟨3,  3, 1, 11,   314, 11, false, 30⟩, -- L3_d1_t3
  ⟨3,  4, 1, 13,  1274,  2, false, 40⟩, -- L3_d1_t4
  ⟨4,  0, 0,  5,   -19, 74, true ,  6⟩, -- L4_d0_t0
  ⟨4,  1, 0,  7,   -22, 47, false,  4⟩, -- L4_d0_t1
  ⟨4,  2, 0,  9,   -34, 20, false, 13⟩, -- L4_d0_t2
  ⟨4,  3, 0, 11,   -82, 74, false, 23⟩, -- L4_d0_t3
  ⟨4,  4, 0, 13,  -274, 47, false, 32⟩, -- L4_d0_t4
  ⟨4,  0, 1,  6,   -11, 47, true ,  1⟩, -- L4_d1_t0
  ⟨4,  1, 1,  8,    10, 74, false,  8⟩, -- L4_d1_t1
  ⟨4,  2, 1, 10,    94, 20, false, 18⟩, -- L4_d1_t2
  ⟨4,  3, 1, 12,   430, 47, false, 27⟩, -- L4_d1_t3
  ⟨4,  4, 1, 14,  1774, 74, false, 37⟩  -- L4_d1_t4
]

/-- Evaluation `k' = (2^a * k + h) / 3^m` as a `Nat`. -/
def evalMap46 (f : PrimMap46) (k : Nat) : Nat :=
  (((2 ^ f.a : Nat) : Int) * (k : Int) + f.h).toNat / 3 ^ f.m

/-- Minimum weight `min_{r' ∈ S(r, f)} wt27 r'` over the coset of size `3^f.m` mod `81`. -/
def minWeight46 (f : PrimMap46) (r : Nat) : Nat :=
  let subMod := 3 ^ (4 - f.m)
  let base := ((((2 ^ f.a : Nat) : Int) * ((r + 81 : Nat) : Int) + f.h).toNat / 3 ^ f.m) % subMod
  ((List.range (3 ^ f.m)).map fun j => wt27 (base + j * subMod)).foldl min 71

/-- Decidable validity check for each of the 46 maps. -/
def primMap46ValidB (f : PrimMap46) : Bool :=
  let formulaOk :=
    if f.m == 1 then
      f.a == f.param1 + 2 && f.h == (aL1 f.param1 : Int)
    else if 2 ≤ f.m && f.m ≤ 4 then
      f.param2 ≤ 1 &&
      f.a == f.m + 1 + f.param2 + 2 * f.param1 &&
      f.h == ((2 ^ (f.m - 1 + f.param2) * 4 ^ f.param1 : Nat) : Int) -
             ((3 ^ (f.m - 2) * (4 ^ f.param1 + 2) : Nat) : Int)
    else false
  let domOk := f.domR < 3 ^ f.m &&
    ((((2 ^ f.a : Nat) : Int) * (f.domR : Int) + f.h) % ((3 ^ f.m : Nat) : Int) == 0)
  let kMin := if f.domR == 0 then 3 ^ f.m else f.domR
  let posOk := (0 : Int) < ((2 ^ f.a : Nat) : Int) * (kMin : Int) + f.h
  let pos81Ok := (0 : Int) ≤ ((2 ^ f.a : Nat) : Int) * (81 : Int) + f.h
  let hPos : Nat := f.h.toNat
  let gridOk :=
    if f.isShrink then
      f.shift ≤ S &&
      f.h ≤ 0 &&
      2 ^ f.a * 21 ^ (3 * f.shift) < 3 ^ f.m * 20 ^ (3 * f.shift) &&
      3 ^ f.m * 20 ^ (3 * f.shift) ≤ G0 * (3 ^ f.m * 20 ^ (3 * f.shift) - 2 ^ f.a * 21 ^ (3 * f.shift))
    else
      1 ≤ f.shift && f.shift ≤ D &&
      2 ^ f.a * 20 ^ (3 * f.shift) < 3 ^ f.m * 21 ^ (3 * f.shift) &&
      (hPos + 3 ^ f.m) * 21 ^ (3 * f.shift) ≤
        G0 * (3 ^ f.m * 21 ^ (3 * f.shift) - 2 ^ f.a * 20 ^ (3 * f.shift))
  formulaOk && domOk && posOk && pos81Ok && gridOk

theorem primMaps46_all_valid : primMaps46.all primMap46ValidB = true := by decide

/-- Pairwise strict monotonicity at `k = 1` within each layer `m` (implies pairwise disjointness!). -/
def primMaps46MonoB : Bool :=
  primMaps46.all fun f1 =>
    primMaps46.all fun f2 =>
      if f1.m == f2.m then
        if f1.a < f2.a then ((2 ^ f1.a : Nat) : Int) + f1.h < ((2 ^ f2.a : Nat) : Int) + f2.h
        else if f1.a == f2.a then f1 == f2
        else ((2 ^ f2.a : Nat) : Int) + f2.h < ((2 ^ f1.a : Nat) : Int) + f1.h
      else true

theorem primMaps46_mono : primMaps46MonoB = true := by decide

/-- Scaling factor multiplier `c_f` in the pure-`Nat` certificate (`P_base = 20^(2*S) * 21^(2*D)`). -/
def mapMult46 (f : PrimMap46) : Nat :=
  if f.isShrink then 20 ^ (2 * (S - f.shift)) * 21 ^ (2 * (D + f.shift))
  else 20 ^ (2 * (S + f.shift)) * 21 ^ (2 * (D - f.shift))

def P_base : Nat := 20 ^ (2 * S) * 21 ^ (2 * D)

/-- Exact 81-row Krasikov–Lagarias certificate for `α = 2/3`! -/
def klCertRow81B (r : Nat) : Bool :=
  let lhs :=
    (primMaps46.map fun f =>
      if r % (3 ^ f.m) == f.domR then minWeight46 f r * mapMult46 f else 0).sum
  wt27 r * P_base ≤ lhs

theorem kl_certificate_all_81 : (List.range 81).all klCertRow81B = true := by decide

theorem kl_cert81_le {r : Nat} (hr : r ∈ List.range 81) :
    wt27 r * P_base ≤
      (primMaps46.map fun f =>
        if r % (3 ^ f.m) == f.domR then minWeight46 f r * mapMult46 f else 0).sum := by
  have h := List.all_eq_true.mp kl_certificate_all_81 r hr
  unfold klCertRow81B at h
  exact of_decide_eq_true h

/-! ### 3. Soundness, Pairwise Disjointness, and Coset Weight Bounds -/

private theorem two_pow_two_mul_aux (t : Nat) : 2 ^ (2 * t) = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h, Nat.pow_add, Nat.pow_succ, ih]; rfl

private theorem primMap46_m_bounds {f : PrimMap46} (hf : f ∈ primMaps46) :
    1 ≤ f.m ∧ f.m ≤ 4 := by
  have hval := List.all_eq_true.mp primMaps46_all_valid f hf
  unfold primMap46ValidB at hval
  simp only [Bool.and_eq_true] at hval
  have hform := hval.1.1.1.1
  by_cases h1 : f.m = 1
  · omega
  · have h1b : (f.m == 1) = false := beq_eq_false_iff_ne.mpr h1
    simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hform
    split at hform
    · rename_i h24
      simp only [decide_eq_true_eq] at h24
      omega
    · exact absurd hform Bool.false_ne_true

private theorem primMap46_dom_of_mod81 {f : PrimMap46} (hf : f ∈ primMaps46) {r k : Nat}
    (hkr : k % 81 = r) (hdom : r % 3 ^ f.m = f.domR) : k % 3 ^ f.m = f.domR := by
  have hm := primMap46_m_bounds hf
  have hdvd : 3 ^ f.m ∣ 81 := by
    have h81 : 81 = 3 ^ 4 := by decide
    rw [h81]
    exact Nat.pow_dvd_pow 3 hm.2
  have hmod : k % 3 ^ f.m = (k % 81) % 3 ^ f.m := (Nat.mod_mod_of_dvd k hdvd).symm
  rw [hmod, hkr]
  exact hdom

theorem primMap46_sound {f : PrimMap46} (hf : f ∈ primMaps46) {k : Nat}
    (hk1 : 1 ≤ k) (hdom : k % 3 ^ f.m = f.domR) :
    ((3 ^ f.m : Nat) : Int) * (evalMap46 f k : Int) = ((2 ^ f.a : Nat) : Int) * (k : Int) + f.h ∧
    1 ≤ evalMap46 f k ∧
    forwardSteps (evalMap46 f k) = f.m ∧
    forwardK (evalMap46 f k) = k := by
  have hval := List.all_eq_true.mp primMaps46_all_valid f hf
  unfold primMap46ValidB at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨hform, hdom_all⟩, hpos_b⟩, _⟩, _⟩
  have hdom_lt : f.domR < 3 ^ f.m := of_decide_eq_true hdom_all.1
  have hdiv0 : (((2 ^ f.a : Nat) : Int) * (f.domR : Int) + f.h) % ((3 ^ f.m : Nat) : Int) = 0 :=
    beq_iff_eq.mp hdom_all.2
  have hpos_min : (0 : Int) < ((2 ^ f.a : Nat) : Int) * ((if f.domR == 0 then 3 ^ f.m else f.domR : Nat) : Int) + f.h :=
    of_decide_eq_true hpos_b
  -- `k ≥ kMin`, so `2^a * k + h > 0`
  have hk_ge : (if f.domR == 0 then 3 ^ f.m else f.domR) ≤ k := by
    by_cases h0 : f.domR = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      have hmod0 : k % 3 ^ f.m = 0 := by rwa [h0] at hdom
      have hdiv := Nat.div_add_mod k (3 ^ f.m)
      have hq_pos : 1 ≤ k / 3 ^ f.m := by
        cases hq : k / 3 ^ f.m with
        | zero => rw [hq, Nat.mul_zero, Nat.zero_add, hmod0] at hdiv; omega
        | succ _ => omega
      calc 3 ^ f.m = 3 ^ f.m * 1 := (Nat.mul_one _).symm
        _ ≤ 3 ^ f.m * (k / 3 ^ f.m) := Nat.mul_le_mul_left _ hq_pos
        _ ≤ k := by omega
    · have h0b : (f.domR == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv := Nat.div_add_mod k (3 ^ f.m)
      omega
  have hnum_pos : (0 : Int) < ((2 ^ f.a : Nat) : Int) * (k : Int) + f.h := by
    have hmul : ((2 ^ f.a : Nat) : Int) * ((if f.domR == 0 then 3 ^ f.m else f.domR : Nat) : Int) ≤
        ((2 ^ f.a : Nat) : Int) * (k : Int) := by
      have : (2 ^ f.a) * (if f.domR == 0 then 3 ^ f.m else f.domR) ≤ (2 ^ f.a) * k :=
        Nat.mul_le_mul_left _ hk_ge
      exact_mod_cast this
    omega
  -- Divisibility: `3^f.m ∣ (2^f.a * k + f.h)` in `Int`
  have hnum_mod : (((2 ^ f.a : Nat) : Int) * (k : Int) + f.h) % ((3 ^ f.m : Nat) : Int) = 0 := by
    have hq : (k : Int) = ((3 ^ f.m : Nat) : Int) * ((k / 3 ^ f.m : Nat) : Int) + (f.domR : Int) := by
      have := Nat.div_add_mod k (3 ^ f.m)
      rw [hdom] at this
      exact_mod_cast this.symm
    rw [hq, Int.mul_add]
    have hre : ((2 ^ f.a : Nat) : Int) * (((3 ^ f.m : Nat) : Int) * ((k / 3 ^ f.m : Nat) : Int)) +
        ((2 ^ f.a : Nat) : Int) * (f.domR : Int) + f.h =
        ((3 ^ f.m : Nat) : Int) * (((2 ^ f.a : Nat) : Int) * ((k / 3 ^ f.m : Nat) : Int)) +
        (((2 ^ f.a : Nat) : Int) * (f.domR : Int) + f.h) := by
      have : ((2 ^ f.a : Nat) : Int) * (((3 ^ f.m : Nat) : Int) * ((k / 3 ^ f.m : Nat) : Int)) =
          ((3 ^ f.m : Nat) : Int) * (((2 ^ f.a : Nat) : Int) * ((k / 3 ^ f.m : Nat) : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm ((2 ^ f.a : Nat) : Int), Int.mul_assoc]
      omega
    rw [hre, Int.mul_add_emod_self_left, hdiv0]
  have htoNat_eq : (((((2 ^ f.a : Nat) : Int) * (k : Int) + f.h).toNat : Nat) : Int) =
      ((2 ^ f.a : Nat) : Int) * (k : Int) + f.h := by omega
  have htoNat_mod : (((2 ^ f.a : Nat) : Int) * (k : Int) + f.h).toNat % 3 ^ f.m = 0 := by
    have : (((((2 ^ f.a : Nat) : Int) * (k : Int) + f.h).toNat % 3 ^ f.m : Nat) : Int) = 0 := by
      rw [Int.natCast_emod, htoNat_eq, hnum_mod]
    omega
  have hmul_int : ((3 ^ f.m : Nat) : Int) * (evalMap46 f k : Int) =
      ((2 ^ f.a : Nat) : Int) * (k : Int) + f.h := by
    unfold evalMap46
    have hdiv := Nat.div_add_mod (((2 ^ f.a : Nat) : Int) * (k : Int) + f.h).toNat (3 ^ f.m)
    rw [htoNat_mod, Nat.add_zero] at hdiv
    have hdivZ : ((3 ^ f.m : Nat) : Int) * (((((2 ^ f.a : Nat) : Int) * (k : Int) + f.h).toNat / 3 ^ f.m : Nat) : Int) =
        (((((2 ^ f.a : Nat) : Int) * (k : Int) + f.h).toNat : Nat) : Int) := by
      exact_mod_cast hdiv
    rw [hdivZ, htoNat_eq]
  have hkp1 : 1 ≤ evalMap46 f k := by
    have h3pos : (0 : Int) < ((3 ^ f.m : Nat) : Int) := by
      have : 0 < 3 ^ f.m := Nat.pow_pos (by decide : 0 < 3)
      omega
    by_cases h0 : evalMap46 f k = 0
    · rw [h0] at hmul_int; omega
    · omega
  by_cases hm1 : f.m = 1
  · simp only [hm1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hform
    rcases hform with ⟨ha, hh⟩
    have hrev : forwardSteps (evalMap46 f k) = 1 ∧ forwardK (evalMap46 f k) = k := by
      apply (L1_reverse_complete k (evalMap46 f k)).mpr
      refine ⟨f.param1, ?_⟩
      rw [hm1, ha, hh] at hmul_int
      have : (3 * evalMap46 f k : Int) = ((2 ^ (f.param1 + 2) * k + aL1 f.param1 : Nat) : Int) := by
        simpa [Int.natCast_mul, Int.natCast_add] using hmul_int
      omega
    exact ⟨hmul_int, hkp1, by rw [hm1]; exact hrev.1, hrev.2⟩
  · have hm_bounds := primMap46_m_bounds hf
    have hm2 : f.m ≥ 2 := by omega
    have hm1b : (f.m == 1) = false := beq_eq_false_iff_ne.mpr hm1
    have h24 : 2 ≤ f.m ∧ f.m ≤ 4 := ⟨hm2, hm_bounds.2⟩
    simp only [hm1b, Bool.false_eq_true, h24, decide_true, and_self, ↓reduceIte] at hform
    rw [Bool.and_eq_true, Bool.and_eq_true] at hform
    have hd : f.param2 ≤ 1 := of_decide_eq_true hform.1.1
    have ha : f.a = f.m + 1 + f.param2 + 2 * f.param1 := beq_iff_eq.mp hform.1.2
    have hh : f.h = ((2 ^ (f.m - 1 + f.param2) * 4 ^ f.param1 : Nat) : Int) -
        ((3 ^ (f.m - 2) * (4 ^ f.param1 + 2) : Nat) : Int) := beq_iff_eq.mp hform.2
    have hrev : forwardSteps (evalMap46 f k) = f.m ∧ forwardK (evalMap46 f k) = k := by
      apply (Ln_reverse_complete hm2 k (evalMap46 f k)).mpr
      refine ⟨f.param1, f.param2, hd, ?_⟩
      have h2pow : 2 ^ f.a = 2 ^ (f.m + 1 + f.param2) * 4 ^ f.param1 := by
        rw [ha, Nat.pow_add, two_pow_two_mul_aux]
      rw [← h2pow, ← hh]
      exact hmul_int
    exact ⟨hmul_int, hkp1, hrev.1, hrev.2⟩

theorem primMap46_disjoint {f1 f2 : PrimMap46} (hf1 : f1 ∈ primMaps46) (hf2 : f2 ∈ primMaps46)
    {k1 k2 : Nat} (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hd1 : k1 % 3 ^ f1.m = f1.domR) (hd2 : k2 % 3 ^ f2.m = f2.domR)
    (heq : evalMap46 f1 k1 = evalMap46 f2 k2) :
    f1 = f2 ∧ k1 = k2 := by
  have hs1 := primMap46_sound hf1 hk1 hd1
  have hs2 := primMap46_sound hf2 hk2 hd2
  have hm : f1.m = f2.m := by rw [← hs1.2.2.1, heq, hs2.2.2.1]
  have hk : k1 = k2 := by rw [← hs1.2.2.2, heq, hs2.2.2.2]
  subst hk
  have hlin : ((2 ^ f1.a : Nat) : Int) * (k1 : Int) + f1.h =
      ((2 ^ f2.a : Nat) : Int) * (k1 : Int) + f2.h := by
    rw [← hs1.1, heq, hm, hs2.1]
  have hmon := List.all_eq_true.mp (List.all_eq_true.mp primMaps46_mono f1 hf1) f2 hf2
  simp only [hm, beq_self_eq_true, ↓reduceIte] at hmon
  cases Nat.lt_or_ge f1.a f2.a with
  | inl hlt =>
    simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hmon
    have hpow : 2 ^ f1.a < 2 ^ f2.a := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have hdiff : ((2 ^ f2.a : Nat) : Int) - ((2 ^ f1.a : Nat) : Int) ≥ 1 := by omega
    have hk_sub : (k1 : Int) - 1 ≥ 0 := by omega
    have hmul_nonneg : (((2 ^ f2.a : Nat) : Int) - ((2 ^ f1.a : Nat) : Int)) * ((k1 : Int) - 1) ≥ 0 :=
      Int.mul_nonneg (by omega) hk_sub
    have hexpand : (((2 ^ f2.a : Nat) : Int) - ((2 ^ f1.a : Nat) : Int)) * ((k1 : Int) - 1) =
        (((2 ^ f2.a : Nat) : Int) * (k1 : Int) - ((2 ^ f1.a : Nat) : Int) * (k1 : Int)) -
        (((2 ^ f2.a : Nat) : Int) - ((2 ^ f1.a : Nat) : Int)) := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
    omega
  | inr hge =>
    have hnotlt : ¬ f1.a < f2.a := by omega
    simp only [hnotlt, ↓reduceIte] at hmon
    by_cases ha : f1.a = f2.a
    · simp only [ha, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hmon
      exact ⟨hmon, rfl⟩
    · have hne_b : (f1.a == f2.a) = false := beq_eq_false_iff_ne.mpr ha
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hmon
      have hgt : f2.a < f1.a := by omega
      have hpow : 2 ^ f2.a < 2 ^ f1.a := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
      have hmul_nonneg : (((2 ^ f1.a : Nat) : Int) - ((2 ^ f2.a : Nat) : Int)) * ((k1 : Int) - 1) ≥ 0 :=
        Int.mul_nonneg (by omega) (by omega)
      have hexpand : (((2 ^ f1.a : Nat) : Int) - ((2 ^ f2.a : Nat) : Int)) * ((k1 : Int) - 1) =
          (((2 ^ f1.a : Nat) : Int) * (k1 : Int) - ((2 ^ f2.a : Nat) : Int) * (k1 : Int)) -
          (((2 ^ f1.a : Nat) : Int) - ((2 ^ f2.a : Nat) : Int)) := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
      omega

private theorem foldl_min_le_of_mem : ∀ (L : List Nat) (init x : Nat),
    x ∈ L → L.foldl min init ≤ x
  | [], _, _, h => by cases h
  | a :: tl, init, x, h => by
    simp only [List.foldl_cons]
    cases h with
    | head =>
      have hle_init : ∀ (L' : List Nat) (acc : Nat), L'.foldl min acc ≤ acc := by
        intro L'
        induction L' with
        | nil => intro acc; exact Nat.le_refl _
        | cons b rest ih =>
          intro acc
          simp only [List.foldl_cons]
          exact Nat.le_trans (ih (min acc b)) (Nat.min_le_left acc b)
      exact Nat.le_trans (hle_init tl (min init a)) (Nat.min_le_right init a)
    | tail _ htl =>
      exact foldl_min_le_of_mem tl (min init a) x htl

theorem primMap46_minWeight_le {f : PrimMap46} (hf : f ∈ primMaps46) {r k : Nat}
    (hr : r < 81) (hk1 : 1 ≤ k) (hkr : k % 81 = r) (hdom : r % 3 ^ f.m = f.domR) :
    minWeight46 f r ≤ wt27 (evalMap46 f k % 81) := by
  have hm := primMap46_m_bounds hf
  have hkdom := primMap46_dom_of_mod81 hf hkr hdom
  have hmul_k := (primMap46_sound hf hk1 hkdom).1
  have h81_dom : (r + 81) % 3 ^ f.m = f.domR :=
    primMap46_dom_of_mod81 hf (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]) hdom
  have hmul_r81 := (primMap46_sound hf (by omega : 1 ≤ r + 81) h81_dom).1
  -- Show `evalMap46 f k % subMod = evalMap46 f (r + 81) % subMod`
  let subMod := 3 ^ (4 - f.m)
  have hprod : 3 ^ f.m * subMod = 81 := by
    dsimp [subMod]
    rw [← Nat.pow_add]
    have h4 : f.m + (4 - f.m) = 4 := by omega
    rw [h4]
  have hmod_sub : evalMap46 f k % subMod = evalMap46 f (r + 81) % subMod := by
    let qk : Int := (k / 81 : Int) - 1
    have hdiff_k : (k : Int) - ((r + 81 : Nat) : Int) = (81 : Int) * qk := by
      dsimp [qk]
      have := Nat.div_add_mod k 81
      rw [hkr] at this
      omega
    have hdiff_eval : ((3 ^ f.m : Nat) : Int) * ((evalMap46 f k : Int) - (evalMap46 f (r + 81) : Int)) =
        ((3 ^ f.m : Nat) : Int) * (((subMod : Nat) : Int) * (((2 ^ f.a : Nat) : Int) * qk)) := by
      have h1 : ((3 ^ f.m : Nat) : Int) * ((evalMap46 f k : Int) - (evalMap46 f (r + 81) : Int)) =
          ((2 ^ f.a : Nat) : Int) * ((k : Int) - ((r + 81 : Nat) : Int)) := by
        rw [Int.mul_sub, hmul_k, hmul_r81, Int.mul_sub]; omega
      rw [h1, hdiff_k]
      have h81Z : (81 : Int) = ((3 ^ f.m : Nat) : Int) * ((subMod : Nat) : Int) := by exact_mod_cast hprod.symm
      rw [h81Z]
      calc ((2 ^ f.a : Nat) : Int) * (((3 ^ f.m : Nat) : Int) * ((subMod : Nat) : Int) * qk)
          = ((3 ^ f.m : Nat) : Int) * ((subMod : Nat) : Int) * (((2 ^ f.a : Nat) : Int) * qk) := by
              rw [← Int.mul_assoc, Int.mul_comm ((2 ^ f.a : Nat) : Int), Int.mul_assoc]
        _ = ((3 ^ f.m : Nat) : Int) * (((subMod : Nat) : Int) * (((2 ^ f.a : Nat) : Int) * qk)) :=
              Int.mul_assoc _ _ _
    have h3pos : ((3 ^ f.m : Nat) : Int) ≠ 0 := by
      have : 0 < 3 ^ f.m := Nat.pow_pos (by decide : 0 < 3); omega
    have heq_sub : (evalMap46 f k : Int) - (evalMap46 f (r + 81) : Int) =
        ((subMod : Nat) : Int) * (((2 ^ f.a : Nat) : Int) * qk) :=
      Int.eq_of_mul_eq_mul_left h3pos hdiff_eval
    have hmodZ : (evalMap46 f k : Int) % ((subMod : Nat) : Int) =
        (evalMap46 f (r + 81) : Int) % ((subMod : Nat) : Int) := by
      have hadd : (evalMap46 f k : Int) =
          ((subMod : Nat) : Int) * (((2 ^ f.a : Nat) : Int) * qk) + (evalMap46 f (r + 81) : Int) := by
        omega
      rw [hadd, Int.mul_add_emod_self_left]
    have hnat1 : ((evalMap46 f k % subMod : Nat) : Int) = (evalMap46 f k : Int) % ((subMod : Nat) : Int) :=
      Int.natCast_emod _ _
    have hnat2 : ((evalMap46 f (r + 81) % subMod : Nat) : Int) = (evalMap46 f (r + 81) : Int) % ((subMod : Nat) : Int) :=
      Int.natCast_emod _ _
    omega
  -- Express `evalMap46 f k % 81 = base + j * subMod` with `j < 3 ^ f.m`
  let base := evalMap46 f (r + 81) % subMod
  let j := (evalMap46 f k % 81) / subMod
  have hj_lt : j < 3 ^ f.m := by
    dsimp [j]
    have hsub_pos : 0 < subMod := Nat.pow_pos (by decide : 0 < 3)
    have hlt_prod : evalMap46 f k % 81 < 3 ^ f.m * subMod := by
      rw [hprod]; exact Nat.mod_lt _ (by decide)
    exact (Nat.div_lt_iff_lt_mul hsub_pos).mpr hlt_prod
  have hdecomp : evalMap46 f k % 81 = base + j * subMod := by
    have hdiv := Nat.div_add_mod (evalMap46 f k % 81) subMod
    have hdvd : subMod ∣ 81 := ⟨3 ^ f.m, by rw [Nat.mul_comm]; exact hprod.symm⟩
    have hrem : (evalMap46 f k % 81) % subMod = base := by
      rw [Nat.mod_mod_of_dvd _ hdvd, hmod_sub]
    dsimp only [j]
    rw [hrem, Nat.mul_comm] at hdiv
    omega
  unfold minWeight46
  change ((List.range (3 ^ f.m)).map fun i => wt27 (base + i * subMod)).foldl min 71 ≤
    wt27 (evalMap46 f k % 81)
  rw [hdecomp]
  exact foldl_min_le_of_mem _ 71 _ (List.mem_map_of_mem (List.mem_range.mpr hj_lt))

/-! ### 4. One-Step Weighted Disjointness Inequality mod 81 -/

def ImagePred46 (f : PrimMap46) (r M : Nat) (k' : Nat) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ M ∧ ReachesZero k ∧ k % 81 = r ∧ evalMap46 f k = k'

def activePairs81 : List (Nat × PrimMap46) :=
  (List.range 81).flatMap fun r =>
    (primMaps46.filter fun f => r % (3 ^ f.m) == f.domR).map fun f => (r, f)

private theorem primMaps46_nodup : primMaps46.Nodup := by decide

private theorem activePairs81_nodup : activePairs81.Nodup := by
  unfold activePairs81
  have hgen : ∀ (L : List Nat), L.Nodup →
      (L.flatMap fun r => (primMaps46.filter fun f => r % (3 ^ f.m) == f.domR).map fun f => (r, f)).Nodup := by
    intro L hnd
    induction L with
    | nil => exact List.nodup_nil
    | cons r tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hnd.2, ?_⟩
      · have hfilt : (primMaps46.filter fun f => r % (3 ^ f.m) == f.domR).Nodup :=
          primMaps46_nodup.filter _
        have hmap_nd : ∀ (M : List PrimMap46), M.Nodup → (M.map fun f => (r, f)).Nodup := by
          intro M hM; induction M with
          | nil => exact List.nodup_nil
          | cons f rest ihm =>
            rw [List.nodup_cons] at hM
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihm hM.2⟩
            intro hmem
            rw [List.mem_map] at hmem
            rcases hmem with ⟨f', hf', heq⟩
            cases heq
            exact hM.1 hf'
        exact hmap_nd _ hfilt
      · intro a ha b hb heq
        subst heq
        rw [List.mem_map] at ha
        rw [List.mem_flatMap] at hb
        rcases ha with ⟨f1, _, rfl⟩
        rcases hb with ⟨r2, hr2, hb2⟩
        rw [List.mem_map] at hb2
        rcases hb2 with ⟨f2, _, heq2⟩
        cases heq2
        exact hnd.1 hr2
  exact hgen (List.range 81) List.nodup_range

private theorem activePairs81_mem {r : Nat} {f : PrimMap46} :
    (r, f) ∈ activePairs81 ↔ r < 81 ∧ f ∈ primMaps46 ∧ r % (3 ^ f.m) = f.domR := by
  unfold activePairs81
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨r', hr', f', ⟨hf', hdom⟩, hpair⟩
    cases hpair
    exact ⟨hr', hf', hdom⟩
  · rintro ⟨hr, hf, hdom⟩
    exact ⟨r, hr, f, ⟨hf, hdom⟩, rfl⟩

theorem weighted_disjoint_step81 (N : Nat) (Mof : PrimMap46 → Nat)
    (hMof : ∀ f ∈ primMaps46, ((2 ^ f.a : Nat) : Int) * (Mof f : Int) + f.h ≤ ((3 ^ f.m : Nat) : Int) * (N : Int)) :
    (activePairs81.map fun p => minWeight46 p.2 p.1 * resCount81 p.1 (Mof p.2)).sum ≤ WCount81 N := by
  rw [← weightedCount_eq_WCount81]
  let items : List (Nat × (Nat → Prop)) :=
    activePairs81.map fun p => (minWeight46 p.2 p.1, ImagePred46 p.2 p.1 (Mof p.2))
  have hinj_sum :
      (activePairs81.map fun p => minWeight46 p.2 p.1 * resCount81 p.1 (Mof p.2)).sum ≤
      (items.map fun it => it.1 * countUpTo it.2 N).sum := by
    have hmap_le : ∀ (L : List (Nat × PrimMap46)),
        (∀ p ∈ L, p ∈ activePairs81) →
        (L.map fun p => minWeight46 p.2 p.1 * resCount81 p.1 (Mof p.2)).sum ≤
        (L.map fun p => minWeight46 p.2 p.1 * countUpTo (ImagePred46 p.2 p.1 (Mof p.2)) N).sum := by
      intro L hL
      induction L with
      | nil => exact Nat.le_refl 0
      | cons p tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        rcases activePairs81_mem.mp (hL p (List.mem_cons_self ..)) with ⟨_, hf, hdom⟩
        have hcount : resCount81 p.1 (Mof p.2) ≤ countUpTo (ImagePred46 p.2 p.1 (Mof p.2)) N := by
          unfold resCount81
          apply countUpTo_le_of_inj (f := evalMap46 p.2)
          · intro k hk1 hkM ⟨hRk, hkr⟩
            have hs := primMap46_sound hf hk1 (primMap46_dom_of_mod81 hf hkr hdom)
            have hleN : evalMap46 p.2 k ≤ N := by
              have h1 := hMof p.2 hf
              have h2 : ((2 ^ p.2.a : Nat) : Int) * (k : Int) ≤ ((2 ^ p.2.a : Nat) : Int) * (Mof p.2 : Int) := by
                have : 2 ^ p.2.a * k ≤ 2 ^ p.2.a * Mof p.2 := Nat.mul_le_mul_left _ hkM
                exact_mod_cast this
              have h3 : ((3 ^ p.2.m : Nat) : Int) * (evalMap46 p.2 k : Int) ≤ ((3 ^ p.2.m : Nat) : Int) * (N : Int) := by
                rw [hs.1]; omega
              have h3nat : 3 ^ p.2.m * evalMap46 p.2 k ≤ 3 ^ p.2.m * N := by exact_mod_cast h3
              exact Nat.le_of_mul_le_mul_left h3nat (Nat.pow_pos (by decide : 0 < 3))
            exact ⟨hs.2.1, hleN, k, hk1, hkM, hRk, hkr, rfl⟩
          · intro k1 k2 hk1 _ hk2 _ ⟨_, hkr1⟩ ⟨_, hkr2⟩ heq
            exact (primMap46_disjoint hf hf hk1 hk2
              (primMap46_dom_of_mod81 hf hkr1 hdom) (primMap46_dom_of_mod81 hf hkr2 hdom) heq).2
        have htl := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hcount) htl
    simpa [items, List.map_map, Function.comp_def] using hmap_le activePairs81 (fun _ hp => hp)
  have hdisj_items : PairwiseDisjointPreds items := by
    have hgen : ∀ (L : List (Nat × PrimMap46)),
        L.Nodup → (∀ p ∈ L, p ∈ activePairs81) →
        PairwiseDisjointPreds (L.map fun p => (minWeight46 p.2 p.1, ImagePred46 p.2 p.1 (Mof p.2))) := by
      intro L hnd hsub
      induction L with
      | nil => trivial
      | cons p tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, PairwiseDisjointPreds]
        refine ⟨?_, ih hnd.2 (fun q hq => hsub q (List.mem_cons_of_mem _ hq))⟩
        intro it hit k' _ ⟨h1, h2⟩
        rw [List.mem_map] at hit
        rcases hit with ⟨q, hq_mem, rfl⟩
        rcases h1 with ⟨k1, hk1, _, _, hkr1, heq1⟩
        rcases h2 with ⟨k2, hk2, _, _, hkr2, heq2⟩
        rcases activePairs81_mem.mp (hsub p (List.mem_cons_self ..)) with ⟨_, hf1, hdom1⟩
        rcases activePairs81_mem.mp (hsub q (List.mem_cons_of_mem _ hq_mem)) with ⟨_, hf2, hdom2⟩
        have hpair_eq := primMap46_disjoint hf1 hf2 hk1 hk2
          (primMap46_dom_of_mod81 hf1 hkr1 hdom1) (primMap46_dom_of_mod81 hf2 hkr2 hdom2) (heq1.trans heq2.symm)
        have hr_eq : p.1 = q.1 := by rw [← hkr1, hpair_eq.2, hkr2]
        have hpq : p = q := Prod.ext hr_eq hpair_eq.1
        exact hnd.1 (hpq ▸ hq_mem)
    exact hgen activePairs81 activePairs81_nodup (fun _ hp => hp)
  have hdom_items : ∀ it ∈ items, ∀ k', 1 ≤ k' → it.2 k' →
      ReachesZero k' ∧ it.1 ≤ wt27 (k' % 81) := by
    intro it hit k' _ hP
    rw [List.mem_map] at hit
    rcases hit with ⟨p, hp_mem, rfl⟩
    rcases hP with ⟨k, hk1, _, ⟨i, hi⟩, hkr, heq⟩
    rcases activePairs81_mem.mp hp_mem with ⟨hr, hf, hdom⟩
    have hs := primMap46_sound hf hk1 (primMap46_dom_of_mod81 hf hkr hdom)
    subst heq
    exact ⟨⟨i + 1, InFloor.step hi ⟨hs.2.1, hs.2.2.2⟩⟩, primMap46_minWeight_le hf hr hk1 hkr hdom⟩
  exact Nat.le_trans hinj_sum (weightedCount_ge_disjoint_sum items hdisj_items hdom_items N)

/-! ### 5. Geometric Grid `grid46` (`r = 21/20`, `α = 2/3`) & Shrinking-Map Telescoping -/

/-- Exact integer grid centered at `grid46 D = G0 = 1824`, growing by `(21/20)^3` per step. -/
def grid46 (j : Nat) : Nat :=
  if D ≤ j then (G0 * 21 ^ (3 * (j - D))) / 20 ^ (3 * (j - D))
  else (G0 * 20 ^ (3 * (D - j))) / 21 ^ (3 * (D - j))

theorem grid46_le_G0_of_le_D {j : Nat} (hj : j ≤ D) : grid46 j ≤ G0 := by
  unfold grid46
  by_cases hDj : D ≤ j
  · have heq : j = D := by omega
    simp [heq]
  · simp only [hDj, ↓reduceIte]
    have hpow : 20 ^ (3 * (D - j)) ≤ 21 ^ (3 * (D - j)) := Nat.pow_le_pow_left (by decide) _
    have hmul : G0 * 20 ^ (3 * (D - j)) ≤ 21 ^ (3 * (D - j)) * G0 := by
      calc G0 * 20 ^ (3 * (D - j)) ≤ G0 * 21 ^ (3 * (D - j)) := Nat.mul_le_mul_left G0 hpow
        _ = 21 ^ (3 * (D - j)) * G0 := Nat.mul_comm _ _
    have hpos : 0 < 21 ^ (3 * (D - j)) := Nat.pow_pos (by decide : 0 < 21)
    exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by omega)

theorem grid46_succ_gt {j : Nat} (hj : D ≤ j) : grid46 j + 1 ≤ grid46 (j + 1) := by
  unfold grid46
  have hj1 : D ≤ j + 1 := by omega
  simp only [hj, hj1, ↓reduceIte]
  let u := j - D
  have hu1 : j + 1 - D = u + 1 := by omega
  rw [hu1]
  have hpos2 : 0 < 20 ^ (3 * (u + 1)) := Nat.pow_pos (by decide : 0 < 20)
  have h20 : 20 ^ (3 * (u + 1)) = 8000 * 20 ^ (3 * u) := by
    have : 3 * (u + 1) = 3 * u + 3 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h21 : 21 ^ (3 * (u + 1)) = 9261 * 21 ^ (3 * u) := by
    have : 3 * (u + 1) = 3 * u + 3 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have hdiv : (G0 * 21 ^ (3 * u)) / 20 ^ (3 * u) * 20 ^ (3 * u) ≤ G0 * 21 ^ (3 * u) :=
    Nat.div_mul_le_self _ _
  have hpow : 20 ^ (3 * u) ≤ 21 ^ (3 * u) := Nat.pow_le_pow_left (by decide) _
  have htarget : ((G0 * 21 ^ (3 * u)) / 20 ^ (3 * u) + 1) * 20 ^ (3 * (u + 1)) ≤
      G0 * 21 ^ (3 * (u + 1)) := by
    rw [h20, h21, Nat.add_mul, Nat.one_mul]
    have hmul8 : (G0 * 21 ^ (3 * u)) / 20 ^ (3 * u) * (8000 * 20 ^ (3 * u)) =
        8000 * ((G0 * 21 ^ (3 * u)) / 20 ^ (3 * u) * 20 ^ (3 * u)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ 8000, Nat.mul_assoc]
    rw [hmul8]
    have h8_le := Nat.mul_le_mul_left 8000 hdiv
    have hdiff : 8000 * 20 ^ (3 * u) ≤ 1261 * (G0 * 21 ^ (3 * u)) := by
      calc 8000 * 20 ^ (3 * u)
          ≤ (1261 * G0) * 20 ^ (3 * u) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (1261 * G0) * 21 ^ (3 * u) := Nat.mul_le_mul_left _ hpow
        _ = 1261 * (G0 * 21 ^ (3 * u)) := Nat.mul_assoc _ _ _
    have hsum : 8000 * (G0 * 21 ^ (3 * u)) + 1261 * (G0 * 21 ^ (3 * u)) =
        G0 * (9261 * 21 ^ (3 * u)) := by
      have : G0 * (9261 * 21 ^ (3 * u)) = 9261 * (G0 * 21 ^ (3 * u)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm G0 9261, Nat.mul_assoc]
      omega
    omega
  exact (Nat.le_div_iff_mul_le hpos2).mpr htarget

theorem grid46_mono {a b : Nat} (h : a ≤ b) : grid46 a ≤ grid46 b := by
  by_cases haD : D ≤ a
  · induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Nat.le_refl _
    | succ b ih =>
      cases Nat.lt_or_ge a (b + 1) with
      | inl hlt =>
        have hab : a ≤ b := by omega
        exact Nat.le_trans (ih hab) (Nat.le_trans (Nat.le_succ _) (grid46_succ_gt (Nat.le_trans haD hab)))
      | inr hge =>
        have hab1 : a = b + 1 := by omega
        subst hab1; exact Nat.le_refl _
  · by_cases hbD : D ≤ b
    · have h1 := grid46_le_G0_of_le_D (by omega : a ≤ D)
      have h2 : G0 ≤ grid46 b := by
        unfold grid46; simp only [hbD, ↓reduceIte]
        have hpow : 20 ^ (3 * (b - D)) ≤ 21 ^ (3 * (b - D)) := Nat.pow_le_pow_left (by decide) _
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 20))).mpr (Nat.mul_le_mul_left G0 hpow)
      exact Nat.le_trans h1 h2
    · -- Both `a ≤ b < D`: `20^(3*(D-a)) / 21^(3*(D-a)) ≤ 20^(3*(D-b)) / 21^(3*(D-b))`
      unfold grid46; simp only [haD, hbD, ↓reduceIte]
      have hpos_a : 0 < 21 ^ (3 * (D - a)) := Nat.pow_pos (by decide : 0 < 21)
      have hpos_b : 0 < 21 ^ (3 * (D - b)) := Nat.pow_pos (by decide : 0 < 21)
      let diff := b - a
      have hda : D - a = (D - b) + diff := by omega
      have h20 : 20 ^ (3 * (D - a)) = 20 ^ (3 * (D - b)) * 20 ^ (3 * diff) := by
        have : 3 * (D - a) = 3 * (D - b) + 3 * diff := by omega
        rw [this, Nat.pow_add]
      have h21 : 21 ^ (3 * (D - a)) = 21 ^ (3 * (D - b)) * 21 ^ (3 * diff) := by
        have : 3 * (D - a) = 3 * (D - b) + 3 * diff := by omega
        rw [this, Nat.pow_add]
      apply (Nat.le_div_iff_mul_le hpos_b).mpr
      have hdiv := Nat.div_mul_le_self (G0 * 20 ^ (3 * (D - a))) (21 ^ (3 * (D - a)))
      have hpow_le : 20 ^ (3 * diff) ≤ 21 ^ (3 * diff) := Nat.pow_le_pow_left (by decide) _
      have hmul : (G0 * 20 ^ (3 * (D - a))) / 21 ^ (3 * (D - a)) * 21 ^ (3 * (D - b)) * 21 ^ (3 * diff) ≤
          (G0 * 20 ^ (3 * (D - b))) * 21 ^ (3 * diff) := by
        have hL : (G0 * 20 ^ (3 * (D - a))) / 21 ^ (3 * (D - a)) * 21 ^ (3 * (D - b)) * 21 ^ (3 * diff) =
            (G0 * 20 ^ (3 * (D - a))) / 21 ^ (3 * (D - a)) * 21 ^ (3 * (D - a)) := by
          rw [Nat.mul_assoc, h21]
        rw [hL]
        calc (G0 * 20 ^ (3 * (D - a))) / 21 ^ (3 * (D - a)) * 21 ^ (3 * (D - a))
            ≤ G0 * 20 ^ (3 * (D - a)) := hdiv
          _ = G0 * 20 ^ (3 * (D - b)) * 20 ^ (3 * diff) := by rw [h20, Nat.mul_assoc]
          _ ≤ G0 * 20 ^ (3 * (D - b)) * 21 ^ (3 * diff) := Nat.mul_le_mul_left _ hpow_le
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 21))

/-- Key grid step inequality for BOTH expanding (`j - shift`) and shrinking (`j + shift`) maps! -/
theorem grid46_step_bound {f : PrimMap46} (hf : f ∈ primMaps46) {j : Nat} (hj : D ≤ j) :
    ((2 ^ f.a : Nat) : Int) * ((grid46 (if f.isShrink then j + f.shift else j - f.shift) : Nat) : Int) + f.h ≤
      ((3 ^ f.m : Nat) : Int) * ((grid46 j : Nat) : Int) := by
  have hval := List.all_eq_true.mp primMaps46_all_valid f hf
  unfold primMap46ValidB at hval
  simp only [Bool.and_eq_true] at hval
  have hgridOk := hval.2
  let u := j - D
  have hgrid_j : G0 * 21 ^ (3 * u) ≤ grid46 j * 20 ^ (3 * u) + 20 ^ (3 * u) := by
    unfold grid46; simp only [hj, ↓reduceIte]
    change G0 * 21 ^ (3 * u) ≤ (G0 * 21 ^ (3 * u)) / 20 ^ (3 * u) * 20 ^ (3 * u) + 20 ^ (3 * u)
    have hpos : 0 < 20 ^ (3 * u) := Nat.pow_pos (by decide : 0 < 20)
    have hdm := Nat.div_add_mod (G0 * 21 ^ (3 * u)) (20 ^ (3 * u))
    have hlt := Nat.mod_lt (G0 * 21 ^ (3 * u)) hpos
    rw [Nat.mul_comm] at hdm
    omega
  have hpow_u : 20 ^ (3 * u) ≤ 21 ^ (3 * u) := Nat.pow_le_pow_left (by decide) _
  by_cases hshr : f.isShrink = true
  · -- Shrinking map: `f.h ≤ 0`, `2^a * grid46 (j + s) ≤ 3^m * grid46 j`
    simp only [hshr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hgridOk ⊢
    rcases hgridOk with ⟨⟨⟨_, hh_le0⟩, hexp⟩, hg0⟩
    have hj_s : D ≤ j + f.shift := by omega
    have hus : j + f.shift - D = u + f.shift := by omega
    have hgrid_js : grid46 (j + f.shift) * 20 ^ (3 * (u + f.shift)) ≤ G0 * 21 ^ (3 * (u + f.shift)) := by
      unfold grid46; simp only [hj_s, ↓reduceIte, hus]
      exact Nat.div_mul_le_self _ _
    have h20 : 20 ^ (3 * (u + f.shift)) = 20 ^ (3 * u) * 20 ^ (3 * f.shift) := by
      have : 3 * (u + f.shift) = 3 * u + 3 * f.shift := by omega
      rw [this, Nat.pow_add]
    have h21 : 21 ^ (3 * (u + f.shift)) = 21 ^ (3 * u) * 21 ^ (3 * f.shift) := by
      have : 3 * (u + f.shift) = 3 * u + 3 * f.shift := by omega
      rw [this, Nat.pow_add]
    have hnat : 2 ^ f.a * grid46 (j + f.shift) ≤ 3 ^ f.m * grid46 j := by
      have hpos : 0 < 20 ^ (3 * (u + f.shift)) := Nat.pow_pos (by decide : 0 < 20)
      apply Nat.le_of_mul_le_mul_right _ hpos
      have h1 : 2 ^ f.a * grid46 (j + f.shift) * 20 ^ (3 * (u + f.shift)) ≤
          G0 * 21 ^ (3 * u) * (2 ^ f.a * 21 ^ (3 * f.shift)) := by
        rw [Nat.mul_assoc]
        have hm := Nat.mul_le_mul_left (2 ^ f.a) hgrid_js
        rw [h21] at hm
        calc 2 ^ f.a * (grid46 (j + f.shift) * 20 ^ (3 * (u + f.shift)))
            ≤ 2 ^ f.a * (G0 * (21 ^ (3 * u) * 21 ^ (3 * f.shift))) := hm
          _ = G0 * 21 ^ (3 * u) * (2 ^ f.a * 21 ^ (3 * f.shift)) := by
                rw [← Nat.mul_assoc G0, Nat.mul_comm (2 ^ f.a), Nat.mul_assoc (G0 * 21 ^ (3 * u)),
                    Nat.mul_comm (21 ^ (3 * f.shift)) (2 ^ f.a)]
      have h2 : 3 ^ f.m * 20 ^ (3 * (u + f.shift)) ≤
          G0 * 21 ^ (3 * u) * (3 ^ f.m * 20 ^ (3 * f.shift) - 2 ^ f.a * 21 ^ (3 * f.shift)) := by
        have hre : 3 ^ f.m * 20 ^ (3 * (u + f.shift)) = 20 ^ (3 * u) * (3 ^ f.m * 20 ^ (3 * f.shift)) := by
          rw [h20, ← Nat.mul_assoc, Nat.mul_comm (3 ^ f.m) (20 ^ (3 * u)), Nat.mul_assoc]
        rw [hre]
        calc 20 ^ (3 * u) * (3 ^ f.m * 20 ^ (3 * f.shift))
            ≤ 20 ^ (3 * u) * (G0 * (3 ^ f.m * 20 ^ (3 * f.shift) - 2 ^ f.a * 21 ^ (3 * f.shift))) :=
              Nat.mul_le_mul_left _ hg0
          _ ≤ 21 ^ (3 * u) * (G0 * (3 ^ f.m * 20 ^ (3 * f.shift) - 2 ^ f.a * 21 ^ (3 * f.shift))) :=
              Nat.mul_le_mul_right _ hpow_u
          _ = G0 * 21 ^ (3 * u) * (3 ^ f.m * 20 ^ (3 * f.shift) - 2 ^ f.a * 21 ^ (3 * f.shift)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (21 ^ (3 * u)) G0]
      have hcomb :
          G0 * 21 ^ (3 * u) * (2 ^ f.a * 21 ^ (3 * f.shift)) +
          G0 * 21 ^ (3 * u) * (3 ^ f.m * 20 ^ (3 * f.shift) - 2 ^ f.a * 21 ^ (3 * f.shift)) =
          3 ^ f.m * (G0 * 21 ^ (3 * u)) * 20 ^ (3 * f.shift) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hexp)]
        calc G0 * 21 ^ (3 * u) * (3 ^ f.m * 20 ^ (3 * f.shift))
            = G0 * 21 ^ (3 * u) * 3 ^ f.m * 20 ^ (3 * f.shift) := (Nat.mul_assoc _ _ _).symm
          _ = 3 ^ f.m * (G0 * 21 ^ (3 * u)) * 20 ^ (3 * f.shift) := by
                rw [Nat.mul_comm (G0 * 21 ^ (3 * u)) (3 ^ f.m)]
      have h3 : 3 ^ f.m * (G0 * 21 ^ (3 * u)) * 20 ^ (3 * f.shift) ≤
          3 ^ f.m * grid46 j * 20 ^ (3 * (u + f.shift)) + 3 ^ f.m * 20 ^ (3 * (u + f.shift)) := by
        have hm := Nat.mul_le_mul_right (20 ^ (3 * f.shift)) (Nat.mul_le_mul_left (3 ^ f.m) hgrid_j)
        rw [Nat.mul_add, Nat.add_mul] at hm
        have ha1 : 3 ^ f.m * (grid46 j * 20 ^ (3 * u)) * 20 ^ (3 * f.shift) =
            3 ^ f.m * grid46 j * 20 ^ (3 * (u + f.shift)) := by
          rw [h20, ← Nat.mul_assoc (3 ^ f.m), Nat.mul_assoc (3 ^ f.m * grid46 j)]
        have ha2 : 3 ^ f.m * 20 ^ (3 * u) * 20 ^ (3 * f.shift) = 3 ^ f.m * 20 ^ (3 * (u + f.shift)) := by
          rw [h20, Nat.mul_assoc]
        rwa [ha1, ha2] at hm
      omega
    have hnatZ : ((2 ^ f.a : Nat) : Int) * (grid46 (j + f.shift) : Int) ≤ ((3 ^ f.m : Nat) : Int) * (grid46 j : Int) := by
      exact_mod_cast hnat
    omega
  · -- Expanding map: `2^a * grid46 (j - d) + f.h.toNat ≤ 3^m * grid46 j`
    have hshrf : f.isShrink = false := by cases h : f.isShrink <;> simp_all
    simp only [hshrf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hgridOk ⊢
    rcases hgridOk with ⟨⟨⟨_, hshiftD⟩, hexp⟩, hg0⟩
    -- Key unified upper bound on `grid46 (j - d)`:
    -- `grid46 (j - d) * 20^(3*u) * 21^(3*d) ≤ G0 * 21^(3*u) * 20^(3*d)` (works whether `j - d ≥ D` or `j - d < D`!)
    have hgrid_jd : grid46 (j - f.shift) * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) ≤
        G0 * 21 ^ (3 * u) * 20 ^ (3 * f.shift) := by
      unfold grid46
      by_cases hjd : D ≤ j - f.shift
      · simp only [hjd, ↓reduceIte]
        let v := j - f.shift - D
        have huv : u = v + f.shift := by omega
        have h20 : 20 ^ (3 * u) = 20 ^ (3 * v) * 20 ^ (3 * f.shift) := by
          have : 3 * u = 3 * v + 3 * f.shift := by omega
          rw [this, Nat.pow_add]
        have h21 : 21 ^ (3 * u) = 21 ^ (3 * v) * 21 ^ (3 * f.shift) := by
          have : 3 * u = 3 * v + 3 * f.shift := by omega
          rw [this, Nat.pow_add]
        have hdiv := Nat.div_mul_le_self (G0 * 21 ^ (3 * v)) (20 ^ (3 * v))
        calc (G0 * 21 ^ (3 * v)) / 20 ^ (3 * v) * (20 ^ (3 * u) * 21 ^ (3 * f.shift))
            = ((G0 * 21 ^ (3 * v)) / 20 ^ (3 * v) * 20 ^ (3 * v)) * (20 ^ (3 * f.shift) * 21 ^ (3 * f.shift)) := by
                rw [h20, Nat.mul_assoc (20 ^ (3 * v)), ← Nat.mul_assoc]
          _ ≤ (G0 * 21 ^ (3 * v)) * (20 ^ (3 * f.shift) * 21 ^ (3 * f.shift)) :=
                Nat.mul_le_mul_right _ hdiv
          _ = G0 * 21 ^ (3 * u) * 20 ^ (3 * f.shift) := by
                rw [h21, Nat.mul_comm (20 ^ (3 * f.shift)) (21 ^ (3 * f.shift)),
                    ← Nat.mul_assoc (G0 * 21 ^ (3 * v)), Nat.mul_assoc G0]
      · simp only [hjd, ↓reduceIte]
        let w := D - (j - f.shift)
        have hdw : f.shift = u + w := by omega
        have h20 : 20 ^ (3 * f.shift) = 20 ^ (3 * u) * 20 ^ (3 * w) := by
          have : 3 * f.shift = 3 * u + 3 * w := by omega
          rw [this, Nat.pow_add]
        have h21 : 21 ^ (3 * f.shift) = 21 ^ (3 * u) * 21 ^ (3 * w) := by
          have : 3 * f.shift = 3 * u + 3 * w := by omega
          rw [this, Nat.pow_add]
        have hdiv := Nat.div_mul_le_self (G0 * 20 ^ (3 * w)) (21 ^ (3 * w))
        calc (G0 * 20 ^ (3 * w)) / 21 ^ (3 * w) * (20 ^ (3 * u) * 21 ^ (3 * f.shift))
            = ((G0 * 20 ^ (3 * w)) / 21 ^ (3 * w) * 21 ^ (3 * w)) * (20 ^ (3 * u) * 21 ^ (3 * u)) := by
                rw [h21, Nat.mul_comm (21 ^ (3 * u)) (21 ^ (3 * w)), ← Nat.mul_assoc (20 ^ (3 * u)),
                    Nat.mul_comm (20 ^ (3 * u)) (21 ^ (3 * w)), Nat.mul_assoc (21 ^ (3 * w)),
                    ← Nat.mul_assoc]
          _ ≤ (G0 * 20 ^ (3 * w)) * (20 ^ (3 * u) * 21 ^ (3 * u)) :=
                Nat.mul_le_mul_right _ hdiv
          _ = G0 * 21 ^ (3 * u) * 20 ^ (3 * f.shift) := by
                rw [h20, Nat.mul_assoc G0 (20 ^ (3 * w)),
                    Nat.mul_comm (20 ^ (3 * w)) (20 ^ (3 * u) * 21 ^ (3 * u)),
                    Nat.mul_assoc (20 ^ (3 * u)), Nat.mul_comm (21 ^ (3 * u)) (20 ^ (3 * w)),
                    ← Nat.mul_assoc (20 ^ (3 * u)), Nat.mul_comm (20 ^ (3 * u) * 20 ^ (3 * w)),
                    ← Nat.mul_assoc G0]
    have hnat : 2 ^ f.a * grid46 (j - f.shift) + f.h.toNat ≤ 3 ^ f.m * grid46 j := by
      have hpos : 0 < 20 ^ (3 * u) * 21 ^ (3 * f.shift) :=
        Nat.mul_pos (Nat.pow_pos (by decide : 0 < 20)) (Nat.pow_pos (by decide : 0 < 21))
      apply Nat.le_of_mul_le_mul_right _ hpos
      have h1 : 2 ^ f.a * grid46 (j - f.shift) * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) ≤
          G0 * 21 ^ (3 * u) * (2 ^ f.a * 20 ^ (3 * f.shift)) := by
        rw [Nat.mul_assoc]
        have hm := Nat.mul_le_mul_left (2 ^ f.a) hgrid_jd
        calc 2 ^ f.a * (grid46 (j - f.shift) * (20 ^ (3 * u) * 21 ^ (3 * f.shift)))
            ≤ 2 ^ f.a * (G0 * 21 ^ (3 * u) * 20 ^ (3 * f.shift)) := hm
          _ = G0 * 21 ^ (3 * u) * (2 ^ f.a * 20 ^ (3 * f.shift)) := by
                rw [Nat.mul_comm (2 ^ f.a), Nat.mul_assoc (G0 * 21 ^ (3 * u)),
                    Nat.mul_comm (20 ^ (3 * f.shift)) (2 ^ f.a)]
      have h2 : (f.h.toNat + 3 ^ f.m) * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) ≤
          G0 * 21 ^ (3 * u) * (3 ^ f.m * 21 ^ (3 * f.shift) - 2 ^ f.a * 20 ^ (3 * f.shift)) := by
        have hre : (f.h.toNat + 3 ^ f.m) * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) =
            20 ^ (3 * u) * ((f.h.toNat + 3 ^ f.m) * 21 ^ (3 * f.shift)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (f.h.toNat + 3 ^ f.m) (20 ^ (3 * u)), Nat.mul_assoc]
        rw [hre]
        calc 20 ^ (3 * u) * ((f.h.toNat + 3 ^ f.m) * 21 ^ (3 * f.shift))
            ≤ 20 ^ (3 * u) * (G0 * (3 ^ f.m * 21 ^ (3 * f.shift) - 2 ^ f.a * 20 ^ (3 * f.shift))) :=
              Nat.mul_le_mul_left _ hg0
          _ ≤ 21 ^ (3 * u) * (G0 * (3 ^ f.m * 21 ^ (3 * f.shift) - 2 ^ f.a * 20 ^ (3 * f.shift))) :=
              Nat.mul_le_mul_right _ hpow_u
          _ = G0 * 21 ^ (3 * u) * (3 ^ f.m * 21 ^ (3 * f.shift) - 2 ^ f.a * 20 ^ (3 * f.shift)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (21 ^ (3 * u)) G0]
      have hcomb :
          G0 * 21 ^ (3 * u) * (2 ^ f.a * 20 ^ (3 * f.shift)) +
          G0 * 21 ^ (3 * u) * (3 ^ f.m * 21 ^ (3 * f.shift) - 2 ^ f.a * 20 ^ (3 * f.shift)) =
          3 ^ f.m * (G0 * 21 ^ (3 * u)) * 21 ^ (3 * f.shift) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hexp)]
        calc G0 * 21 ^ (3 * u) * (3 ^ f.m * 21 ^ (3 * f.shift))
            = G0 * 21 ^ (3 * u) * 3 ^ f.m * 21 ^ (3 * f.shift) := (Nat.mul_assoc _ _ _).symm
          _ = 3 ^ f.m * (G0 * 21 ^ (3 * u)) * 21 ^ (3 * f.shift) := by
                rw [Nat.mul_comm (G0 * 21 ^ (3 * u)) (3 ^ f.m)]
      have h3 : 3 ^ f.m * (G0 * 21 ^ (3 * u)) * 21 ^ (3 * f.shift) ≤
          3 ^ f.m * grid46 j * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) +
          3 ^ f.m * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) := by
        have hm := Nat.mul_le_mul_right (21 ^ (3 * f.shift)) (Nat.mul_le_mul_left (3 ^ f.m) hgrid_j)
        rw [Nat.mul_add, Nat.add_mul] at hm
        have ha1 : 3 ^ f.m * (grid46 j * 20 ^ (3 * u)) * 21 ^ (3 * f.shift) =
            3 ^ f.m * grid46 j * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) := by
          rw [← Nat.mul_assoc (3 ^ f.m), Nat.mul_assoc (3 ^ f.m * grid46 j)]
        have ha2 : 3 ^ f.m * 20 ^ (3 * u) * 21 ^ (3 * f.shift) =
            3 ^ f.m * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) := Nat.mul_assoc _ _ _
        rwa [ha1, ha2] at hm
      have hdist : (2 ^ f.a * grid46 (j - f.shift) + f.h.toNat) * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) +
          3 ^ f.m * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) =
          2 ^ f.a * grid46 (j - f.shift) * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) +
          (f.h.toNat + 3 ^ f.m) * (20 ^ (3 * u) * 21 ^ (3 * f.shift)) := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      omega
    have hnatZ : ((2 ^ f.a : Nat) : Int) * (grid46 (j - f.shift) : Int) + (f.h.toNat : Int) ≤
        ((3 ^ f.m : Nat) : Int) * (grid46 j : Int) := by exact_mod_cast hnat
    have hh_le : f.h ≤ (f.h.toNat : Int) := by omega
    omega

/-- Forward telescoping shift identity for shrinking maps (`s ≥ 0`). -/
theorem sumRange_shift_forward (F : Nat → Nat) (a s len : Nat) :
    sumRange (fun j => F (j + s)) a len + sumRange F a s =
      sumRange F a len + sumRange F (a + len) s := by
  induction len with
  | zero => simp [sumRange]
  | succ len ih =>
    rw [sumRange]
    have h1 : F (a + len + s) + sumRange F (a + len) s =
        F (a + len) + sumRange F (a + (len + 1)) s := by
      have hidx : a + (len + 1) = (a + len) + 1 := by omega
      rw [hidx, sumRange_add_left, sumRange]
      omega
    -- Wait: rearrange cleanly via `Nat.add_comm`
    have hstep : sumRange (fun j => F (j + s)) a len + F (a + len + s) + sumRange F a s =
        sumRange F a len + (sumRange F (a + len) s + F (a + len + s)) := by omega
    have h2 : sumRange F (a + len) s + F (a + len + s) =
        F (a + len) + sumRange F (a + (len + 1)) s := by
      have hidx : a + (len + 1) = (a + len) + 1 := by omega
      rw [hidx, sumRange_add_left, sumRange]
    rw [hstep, h2, sumRange]
    omega

private theorem list_sum_flatMap46 (L : List α) (g : α → List β) (f : β → Nat) :
    ((L.flatMap g).map f).sum = (L.map fun x => ((g x).map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons x tl ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-! ### 6. Scaling, Boundary-Excess Certificate (`26.27×` Margin), & Theorem 42 -/

/-- Scaling factor `20^(2*j) * 21^(2*(J + S - j))` for `j ≤ J + S`. -/
def scale46 (J j : Nat) : Nat := 20 ^ (2 * j) * 21 ^ (2 * (J + S - j))

/-- `J`-independent base scale `20^(2*j) * 21^(2*(D + S - j))` for `j ≤ D + S`. -/
def baseScale46 (j : Nat) : Nat := 20 ^ (2 * j) * 21 ^ (2 * (D + S - j))

theorem scale46_factor_base {J j : Nat} (hJD : D ≤ J) (hj : j ≤ D + S) :
    scale46 J j = 21 ^ (2 * (J - D)) * baseScale46 j := by
  unfold scale46 baseScale46
  have h1 : 21 ^ (2 * (J + S - j)) = 21 ^ (2 * (J - D)) * 21 ^ (2 * (D + S - j)) := by
    rw [← Nat.pow_add]
    have : 2 * (J + S - j) = 2 * (J - D) + 2 * (D + S - j) := by omega
    rw [this]
  rw [h1, ← Nat.mul_assoc, Nat.mul_comm (20 ^ (2 * j)) (21 ^ (2 * (J - D))), Nat.mul_assoc]

theorem scale46_shift_eq {J j : Nat} {f : PrimMap46} (hf : f ∈ primMaps46) (hjD : D ≤ j) (hjJ : j ≤ J) :
    P_base * scale46 J j =
      mapMult46 f * scale46 J (if f.isShrink then j + f.shift else j - f.shift) := by
  have hval := List.all_eq_true.mp primMaps46_all_valid f hf
  unfold primMap46ValidB at hval
  simp only [Bool.and_eq_true] at hval
  have hgridOk := hval.2
  unfold P_base mapMult46 scale46
  by_cases hshr : f.isShrink = true
  · simp only [hshr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hgridOk ⊢
    have hsS : f.shift ≤ S := hgridOk.1.1.1
    have h20 : 20 ^ (2 * S) * 20 ^ (2 * j) = 20 ^ (2 * (S - f.shift)) * 20 ^ (2 * (j + f.shift)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      have : 2 * S + 2 * j = 2 * (S - f.shift) + 2 * (j + f.shift) := by omega
      rw [this]
    have h21 : 21 ^ (2 * D) * 21 ^ (2 * (J + S - j)) =
        21 ^ (2 * (D + f.shift)) * 21 ^ (2 * (J + S - (j + f.shift))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      have : 2 * D + 2 * (J + S - j) = 2 * (D + f.shift) + 2 * (J + S - (j + f.shift)) := by omega
      rw [this]
    calc 20 ^ (2 * S) * 21 ^ (2 * D) * (20 ^ (2 * j) * 21 ^ (2 * (J + S - j)))
        = (20 ^ (2 * S) * 20 ^ (2 * j)) * (21 ^ (2 * D) * 21 ^ (2 * (J + S - j))) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (21 ^ (2 * D)), Nat.mul_comm (21 ^ (2 * D)) (20 ^ (2 * j)),
                Nat.mul_assoc (20 ^ (2 * j)), ← Nat.mul_assoc]
      _ = (20 ^ (2 * (S - f.shift)) * 20 ^ (2 * (j + f.shift))) *
            (21 ^ (2 * (D + f.shift)) * 21 ^ (2 * (J + S - (j + f.shift)))) := by rw [h20, h21]
      _ = 20 ^ (2 * (S - f.shift)) * 21 ^ (2 * (D + f.shift)) *
            (20 ^ (2 * (j + f.shift)) * 21 ^ (2 * (J + S - (j + f.shift)))) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (20 ^ (2 * (j + f.shift))),
                Nat.mul_comm (20 ^ (2 * (j + f.shift))) (21 ^ (2 * (D + f.shift))),
                Nat.mul_assoc (21 ^ (2 * (D + f.shift))), ← Nat.mul_assoc]
  · have hshrf : f.isShrink = false := by cases h : f.isShrink <;> simp_all
    simp only [hshrf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hgridOk ⊢
    have hdD : f.shift ≤ D := hgridOk.1.1.2
    have h20 : 20 ^ (2 * S) * 20 ^ (2 * j) = 20 ^ (2 * (S + f.shift)) * 20 ^ (2 * (j - f.shift)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      have : 2 * S + 2 * j = 2 * (S + f.shift) + 2 * (j - f.shift) := by omega
      rw [this]
    have h21 : 21 ^ (2 * D) * 21 ^ (2 * (J + S - j)) =
        21 ^ (2 * (D - f.shift)) * 21 ^ (2 * (J + S - (j - f.shift))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      have : 2 * D + 2 * (J + S - j) = 2 * (D - f.shift) + 2 * (J + S - (j - f.shift)) := by omega
      rw [this]
    calc 20 ^ (2 * S) * 21 ^ (2 * D) * (20 ^ (2 * j) * 21 ^ (2 * (J + S - j)))
        = (20 ^ (2 * S) * 20 ^ (2 * j)) * (21 ^ (2 * D) * 21 ^ (2 * (J + S - j))) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (21 ^ (2 * D)), Nat.mul_comm (21 ^ (2 * D)) (20 ^ (2 * j)),
                Nat.mul_assoc (20 ^ (2 * j)), ← Nat.mul_assoc]
      _ = (20 ^ (2 * (S + f.shift)) * 20 ^ (2 * (j - f.shift))) *
            (21 ^ (2 * (D - f.shift)) * 21 ^ (2 * (J + S - (j - f.shift)))) := by rw [h20, h21]
      _ = 20 ^ (2 * (S + f.shift)) * 21 ^ (2 * (D - f.shift)) *
            (20 ^ (2 * (j - f.shift)) * 21 ^ (2 * (J + S - (j - f.shift)))) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (20 ^ (2 * (j - f.shift))),
                Nat.mul_comm (20 ^ (2 * (j - f.shift))) (21 ^ (2 * (D - f.shift))),
                Nat.mul_assoc (21 ^ (2 * (D - f.shift))), ← Nat.mul_assoc]

theorem scale46_upper_tail {J j : Nat} (hj1 : J - D ≤ j) (hj2 : j ≤ J) :
    20 ^ (2 * D) * scale46 J j ≤ 21 ^ (2 * (D + S)) * 20 ^ (2 * J) := by
  unfold scale46
  have h20 : 20 ^ (2 * D) * 20 ^ (2 * j) = 20 ^ (2 * J) * 20 ^ (2 * (D - (J - j))) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have : 2 * D + 2 * j = 2 * J + 2 * (D - (J - j)) := by omega
    rw [this]
  have hle : 20 ^ (2 * (D - (J - j))) ≤ 21 ^ (2 * (D - (J - j))) :=
    Nat.pow_le_pow_left (by decide) _
  calc 20 ^ (2 * D) * (20 ^ (2 * j) * 21 ^ (2 * (J + S - j)))
      = (20 ^ (2 * D) * 20 ^ (2 * j)) * 21 ^ (2 * (J + S - j)) := (Nat.mul_assoc _ _ _).symm
    _ = 20 ^ (2 * J) * (20 ^ (2 * (D - (J - j))) * 21 ^ (2 * (J + S - j))) := by rw [h20, Nat.mul_assoc]
    _ ≤ 20 ^ (2 * J) * (21 ^ (2 * (D - (J - j))) * 21 ^ (2 * (J + S - j))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
    _ = 21 ^ (2 * (D + S)) * 20 ^ (2 * J) := by
          rw [← Nat.pow_add]
          have : 2 * (D - (J - j)) + 2 * (J + S - j) = 2 * (D + S) := by omega
          rw [this, Nat.mul_comm]

/-- Scaled residue count `g46(J, r, j) = resCount81 r (grid46 j) * scale46 J j`. -/
noncomputable def gCount46 (J r j : Nat) : Nat := resCount81 r (grid46 j) * scale46 J j

def pairCoeff (p : Nat × PrimMap46) : Nat := minWeight46 p.2 p.1 * mapMult46 p.2

/-- Exact `J`-independent lower bound on the expanding lower boundary (`j < D`, all `≤ G0`). -/
def EXP_CONST : Nat :=
  (activePairs81.map fun p =>
    if p.2.isShrink then 0
    else pairCoeff p * sumRange (fun j => exactResCount81 p.1 (grid46 j) * baseScale46 j) (D - p.2.shift) p.2.shift).sum

/-- Exact `J`-independent upper bound on the shrinking lower boundary (`j ∈ [D, D + S)`). -/
def SHR_CONST : Nat :=
  (activePairs81.map fun p =>
    if p.2.isShrink then
      pairCoeff p * sumRange (fun j => (grid46 j / 81 + 1) * baseScale46 j) D p.2.shift
    else 0).sum

/-- Pure-`Nat` boundary-excess certificate (`EXP_CONST / SHR_CONST ≈ 26.27×`!). -/
theorem boundary_excess_pass : SHR_CONST + 1 ≤ EXP_CONST := by decide

/-- Explicit constant bounding the upper expanding boundary sum. -/
def K_LHS46 : Nat :=
  71 * (activePairs81.map fun p => if p.2.isShrink then 0 else pairCoeff p * p.2.shift).sum * 21 ^ (2 * (D + S))

/-- Core geometric-grid lower bound: for all `J ≥ D`,
    `21^(2*(J - D)) ≤ K_LHS46 * reachableCount (grid46 J) * 20^(2*J)`. -/
theorem grid_power_law_bound_two_thirds {J : Nat} (hJD : D ≤ J) :
    21 ^ (2 * (J - D)) ≤ K_LHS46 * reachableCount (grid46 J) * 20 ^ (2 * J) := by
  let len := J - D + 1
  have hDlen : D + len = J + 1 := by omega
  -- Step 1: Pointwise scaled inequality for every `j ∈ [D, J]`.
  have hpoint : ∀ j, D ≤ j → j < D + len →
      (activePairs81.map fun p =>
        pairCoeff p * gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)).sum ≤
      P_base * ((List.range 81).map fun r => wt27 r * gCount46 J r j).sum := by
    intro j hjD hjlen
    have hjJ : j ≤ J := by omega
    have hstep := weighted_disjoint_step81 (grid46 j)
      (fun f => grid46 (if f.isShrink then j + f.shift else j - f.shift))
      (fun f hf => grid46_step_bound hf hjD)
    have hmul := Nat.mul_le_mul_left (P_base * scale46 J j) hstep
    have hrhs : P_base * scale46 J j * WCount81 (grid46 j) =
        P_base * ((List.range 81).map fun r => wt27 r * gCount46 J r j).sum := by
      unfold WCount81 gCount46
      rw [Nat.mul_assoc]
      apply congrArg (P_base * ·)
      have hdist : ∀ (L : List Nat),
          scale46 J j * (L.map fun r => wt27 r * resCount81 r (grid46 j)).sum =
          (L.map fun r => wt27 r * (resCount81 r (grid46 j) * scale46 J j)).sum := by
        intro L; induction L with
        | nil => simp
        | cons r tl ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add, ih]
          exact congrArg (· + _) (by rw [Nat.mul_comm (scale46 J j), Nat.mul_assoc])
      exact hdist (List.range 81)
    have hlhs : P_base * scale46 J j *
        (activePairs81.map fun p =>
          minWeight46 p.2 p.1 * resCount81 p.1 (grid46 (if p.2.isShrink then j + p.2.shift else j - p.2.shift))).sum =
        (activePairs81.map fun p =>
          pairCoeff p * gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)).sum := by
      have hgen : ∀ (L : List (Nat × PrimMap46)),
          (∀ p ∈ L, p.2 ∈ primMaps46) →
          P_base * scale46 J j *
            (L.map fun p =>
              minWeight46 p.2 p.1 * resCount81 p.1 (grid46 (if p.2.isShrink then j + p.2.shift else j - p.2.shift))).sum =
          (L.map fun p =>
            pairCoeff p * gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons p tl ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add,
              ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          apply congrArg (· + _)
          have hsc := scale46_shift_eq (hL p (List.mem_cons_self ..)) hjD hjJ
          unfold pairCoeff gCount46
          let w := minWeight46 p.2 p.1
          let c := mapMult46 p.2
          let rc := resCount81 p.1 (grid46 (if p.2.isShrink then j + p.2.shift else j - p.2.shift))
          let sc := scale46 J (if p.2.isShrink then j + p.2.shift else j - p.2.shift)
          calc P_base * scale46 J j * (w * rc)
              = w * (P_base * scale46 J j) * rc := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (P_base * scale46 J j) w]
            _ = w * (c * sc) * rc := by rw [hsc]
            _ = w * c * (rc * sc) := by
                  rw [← Nat.mul_assoc w c sc, Nat.mul_assoc (w * c) sc rc, Nat.mul_comm sc rc]
      exact hgen activePairs81 (fun p hp => (activePairs81_mem.mp hp).2.1)
    rw [← hlhs, ← hrhs]
    exact hmul
  -- Step 2: Sum over `j ∈ [D, J]`.
  have hsum := sumRange_le_of_pointwise hpoint
  rw [sumRange_list_sum, ← sumRange_mul_left, sumRange_list_sum] at hsum
  -- Step 3: 81-row certificate on interior sums.
  have hcert_interior :
      P_base * ((List.range 81).map fun r => wt27 r * sumRange (gCount46 J r) D len).sum ≤
      (activePairs81.map fun p => pairCoeff p * sumRange (gCount46 J p.1) D len).sum := by
    have hgroup :
        (activePairs81.map fun p => pairCoeff p * sumRange (gCount46 J p.1) D len).sum =
        ((List.range 81).map fun r =>
          (primMaps46.map fun f =>
            if r % (3 ^ f.m) == f.domR then minWeight46 f r * mapMult46 f else 0).sum *
            sumRange (gCount46 J r) D len).sum := by
      unfold activePairs81
      rw [list_sum_flatMap46]
      apply congrArg List.sum
      apply List.map_congr_left
      intro r _
      have hfilt : ∀ (L : List PrimMap46),
          (((L.filter fun f => r % 3 ^ f.m == f.domR).map fun f => (r, f)).map
            fun p => pairCoeff p * sumRange (gCount46 J p.1) D len).sum =
          (L.map fun f =>
            if r % 3 ^ f.m == f.domR then minWeight46 f r * mapMult46 f else 0).sum *
            sumRange (gCount46 J r) D len := by
        intro L; induction L with
        | nil => simp
        | cons f tl ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          cases hb : (r % 3 ^ f.m == f.domR)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · simp only [↓reduceIte, List.map_cons, List.sum_cons, Nat.add_mul]
            rw [ih]
            rfl
      exact hfilt primMaps46
    rw [hgroup]
    have hdist_lhs :
        P_base * ((List.range 81).map fun r => wt27 r * sumRange (gCount46 J r) D len).sum =
        ((List.range 81).map fun r => (wt27 r * P_base) * sumRange (gCount46 J r) D len).sum := by
      have hgen : ∀ (L : List Nat),
          P_base * (L.map fun r => wt27 r * sumRange (gCount46 J r) D len).sum =
          (L.map fun r => (wt27 r * P_base) * sumRange (gCount46 J r) D len).sum := by
        intro L; induction L with
        | nil => simp
        | cons r tl ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add, ih]
          exact congrArg (· + _) (by rw [← Nat.mul_assoc, Nat.mul_comm P_base (wt27 r)])
      exact hgen (List.range 81)
    rw [hdist_lhs]
    have hrow : ∀ (L : List Nat), (∀ r ∈ L, r ∈ List.range 81) →
        (L.map fun r => (wt27 r * P_base) * sumRange (gCount46 J r) D len).sum ≤
        (L.map fun r =>
          (primMaps46.map fun f =>
            if r % (3 ^ f.m) == f.domR then minWeight46 f r * mapMult46 f else 0).sum *
            sumRange (gCount46 J r) D len).sum := by
      intro L hL; induction L with
      | nil => exact Nat.le_refl 0
      | cons r tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        have hr_cert := kl_cert81_le (hL r (List.mem_cons_self ..))
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hr_cert)
          (ih (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')))
    exact hrow (List.range 81) (fun _ hr => hr)
  -- Step 4: Combine & apply signed telescoping (`sumRange_shift` for expanding, `sumRange_shift_forward` for shrinking).
  have hcomb :
      (activePairs81.map fun p =>
        pairCoeff p * sumRange (fun j => gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)) D len).sum ≤
      (activePairs81.map fun p => pairCoeff p * sumRange (gCount46 J p.1) D len).sum := by
    have hpull1 :
        (activePairs81.map fun p =>
          sumRange (fun j => pairCoeff p * gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)) D len).sum =
        (activePairs81.map fun p =>
          pairCoeff p * sumRange (fun j => gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)) D len).sum :=
      congrArg List.sum (List.map_congr_left fun p _ => (sumRange_mul_left _ _ D len).symm)
    have hpull2 :
        ((List.range 81).map fun r => sumRange (fun j => wt27 r * gCount46 J r j) D len).sum =
        ((List.range 81).map fun r => wt27 r * sumRange (gCount46 J r) D len).sum :=
      congrArg List.sum (List.map_congr_left fun r _ => (sumRange_mul_left _ _ D len).symm)
    rw [hpull1, hpull2] at hsum
    exact Nat.le_trans hsum hcert_interior
  let expLowerTerm (p : Nat × PrimMap46) : Nat :=
    if p.2.isShrink then 0 else pairCoeff p * sumRange (gCount46 J p.1) (D - p.2.shift) p.2.shift
  let expUpperTerm (p : Nat × PrimMap46) : Nat :=
    if p.2.isShrink then 0 else pairCoeff p * sumRange (gCount46 J p.1) (D + len - p.2.shift) p.2.shift
  let shrLowerTerm (p : Nat × PrimMap46) : Nat :=
    if p.2.isShrink then pairCoeff p * sumRange (gCount46 J p.1) D p.2.shift else 0
  let shrUpperTerm (p : Nat × PrimMap46) : Nat :=
    if p.2.isShrink then pairCoeff p * sumRange (gCount46 J p.1) (D + len) p.2.shift else 0
  have hshift_eq :
      (activePairs81.map fun p =>
        pairCoeff p * sumRange (fun j => gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)) D len).sum +
      (activePairs81.map expUpperTerm).sum + (activePairs81.map shrLowerTerm).sum =
      (activePairs81.map fun p => pairCoeff p * sumRange (gCount46 J p.1) D len).sum +
      (activePairs81.map expLowerTerm).sum + (activePairs81.map shrUpperTerm).sum := by
    have hgen : ∀ (L : List (Nat × PrimMap46)),
        (∀ p ∈ L, p.2.isShrink = false → p.2.shift ≤ D) →
        (L.map fun p =>
          pairCoeff p * sumRange (fun j => gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)) D len).sum +
        (L.map expUpperTerm).sum + (L.map shrLowerTerm).sum =
        (L.map fun p => pairCoeff p * sumRange (gCount46 J p.1) D len).sum +
        (L.map expLowerTerm).sum + (L.map shrUpperTerm).sum := by
      intro L hL; induction L with
      | nil => rfl
      | cons p tl ih =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons]
        have h1 := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        by_cases hshr : p.2.isShrink = true
        · have hsh := sumRange_shift_forward (gCount46 J p.1) D p.2.shift len
          have hmul := congrArg (pairCoeff p * ·) hsh
          rw [Nat.mul_add, Nat.mul_add] at hmul
          have hhead :
              pairCoeff p * sumRange (fun j => gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)) D len +
              expUpperTerm p + shrLowerTerm p =
              pairCoeff p * sumRange (gCount46 J p.1) D len +
              expLowerTerm p + shrUpperTerm p := by
            dsimp only [expUpperTerm, shrLowerTerm, expLowerTerm, shrUpperTerm]
            simp only [hshr, ↓reduceIte]
            omega
          omega
        · have hshrf : p.2.isShrink = false := by cases h : p.2.isShrink <;> simp_all
          have hsh := sumRange_shift (gCount46 J p.1) (hL p (List.mem_cons_self ..) hshrf) len
          have hmul := congrArg (pairCoeff p * ·) hsh
          rw [Nat.mul_add, Nat.mul_add] at hmul
          have hhead :
              pairCoeff p * sumRange (fun j => gCount46 J p.1 (if p.2.isShrink then j + p.2.shift else j - p.2.shift)) D len +
              expUpperTerm p + shrLowerTerm p =
              pairCoeff p * sumRange (gCount46 J p.1) D len +
              expLowerTerm p + shrUpperTerm p := by
            dsimp only [expUpperTerm, shrLowerTerm, expLowerTerm, shrUpperTerm]
            simp only [hshrf, Bool.false_eq_true, ↓reduceIte]
            omega
          omega
    exact hgen activePairs81 fun p hp hshrf => by
      have hf := (activePairs81_mem.mp hp).2.1
      have hval := List.all_eq_true.mp primMaps46_all_valid p.2 hf
      unfold primMap46ValidB at hval
      simp only [Bool.and_eq_true, hshrf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hval
      exact hval.2.1.1.2
  have hboundary :
      (activePairs81.map expLowerTerm).sum ≤
      (activePairs81.map expUpperTerm).sum + (activePairs81.map shrLowerTerm).sum := by
    omega
  -- Step 5: Bound `expLowerTerm ≥ EXP_CONST * 21^(2*(J-D))` and `shrLowerTerm ≤ SHR_CONST * 21^(2*(J-D))`!
  have hexp_lower : EXP_CONST * 21 ^ (2 * (J - D)) ≤ (activePairs81.map expLowerTerm).sum := by
    unfold EXP_CONST
    have hgen : ∀ (L : List (Nat × PrimMap46)),
        (∀ p ∈ L, p ∈ activePairs81) →
        (L.map fun p =>
          if p.2.isShrink then 0
          else pairCoeff p * sumRange (fun j => exactResCount81 p.1 (grid46 j) * baseScale46 j) (D - p.2.shift) p.2.shift).sum *
          21 ^ (2 * (J - D)) ≤
        (L.map expLowerTerm).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons p tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul]
        have htl := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        dsimp only [expLowerTerm]
        by_cases hshr : p.2.isShrink = true
        · simp only [hshr, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; exact htl
        · have hshrf : p.2.isShrink = false := by cases h : p.2.isShrink <;> simp_all
          simp only [hshrf, Bool.false_eq_true, ↓reduceIte]
          rcases activePairs81_mem.mp (hL p (List.mem_cons_self ..)) with ⟨hr, hf, _⟩
          have hval := List.all_eq_true.mp primMaps46_all_valid p.2 hf
          unfold primMap46ValidB at hval
          simp only [Bool.and_eq_true, hshrf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hval
          have hdD : p.2.shift ≤ D := hval.2.1.1.2
          have hhead :
              pairCoeff p * sumRange (fun j => exactResCount81 p.1 (grid46 j) * baseScale46 j) (D - p.2.shift) p.2.shift *
                21 ^ (2 * (J - D)) ≤
              pairCoeff p * sumRange (gCount46 J p.1) (D - p.2.shift) p.2.shift := by
            rw [Nat.mul_assoc]
            apply Nat.mul_le_mul_left
            rw [Nat.mul_comm _ (21 ^ (2 * (J - D))), sumRange_mul_left]
            apply sumRange_le_of_pointwise
            intro j hj1 hj2
            have hjD : j ≤ D := by omega
            have hjDS : j ≤ D + S := by omega
            have hrc := exactResCount81_le_resCount81 hr (grid46_le_G0_of_le_D hjD)
            unfold gCount46
            rw [scale46_factor_base hJD hjDS]
            calc 21 ^ (2 * (J - D)) * (exactResCount81 p.1 (grid46 j) * baseScale46 j)
                = exactResCount81 p.1 (grid46 j) * (21 ^ (2 * (J - D)) * baseScale46 j) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (21 ^ (2 * (J - D))), Nat.mul_assoc]
              _ ≤ resCount81 p.1 (grid46 j) * (21 ^ (2 * (J - D)) * baseScale46 j) :=
                    Nat.mul_le_mul_right _ hrc
          exact Nat.add_le_add hhead htl
    exact hgen activePairs81 (fun _ hp => hp)
  have hshr_lower : (activePairs81.map shrLowerTerm).sum ≤ SHR_CONST * 21 ^ (2 * (J - D)) := by
    unfold SHR_CONST
    have hgen : ∀ (L : List (Nat × PrimMap46)),
        (∀ p ∈ L, p ∈ activePairs81) →
        (L.map shrLowerTerm).sum ≤
        (L.map fun p =>
          if p.2.isShrink then
            pairCoeff p * sumRange (fun j => (grid46 j / 81 + 1) * baseScale46 j) D p.2.shift
          else 0).sum * 21 ^ (2 * (J - D)) := by
      intro L hL; induction L with
      | nil => simp
      | cons p tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul]
        have htl := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        dsimp only [shrLowerTerm]
        by_cases hshr : p.2.isShrink = true
        · simp only [hshr, ↓reduceIte]
          rcases activePairs81_mem.mp (hL p (List.mem_cons_self ..)) with ⟨hr, hf, _⟩
          have hval := List.all_eq_true.mp primMaps46_all_valid p.2 hf
          unfold primMap46ValidB at hval
          simp only [Bool.and_eq_true, hshr, ↓reduceIte, decide_eq_true_eq] at hval
          have hsS : p.2.shift ≤ S := hval.2.1.1.1
          have hhead :
              pairCoeff p * sumRange (gCount46 J p.1) D p.2.shift ≤
              pairCoeff p * sumRange (fun j => (grid46 j / 81 + 1) * baseScale46 j) D p.2.shift *
                21 ^ (2 * (J - D)) := by
            rw [Nat.mul_assoc]
            apply Nat.mul_le_mul_left
            rw [Nat.mul_comm _ (21 ^ (2 * (J - D))), sumRange_mul_left]
            apply sumRange_le_of_pointwise
            intro j hj1 hj2
            have hjDS : j ≤ D + S := by omega
            have hub := resCount81_le_div hr (grid46 j)
            unfold gCount46
            rw [scale46_factor_base hJD hjDS]
            calc resCount81 p.1 (grid46 j) * (21 ^ (2 * (J - D)) * baseScale46 j)
                ≤ (grid46 j / 81 + 1) * (21 ^ (2 * (J - D)) * baseScale46 j) :=
                    Nat.mul_le_mul_right _ hub
              _ = 21 ^ (2 * (J - D)) * ((grid46 j / 81 + 1) * baseScale46 j) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm _ (21 ^ (2 * (J - D))), Nat.mul_assoc]
          exact Nat.add_le_add hhead htl
        · have hshrf : p.2.isShrink = false := by cases h : p.2.isShrink <;> simp_all
          simp only [hshrf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; exact htl
    exact hgen activePairs81 (fun _ hp => hp)
  -- Subtract `SHR_CONST * 21^(2*(J-D))` using `boundary_excess_pass`!
  have hnet_lower : 21 ^ (2 * (J - D)) ≤ (activePairs81.map expUpperTerm).sum := by
    have hdiff : SHR_CONST * 21 ^ (2 * (J - D)) + 21 ^ (2 * (J - D)) ≤ EXP_CONST * 21 ^ (2 * (J - D)) := by
      have hm := Nat.mul_le_mul_right (21 ^ (2 * (J - D))) boundary_excess_pass
      rwa [Nat.add_mul, Nat.one_mul] at hm
    omega
  -- Step 6: Upper bound `20^(2*D) * expUpperTerm ≤ K_LHS46 * reachableCount (grid46 J) * 20^(2*J)`.
  have htight :
      20 ^ (2 * D) * (activePairs81.map expUpperTerm).sum ≤
      K_LHS46 * reachableCount (grid46 J) * 20 ^ (2 * J) := by
    have hgen : ∀ (L : List (Nat × PrimMap46)),
        (∀ p ∈ L, p ∈ activePairs81) →
        20 ^ (2 * D) * (L.map expUpperTerm).sum ≤
        (L.map fun p => if p.2.isShrink then 0 else pairCoeff p * p.2.shift).sum *
          (71 * reachableCount (grid46 J) * (21 ^ (2 * (D + S)) * 20 ^ (2 * J))) := by
      intro L hL; induction L with
      | nil => simp
      | cons p tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
        have htl := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        dsimp only [expUpperTerm]
        by_cases hshr : p.2.isShrink = true
        · simp only [hshr, ↓reduceIte, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]; exact htl
        · have hshrf : p.2.isShrink = false := by cases h : p.2.isShrink <;> simp_all
          simp only [hshrf, Bool.false_eq_true, ↓reduceIte]
          rcases activePairs81_mem.mp (hL p (List.mem_cons_self ..)) with ⟨hr, hf, _⟩
          have hval := List.all_eq_true.mp primMaps46_all_valid p.2 hf
          unfold primMap46ValidB at hval
          simp only [Bool.and_eq_true, hshrf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hval
          have hdD : p.2.shift ≤ D := hval.2.1.1.2
          have hsum_le : 20 ^ (2 * D) * sumRange (gCount46 J p.1) (D + len - p.2.shift) p.2.shift ≤
              p.2.shift * (71 * reachableCount (grid46 J) * (21 ^ (2 * (D + S)) * 20 ^ (2 * J))) := by
            rw [sumRange_mul_left]
            apply sumRange_le_const
            intro j hj1 hj2
            unfold gCount46
            have hjJ : j ≤ J := by omega
            have hj_lo : J - D ≤ j := by omega
            have hres_le : resCount81 p.1 (grid46 j) ≤ 71 * reachableCount (grid46 J) := by
              have h1 := countUpTo_mono (fun k => ReachesZero k ∧ k % 81 = p.1) (grid46_mono hjJ)
              exact Nat.le_trans h1 (Nat.le_trans (resCount81_le_WCount81 hr _) (WCount81_le_71_mul _))
            have hsc_le := scale46_upper_tail hj_lo hjJ
            calc 20 ^ (2 * D) * (resCount81 p.1 (grid46 j) * scale46 J j)
                = resCount81 p.1 (grid46 j) * (20 ^ (2 * D) * scale46 J j) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (20 ^ (2 * D)), Nat.mul_assoc]
              _ ≤ (71 * reachableCount (grid46 J)) * (21 ^ (2 * (D + S)) * 20 ^ (2 * J)) :=
                    Nat.mul_le_mul hres_le hsc_le
          have hhead : 20 ^ (2 * D) * (pairCoeff p * sumRange (gCount46 J p.1) (D + len - p.2.shift) p.2.shift) ≤
              pairCoeff p * p.2.shift * (71 * reachableCount (grid46 J) * (21 ^ (2 * (D + S)) * 20 ^ (2 * J))) := by
            calc 20 ^ (2 * D) * (pairCoeff p * sumRange (gCount46 J p.1) (D + len - p.2.shift) p.2.shift)
                = pairCoeff p * (20 ^ (2 * D) * sumRange (gCount46 J p.1) (D + len - p.2.shift) p.2.shift) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (20 ^ (2 * D)), Nat.mul_assoc]
              _ ≤ pairCoeff p * (p.2.shift * (71 * reachableCount (grid46 J) * (21 ^ (2 * (D + S)) * 20 ^ (2 * J)))) :=
                    Nat.mul_le_mul_left _ hsum_le
              _ = pairCoeff p * p.2.shift * (71 * reachableCount (grid46 J) * (21 ^ (2 * (D + S)) * 20 ^ (2 * J))) :=
                    (Nat.mul_assoc _ _ _).symm
          exact Nat.add_le_add hhead htl
    have hfinal := hgen activePairs81 (fun _ hp => hp)
    have hre :
        (activePairs81.map fun p => if p.2.isShrink then 0 else pairCoeff p * p.2.shift).sum *
          (71 * reachableCount (grid46 J) * (21 ^ (2 * (D + S)) * 20 ^ (2 * J))) =
        K_LHS46 * reachableCount (grid46 J) * 20 ^ (2 * J) := by
      unfold K_LHS46
      let T := (activePairs81.map fun p => if p.2.isShrink then 0 else pairCoeff p * p.2.shift).sum
      let R := reachableCount (grid46 J)
      let B := 21 ^ (2 * (D + S))
      calc T * (71 * R * (B * 20 ^ (2 * J)))
          = (T * 71) * (R * (B * 20 ^ (2 * J))) := by rw [Nat.mul_assoc 71 R, ← Nat.mul_assoc T 71]
        _ = (71 * T) * ((B * R) * 20 ^ (2 * J)) := by
              rw [Nat.mul_comm T 71, ← Nat.mul_assoc R B, Nat.mul_comm R B]
        _ = (71 * T * B) * R * 20 ^ (2 * J) := by
              rw [← Nat.mul_assoc (71 * T), ← Nat.mul_assoc (71 * T)]
    rw [hre] at hfinal
    exact hfinal
  have h20D_ge1 : 1 ≤ 20 ^ (2 * D) := Nat.pow_pos (by decide : 0 < 20)
  have h1 : 21 ^ (2 * (J - D)) ≤ 20 ^ (2 * D) * 21 ^ (2 * (J - D)) := Nat.le_mul_of_pos_left _ h20D_ge1
  exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left _ hnet_lower) htight)

/-- **Theorem 42 (Unconditional $\Omega(N^{2/3})$ Power-Law Lower Bound in `k`-CC)**:
    There exist explicit constants `C > 0` and `N0` such that for every `N ≥ N0`,
    `C * (reachableCount N)^3 ≥ N^2` (i.e. `|{1 ≤ k ≤ N : k ∈ ⋃ Aᵢ}| = Ω(N^(2/3))`). -/
theorem power_law_density_two_thirds :
    ∃ C N0 : Nat, C > 0 ∧ ∀ N ≥ N0, C * (reachableCount N) ^ 3 ≥ N ^ 2 := by
  let A := K_LHS46 * 20 ^ (2 * D)
  let C_const := (G0 * 9261) ^ 2 * A ^ 3
  refine ⟨C_const, G0, ?_, ?_⟩
  · have hK : 0 < K_LHS46 := by decide
    have h20 : 0 < 20 ^ (2 * D) := Nat.pow_pos (by decide : 0 < 20)
    have hA : 0 < A := Nat.mul_pos hK h20
    have hA3 : 0 < A ^ 3 := Nat.pow_pos hA
    exact Nat.mul_pos (by decide : 0 < (G0 * 9261) ^ 2) hA3
  · intro N hN
    have hgridD : grid46 D = G0 := by unfold grid46; simp
    have hN_gridD : grid46 D ≤ N := hgridD ▸ hN
    -- Find `J ≥ D` with `grid46 J ≤ N < grid46 (J + 1)`.
    have hexists_J : ∃ J ≥ D, grid46 J ≤ N ∧ N < grid46 (J + 1) := by
      have hge_lin : ∀ k, grid46 D + k ≤ grid46 (D + k) := by
        intro k; induction k with
        | zero => exact Nat.le_refl _
        | succ k ih =>
          have hstep := grid46_succ_gt (j := D + k) (by omega)
          have heq : D + (k + 1) = (D + k) + 1 := by omega
          rw [heq]; omega
      have hfind : ∀ m, grid46 D ≤ N → N < grid46 (D + m) →
          ∃ J ≥ D, grid46 J ≤ N ∧ N < grid46 (J + 1) := by
        intro m; induction m with
        | zero => intro h1 h2; rw [Nat.add_zero] at h2; omega
        | succ m ih =>
          intro h1 h2
          cases Nat.lt_or_ge N (grid46 (D + m)) with
          | inl hlt => exact ih h1 hlt
          | inr hge =>
            have heq : D + (m + 1) = (D + m) + 1 := by omega
            rw [heq] at h2
            exact ⟨D + m, by omega, hge, h2⟩
      exact hfind (N + 1) hN_gridD
        (Nat.lt_of_lt_of_le (by omega : N < grid46 D + (N + 1)) (hge_lin (N + 1)))
    rcases hexists_J with ⟨J, hJD, hgridJ_le, hN_lt⟩
    let u := J - D
    -- Step A: `21^(2*u) ≤ A * reachableCount N * 20^(2*u)`.
    have hpow_u : 21 ^ (2 * u) ≤ A * reachableCount N * 20 ^ (2 * u) := by
      have hb := grid_power_law_bound_two_thirds hJD
      have hrc := countUpTo_mono ReachesZero hgridJ_le
      have hb2 := Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrc))
      have h20J : 20 ^ (2 * J) = 20 ^ (2 * D) * 20 ^ (2 * u) := by
        rw [← Nat.pow_add]; have : 2 * J = 2 * D + 2 * u := by omega
        rw [this]
      rw [h20J] at hb2
      have hre : K_LHS46 * reachableCount N * (20 ^ (2 * D) * 20 ^ (2 * u)) =
          A * reachableCount N * 20 ^ (2 * u) := by
        dsimp only [A]
        rw [← Nat.mul_assoc, Nat.mul_assoc K_LHS46, Nat.mul_comm (reachableCount N) (20 ^ (2 * D)),
            ← Nat.mul_assoc K_LHS46]
      exact hre ▸ hb2
    -- Step B: Cube both sides: `21^(6*u) ≤ A^3 * (reachableCount N)^3 * 20^(6*u)`.
    have hcube : 21 ^ (6 * u) ≤ A ^ 3 * (reachableCount N) ^ 3 * 20 ^ (6 * u) := by
      have h2 := Nat.mul_le_mul hpow_u hpow_u
      have h3 := Nat.mul_le_mul h2 hpow_u
      have h21_6 : 21 ^ (2 * u) * 21 ^ (2 * u) * 21 ^ (2 * u) = 21 ^ (6 * u) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        have : 2 * u + 2 * u + 2 * u = 6 * u := by omega
        rw [this]
      have h20_6 : 20 ^ (2 * u) * 20 ^ (2 * u) * 20 ^ (2 * u) = 20 ^ (6 * u) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        have : 2 * u + 2 * u + 2 * u = 6 * u := by omega
        rw [this]
      let R := reachableCount N
      let Q := 20 ^ (2 * u)
      have hA3 : A * A * A = A ^ 3 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      have hR3 : R * R * R = R ^ 3 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      have hrhs : (A * R * Q) * (A * R * Q) * (A * R * Q) = A ^ 3 * R ^ 3 * 20 ^ (6 * u) := by
        have hsq_re : (A * R * Q) * (A * R * Q) = ((A * A) * (R * R)) * (Q * Q) := by
          calc (A * R * Q) * (A * R * Q)
              = (A * R) * (Q * (A * R)) * Q := by rw [← Nat.mul_assoc, Nat.mul_assoc (A * R)]
            _ = (A * R) * ((A * R) * Q) * Q := by rw [Nat.mul_comm Q (A * R)]
            _ = ((A * R) * (A * R)) * (Q * Q) := by rw [← Nat.mul_assoc (A * R), Nat.mul_assoc]
            _ = ((A * A) * (R * R)) * (Q * Q) := by
                  apply congrArg (· * (Q * Q))
                  calc (A * R) * (A * R)
                      = A * (R * A) * R := by rw [← Nat.mul_assoc, Nat.mul_assoc A]
                    _ = A * (A * R) * R := by rw [Nat.mul_comm R A]
                    _ = (A * A) * (R * R) := by rw [← Nat.mul_assoc A, Nat.mul_assoc]
        rw [hsq_re]
        calc ((A * A) * (R * R)) * (Q * Q) * (A * R * Q)
            = ((A * A) * (R * R)) * ((Q * Q) * (A * R)) * Q := by
                rw [← Nat.mul_assoc, Nat.mul_assoc ((A * A) * (R * R))]
          _ = ((A * A) * (R * R)) * ((A * R) * (Q * Q)) * Q := by rw [Nat.mul_comm (Q * Q) (A * R)]
          _ = (((A * A) * (R * R)) * (A * R)) * (Q * Q * Q) := by
                rw [← Nat.mul_assoc ((A * A) * (R * R)), Nat.mul_assoc]
          _ = ((A * A * A) * (R * R * R)) * (Q * Q * Q) := by
                apply congrArg (· * (Q * Q * Q))
                calc (A * A) * (R * R) * (A * R)
                    = (A * A) * ((R * R) * A) * R := by rw [← Nat.mul_assoc, Nat.mul_assoc (A * A)]
                  _ = (A * A) * (A * (R * R)) * R := by rw [Nat.mul_comm (R * R) A]
                  _ = (A * A * A) * (R * R * R) := by
                        rw [← Nat.mul_assoc (A * A), Nat.mul_assoc (A * A * A)]
          _ = A ^ 3 * R ^ 3 * 20 ^ (6 * u) := by rw [hA3, hR3, h20_6]
      rw [h21_6, hrhs] at h3
      exact h3
    -- Step C: Upper bound `N < grid46 (J + 1)`: `N * 20^(3*u) ≤ (G0 * 9261) * 21^(3*u)`.
    have hN_le : N * 20 ^ (3 * u) ≤ (G0 * 9261) * 21 ^ (3 * u) := by
      have hle_g : N ≤ grid46 (J + 1) := Nat.le_of_lt hN_lt
      unfold grid46 at hle_g
      have hj1D : D ≤ J + 1 := by omega
      simp only [hj1D, ↓reduceIte] at hle_g
      have hu1 : J + 1 - D = u + 1 := by omega
      rw [hu1] at hle_g
      have hmul := Nat.mul_le_mul_right (20 ^ (3 * (u + 1))) hle_g
      have hdiv := Nat.div_mul_le_self (G0 * 21 ^ (3 * (u + 1))) (20 ^ (3 * (u + 1)))
      have h1 := Nat.le_trans hmul hdiv
      have h20 : 20 ^ (3 * (u + 1)) = 8000 * 20 ^ (3 * u) := by
        have : 3 * (u + 1) = 3 * u + 3 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      have h21 : 21 ^ (3 * (u + 1)) = 9261 * 21 ^ (3 * u) := by
        have : 3 * (u + 1) = 3 * u + 3 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      rw [h20, h21] at h1
      have hL : N * 20 ^ (3 * u) ≤ N * (8000 * 20 ^ (3 * u)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm N 8000, Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by decide : 0 < 8000)
      have hR : G0 * (9261 * 21 ^ (3 * u)) = (G0 * 9261) * 21 ^ (3 * u) := (Nat.mul_assoc _ _ _).symm
      exact Nat.le_trans hL (hR ▸ h1)
    -- Step D: Square `hN_le` and combine with `hcube`, then cancel `20^(6*u) > 0`!
    have hN2 : N ^ 2 * 20 ^ (6 * u) ≤ (G0 * 9261) ^ 2 * 21 ^ (6 * u) := by
      have hsq := Nat.mul_le_mul hN_le hN_le
      have h6u : 3 * u + 3 * u = 6 * u := by omega
      have h20_6 : 20 ^ (3 * u) * 20 ^ (3 * u) = 20 ^ (6 * u) := by rw [← Nat.pow_add, h6u]
      have h21_6 : 21 ^ (3 * u) * 21 ^ (3 * u) = 21 ^ (6 * u) := by rw [← Nat.pow_add, h6u]
      have hN_sq : N * N = N ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      have hG_sq : (G0 * 9261) * (G0 * 9261) = (G0 * 9261) ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      have hL : (N * 20 ^ (3 * u)) * (N * 20 ^ (3 * u)) = N ^ 2 * 20 ^ (6 * u) := by
        calc (N * 20 ^ (3 * u)) * (N * 20 ^ (3 * u))
            = N * (20 ^ (3 * u) * N) * 20 ^ (3 * u) := by rw [← Nat.mul_assoc, Nat.mul_assoc N]
          _ = N * (N * 20 ^ (3 * u)) * 20 ^ (3 * u) := by rw [Nat.mul_comm (20 ^ (3 * u)) N]
          _ = (N * N) * (20 ^ (3 * u) * 20 ^ (3 * u)) := by rw [← Nat.mul_assoc N, Nat.mul_assoc]
          _ = N ^ 2 * 20 ^ (6 * u) := by rw [hN_sq, h20_6]
      have hR : ((G0 * 9261) * 21 ^ (3 * u)) * ((G0 * 9261) * 21 ^ (3 * u)) = (G0 * 9261) ^ 2 * 21 ^ (6 * u) := by
        let B := G0 * 9261
        calc (B * 21 ^ (3 * u)) * (B * 21 ^ (3 * u))
            = B * (21 ^ (3 * u) * B) * 21 ^ (3 * u) := by rw [← Nat.mul_assoc, Nat.mul_assoc B]
          _ = B * (B * 21 ^ (3 * u)) * 21 ^ (3 * u) := by rw [Nat.mul_comm (21 ^ (3 * u)) B]
          _ = (B * B) * (21 ^ (3 * u) * 21 ^ (3 * u)) := by rw [← Nat.mul_assoc B, Nat.mul_assoc]
          _ = B ^ 2 * 21 ^ (6 * u) := by rw [hG_sq, h21_6]
      rw [hL, hR] at hsq
      exact hsq
    have hfinal : N ^ 2 * 20 ^ (6 * u) ≤ (C_const * (reachableCount N) ^ 3) * 20 ^ (6 * u) := by
      have h1 := Nat.mul_le_mul_left ((G0 * 9261) ^ 2) hcube
      have hre : (G0 * 9261) ^ 2 * (A ^ 3 * (reachableCount N) ^ 3 * 20 ^ (6 * u)) =
          (C_const * (reachableCount N) ^ 3) * 20 ^ (6 * u) := by
        dsimp only [C_const]
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hre] at h1
      exact Nat.le_trans hN2 h1
    exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos (by decide : 0 < 20))

end CollatzLean.TwoThirds
