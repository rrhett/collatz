import CollatzLean.PrimitiveMaps

/-!
# CollatzLean.PowerLawDensity

Formalization of **Theorem 41 (Unconditional Power-Law Lower Bound in `k`-CC)**:
Let `ReachesZero k := ∃ i, InFloor i k` be the set of `k`-coordinates whose `L₁(k)` room
reaches `1` under the odd Collatz map, and let
`reachableCount N = |{k ∈ {1, ..., N} | ReachesZero k}|`.

Using a Krasikov–Lagarias style difference-inequality system on residue classes modulo `9`
with 26 expanding primitive `k`-CC reverse maps (14 from `L₁` and 12 from `L₂`, all with
`2^a > 3^m` and `h ≥ 0`), mod-3 weights `w = (5, 5, 4)`, and an exact rational geometric
grid `r = 17/16` (pure `Nat` telescoping sum, zero calculus, zero `Mathlib`), we prove
unconditionally:

  `∃ C N0 : Nat, C > 0 ∧ ∀ N ≥ N0, C * (reachableCount N) ^ 2 ≥ N`,

i.e. `reachableCount N = Ω(N^(1/2))`, strictly beating Krasikov (1989)'s `N^0.4286`.
-/

namespace CollatzLean

open Classical

/-! ### 1. Classical Counting Functions `countUpTo` and `weightedCount` -/

/-- Number of integers `k ∈ {1, ..., N}` satisfying `P k`. -/
noncomputable def countUpTo (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => countUpTo P n + if P (n + 1) then 1 else 0

/-- Weighted count `∑_{1 ≤ k ≤ N, Q k} wt k`. -/
noncomputable def weightedCount (wt : Nat → Nat) (Q : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => weightedCount wt Q n + if Q (n + 1) then wt (n + 1) else 0

theorem countUpTo_mono (P : Nat → Prop) {M N : Nat} (h : M ≤ N) :
    countUpTo P M ≤ countUpTo P N := by
  induction N with
  | zero =>
    have h0 : M = 0 := by omega
    rw [h0]
    exact Nat.le_refl _
  | succ N ih =>
    cases Nat.lt_or_ge M (N + 1) with
    | inl hlt => exact Nat.le_trans (ih (by omega)) (by rw [countUpTo]; omega)
    | inr hge =>
      have heq : M = N + 1 := by omega
      rw [heq]
      exact Nat.le_refl _

theorem countUpTo_congr {P Q : Nat → Prop} {N : Nat}
    (h : ∀ k, 1 ≤ k → k ≤ N → (P k ↔ Q k)) :
    countUpTo P N = countUpTo Q N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [countUpTo, countUpTo]
    have hprev := ih (fun k hk1 hkN => h k hk1 (by omega))
    have htop := h (N + 1) (by omega) (by omega)
    rw [hprev]
    by_cases hp : P (N + 1)
    · have hq : Q (N + 1) := htop.mp hp
      simp only [hp, hq, ↓reduceIte]
    · have hnq : ¬ Q (N + 1) := fun hq => hp (htop.mpr hq)
      simp only [hp, hnq, ↓reduceIte]

theorem countUpTo_pos_of_witness {P : Nat → Prop} {k N : Nat}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hP : P k) : 1 ≤ countUpTo P N := by
  have hk_step : 1 ≤ countUpTo P k := by
    cases k with
    | zero => omega
    | succ k' =>
      rw [countUpTo]
      simp only [hP, ↓reduceIte]
      omega
  exact Nat.le_trans hk_step (countUpTo_mono P hkN)

theorem countUpTo_erase {Q : Nat → Prop} {y N : Nat}
    (hy1 : 1 ≤ y) (hyN : y ≤ N) (hQy : Q y) :
    countUpTo (fun z => Q z ∧ z ≠ y) N + 1 = countUpTo Q N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [countUpTo, countUpTo]
    by_cases heq : N + 1 = y
    · subst heq
      have hsame : countUpTo (fun z => Q z ∧ z ≠ N + 1) N = countUpTo Q N :=
        countUpTo_congr (fun k _ hkN => ⟨fun h => h.1, fun hq => ⟨hq, by omega⟩⟩)
      split
      · rename_i h; exact absurd rfl h.2
      · omega
    · have hyN' : y ≤ N := by omega
      have hih := ih hyN'
      by_cases hq : Q (N + 1)
      · split
        · omega
        · rename_i h; exact absurd ⟨hq, heq⟩ h
      · simp only [hq, false_and, ↓reduceIte]
        omega

/-- Injection principle: if `f` maps `{1..M} ∩ P` injectively into `{1..N} ∩ Q`,
    then `countUpTo P M ≤ countUpTo Q N`. -/
theorem countUpTo_le_of_inj {P Q : Nat → Prop} {f : Nat → Nat} {M N : Nat}
    (hmap : ∀ k, 1 ≤ k → k ≤ M → P k → 1 ≤ f k ∧ f k ≤ N ∧ Q (f k))
    (hinj : ∀ k1 k2, 1 ≤ k1 → k1 ≤ M → 1 ≤ k2 → k2 ≤ M → P k1 → P k2 → f k1 = f k2 → k1 = k2) :
    countUpTo P M ≤ countUpTo Q N := by
  induction M generalizing Q with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    rw [countUpTo]
    by_cases hp : P (M + 1)
    · simp only [hp, ↓reduceIte]
      have hy := hmap (M + 1) (by omega) (by omega) hp
      have hsub : countUpTo P M ≤ countUpTo (fun z => Q z ∧ z ≠ f (M + 1)) N := by
        apply ih (Q := fun z => Q z ∧ z ≠ f (M + 1))
        · intro k hk1 hkM hPk
          have hfk := hmap k hk1 (by omega) hPk
          have hne : f k ≠ f (M + 1) := by
            intro heq
            have hk_eq := hinj k (M + 1) hk1 (by omega) (by omega) (by omega) hPk hp heq
            omega
          exact ⟨hfk.1, hfk.2.1, hfk.2.2, hne⟩
        · intro k1 k2 hk1 hk1M hk2 hk2M hP1 hP2 heq
          exact hinj k1 k2 hk1 (by omega) hk2 (by omega) hP1 hP2 heq
      have herase := countUpTo_erase hy.1 hy.2.1 hy.2.2
      omega
    · simp only [hp, ↓reduceIte, Nat.add_zero]
      exact ih
        (fun k hk1 hkM hPk => hmap k hk1 (by omega) hPk)
        (fun k1 k2 hk1 hk1M hk2 hk2M hP1 hP2 heq =>
          hinj k1 k2 hk1 (by omega) hk2 (by omega) hP1 hP2 heq)

/-- Pairwise disjointness of a list of weighted predicates. -/
def PairwiseDisjointPreds : List (Nat × (Nat → Prop)) → Prop
  | [] => True
  | (_, P) :: rest =>
      (∀ item ∈ rest, ∀ k, 1 ≤ k → ¬ (P k ∧ item.2 k)) ∧ PairwiseDisjointPreds rest

private theorem step_disjoint_le {wt : Nat → Nat} {Q : Nat → Prop} {x : Nat} (hx : 1 ≤ x) :
    ∀ items : List (Nat × (Nat → Prop)),
      PairwiseDisjointPreds items →
      (∀ item ∈ items, ∀ k, 1 ≤ k → item.2 k → Q k ∧ item.1 ≤ wt k) →
      (items.map (fun item => item.1 * (if item.2 x then 1 else 0))).sum ≤
        if Q x then wt x else 0
  | [], _, _ => Nat.zero_le _
  | (c, P) :: rest, ⟨hdisj, hrest_disj⟩, hdom => by
    simp only [List.map_cons, List.sum_cons]
    by_cases hp : P x
    · have hQx := hdom (c, P) (List.mem_cons_self ..) x hx hp
      have hrest_zero : (rest.map (fun item => item.1 * (if item.2 x then 1 else 0))).sum = 0 := by
        clear hrest_disj hdom hQx
        induction rest with
        | nil => rfl
        | cons it tl ihtl =>
          simp only [List.map_cons, List.sum_cons]
          have hnot : ¬ it.2 x := fun h => hdisj it (List.mem_cons_self ..) x hx ⟨hp, h⟩
          simp only [hnot, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
          exact ihtl (fun it' hit' => hdisj it' (List.mem_cons_of_mem _ hit'))
      simp only [hp, hQx.1, ↓reduceIte, Nat.mul_one, hrest_zero, Nat.add_zero]
      exact hQx.2
    · simp only [hp, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      exact step_disjoint_le hx rest hrest_disj (fun it hit => hdom it (List.mem_cons_of_mem _ hit))

theorem weightedCount_ge_disjoint_sum {wt : Nat → Nat} {Q : Nat → Prop}
    (items : List (Nat × (Nat → Prop)))
    (hdisj : PairwiseDisjointPreds items)
    (hdom : ∀ item ∈ items, ∀ k, 1 ≤ k → item.2 k → Q k ∧ item.1 ≤ wt k)
    (N : Nat) :
    (items.map (fun item => item.1 * countUpTo item.2 N)).sum ≤ weightedCount wt Q N := by
  induction N with
  | zero =>
    have h0 : (items.map (fun item => item.1 * countUpTo item.2 0)).sum = 0 := by
      clear hdisj hdom
      induction items with
      | nil => rfl
      | cons it tl ih =>
        simp only [List.map_cons, List.sum_cons, countUpTo, Nat.mul_zero, Nat.zero_add]
        exact ih
    rw [h0]
    exact Nat.zero_le _
  | succ N ih =>
    rw [weightedCount]
    have hsplit :
        (items.map (fun item => item.1 * countUpTo item.2 (N + 1))).sum =
        (items.map (fun item => item.1 * countUpTo item.2 N)).sum +
        (items.map (fun item => item.1 * (if item.2 (N + 1) then 1 else 0))).sum := by
      clear hdisj hdom ih
      induction items with
      | nil => rfl
      | cons it tl ihtl =>
        rw [List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, ihtl]
        rw [countUpTo, Nat.mul_add]
        omega
    rw [hsplit]
    have hstep := step_disjoint_le (wt := wt) (Q := Q) (by omega : 1 ≤ N + 1) items hdisj hdom
    omega

theorem weightedCount_le_const_mul {wt : Nat → Nat} {Q : Nat → Prop} {B : Nat}
    (hB : ∀ k, wt k ≤ B) (N : Nat) :
    weightedCount wt Q N ≤ B * countUpTo Q N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    rw [weightedCount, countUpTo, Nat.mul_add]
    by_cases hq : Q (N + 1)
    · simp only [hq, ↓reduceIte, Nat.mul_one]
      have := hB (N + 1)
      omega
    · simp only [hq, ↓reduceIte, Nat.mul_zero]
      omega

/-! ### 2. `k`-CC Reachability Counts & Mod-3 Weights -/

/-- `k` lies on some floor `Aᵢ` (equivalently, `L₁(k)` reaches `1`). -/
def ReachesZero (k : Nat) : Prop := ∃ i : Nat, InFloor i k

/-- Number of reachable `k ∈ {1, ..., N}`. -/
noncomputable def reachableCount (N : Nat) : Nat := countUpTo ReachesZero N

/-- Number of reachable `k ∈ {1, ..., N}` with `k ≡ r (mod 9)`. -/
noncomputable def resCount (r N : Nat) : Nat :=
  countUpTo (fun k => ReachesZero k ∧ k % 9 = r) N

/-- Mod-3 weight vector `w = (5, 5, 4)` extended periodically to `r mod 9`. -/
def wtMod3 (r : Nat) : Nat := if r % 3 = 2 then 4 else 5

/-- Weighted count over residues `0..8`. -/
noncomputable def WCount (N : Nat) : Nat :=
  ((List.range 9).map (fun r => wtMod3 r * resCount r N)).sum

theorem weightedCount_eq_WCount (N : Nat) :
    weightedCount (fun k => wtMod3 (k % 9)) ReachesZero N = WCount N := by
  induction N with
  | zero =>
    unfold WCount resCount
    simp [weightedCount, countUpTo, List.range, List.range.loop]
  | succ N ih =>
    rw [weightedCount, ih]
    unfold WCount resCount
    have hr9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
    rw [hr9]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, countUpTo, Nat.mul_add]
    have hmod : (N + 1) % 9 < 9 := Nat.mod_lt _ (by decide)
    by_cases hR : ReachesZero (N + 1)
    · simp only [hR, true_and, ↓reduceIte]
      have hcase : (N + 1) % 9 = 0 ∨ (N + 1) % 9 = 1 ∨ (N + 1) % 9 = 2 ∨
          (N + 1) % 9 = 3 ∨ (N + 1) % 9 = 4 ∨ (N + 1) % 9 = 5 ∨
          (N + 1) % 9 = 6 ∨ (N + 1) % 9 = 7 ∨ (N + 1) % 9 = 8 := by omega
      rcases hcase with h | h | h | h | h | h | h | h | h <;>
        simp [h, wtMod3] <;> omega
    · simp only [hR, false_and, ↓reduceIte, Nat.mul_zero, Nat.add_zero]

theorem WCount_le_five_mul (N : Nat) : WCount N ≤ 5 * reachableCount N := by
  rw [← weightedCount_eq_WCount]
  apply weightedCount_le_const_mul
  intro k
  unfold wtMod3
  split <;> omega

theorem resCount_le_WCount {r : Nat} (hr : r < 9) (N : Nat) : resCount r N ≤ WCount N := by
  unfold WCount
  have hr9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [hr9]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hw0 : wtMod3 0 = 5 := rfl
  have hw1 : wtMod3 1 = 5 := rfl
  have hw2 : wtMod3 2 = 4 := rfl
  have hw3 : wtMod3 3 = 5 := rfl
  have hw4 : wtMod3 4 = 5 := rfl
  have hw5 : wtMod3 5 = 4 := rfl
  have hw6 : wtMod3 6 = 5 := rfl
  have hw7 : wtMod3 7 = 5 := rfl
  have hw8 : wtMod3 8 = 4 := rfl
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]
  have hcase : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Base witness: `k = 2` is on floor `A₁` (since `forwardK 2 = 0`). -/
theorem reachesZero_two : ReachesZero 2 := by
  have hL1 : forwardSteps 2 = 1 ∧ forwardK 2 = 0 :=
    (L1_reverse_complete 0 2).mpr ⟨3, by decide⟩
  exact ⟨1, InFloor.step InFloor.zero ⟨by omega, hL1.2⟩⟩

/-! ### 3. The 26 Expanding Primitive `k`-CC Reverse Maps (`m ∈ {1, 2}`, `a ≤ 15`) -/

/-- Specification of an expanding primitive `k`-CC reverse map `k' = (2^a * k + h) / 3^m`. -/
structure PrimMap where
  m : Nat       -- 1 (`L₁`) or 2 (`L₂`)
  param1 : Nat  -- `j` if `m = 1`, `t` if `m = 2`
  param2 : Nat  -- `0` if `m = 1`, `d ∈ {0, 1}` if `m = 2`
  a : Nat       -- exponent of 2 in numerator
  h : Nat       -- constant term (`≥ 0`)
  domR : Nat    -- domain residue modulo `3^m`
  lag : Nat     -- integer lag `d_f` on the `r = 17/16` grid
deriving DecidableEq

/-- Base grid scale `X0 = 64` and maximum lag `D = 77`. -/
def X0 : Nat := 64
def D : Nat := 77

/-- The 26 expanding primitive `k`-CC reverse maps (`a ≤ 15`, `m ∈ {1, 2}`). -/
def primMaps : List PrimMap := [
  -- 14 Layer-1 maps: `3 * k' = 2^(j + 2) * k + aL1 j`
  ⟨1,  0, 0,  2,    0, 0,  3⟩,
  ⟨1,  1, 0,  3,    1, 1,  9⟩,
  ⟨1,  2, 0,  4,    2, 1, 14⟩,
  ⟨1,  3, 0,  5,    6, 0, 20⟩,
  ⟨1,  4, 0,  6,   10, 2, 26⟩,
  ⟨1,  5, 0,  7,   26, 2, 31⟩,
  ⟨1,  6, 0,  8,   42, 0, 37⟩,
  ⟨1,  7, 0,  9,  106, 1, 43⟩,
  ⟨1,  8, 0, 10,  170, 1, 49⟩,
  ⟨1,  9, 0, 11,  426, 0, 54⟩,
  ⟨1, 10, 0, 12,  682, 2, 60⟩,
  ⟨1, 11, 0, 13, 1706, 2, 66⟩,
  ⟨1, 12, 0, 14, 2730, 0, 71⟩,
  ⟨1, 13, 0, 15, 6826, 1, 77⟩,
  -- 12 expanding Layer-2 maps: `9 * k' = 2^(3 + d) * 4^t * k + (2^(1 + d) * 4^t - (4^t + 2))`
  ⟨2, 1, 0,  5,    2, 5, 11⟩,
  ⟨2, 2, 0,  7,   14, 2, 22⟩,
  ⟨2, 3, 0,  9,   62, 8, 34⟩,
  ⟨2, 4, 0, 11,  254, 5, 45⟩,
  ⟨2, 5, 0, 13, 1022, 2, 57⟩,
  ⟨2, 6, 0, 15, 4094, 8, 68⟩,
  ⟨2, 0, 1,  4,    1, 5,  5⟩,
  ⟨2, 1, 1,  6,   10, 8, 17⟩,
  ⟨2, 2, 1,  8,   46, 2, 28⟩,
  ⟨2, 3, 1, 10,  190, 5, 40⟩,
  ⟨2, 4, 1, 12,  766, 8, 51⟩,
  ⟨2, 5, 1, 14, 3070, 2, 62⟩
]

/-- Evaluation of a primitive reverse map. -/
def evalMap (f : PrimMap) (k : Nat) : Nat := (2 ^ f.a * k + f.h) / 3 ^ f.m

/-- Minimum weight of `w (evalMap f k % 9)` for `k ≡ r (mod 9)`. -/
def minWeight (f : PrimMap) (r : Nat) : Nat :=
  if f.m = 1 then wtMod3 (((2 ^ f.a * r + f.h) / 3) % 3) else 4

/-- Decidable validity check for a single `PrimMap`. -/
def primMapValidB (f : PrimMap) : Bool :=
  let formulaOk :=
    if f.m == 1 then
      f.a == f.param1 + 2 && f.h == aL1 f.param1
    else if f.m == 2 then
      f.param2 ≤ 1 &&
      f.a == 3 + f.param2 + 2 * f.param1 &&
      4 ^ f.param1 + 2 ≤ 2 ^ (1 + f.param2) * 4 ^ f.param1 &&
      f.h == 2 ^ (1 + f.param2) * 4 ^ f.param1 - (4 ^ f.param1 + 2)
    else false
  let divOk := (2 ^ f.a * f.domR + f.h) % (3 ^ f.m) == 0
  let lagOk := 1 ≤ f.lag && f.lag ≤ D
  let expOk := 2 ^ f.a * 16 ^ (2 * f.lag) < 3 ^ f.m * 17 ^ (2 * f.lag)
  let x0Ok :=
    (f.h + 3 ^ f.m) * 16 ^ (2 * f.lag) ≤
      X0 * (3 ^ f.m * 17 ^ (2 * f.lag) - 2 ^ f.a * 16 ^ (2 * f.lag))
  formulaOk && divOk && lagOk && expOk && x0Ok

theorem primMaps_all_valid : primMaps.all primMapValidB = true := by decide

/-- Pairwise monotonicity of `h` in `a` within each layer `m`, plus distinctness of `(m, a)`. -/
def primMapsMonotoneB : Bool :=
  primMaps.all fun f1 =>
    primMaps.all fun f2 =>
      if f1.m == f2.m then
        if f1.a < f2.a then f1.h < f2.h
        else if f1.a == f2.a then f1 == f2
        else f2.h < f1.h
      else true

theorem primMaps_monotone : primMapsMonotoneB = true := by decide

theorem primMaps_nodup : primMaps.Nodup := by decide

/-- Exact pure-`Nat` Krasikov–Lagarias certificate for all 9 residues mod 9! -/
def klCertRowB (r : Nat) : Bool :=
  let lhs :=
    (primMaps.map fun f =>
      if r % (3 ^ f.m) == f.domR then
        minWeight f r * (16 ^ f.lag * 17 ^ (D - f.lag))
      else 0).sum
  wtMod3 r * 17 ^ D ≤ lhs

theorem kl_certificate_all_9 : (List.range 9).all klCertRowB = true := by decide

theorem kl_cert_le {r : Nat} (hr : r ∈ List.range 9) :
    wtMod3 r * 17 ^ D ≤
      (primMaps.map fun f =>
        if r % (3 ^ f.m) == f.domR then
          minWeight f r * (16 ^ f.lag * 17 ^ (D - f.lag))
        else 0).sum := by
  have h := List.all_eq_true.mp kl_certificate_all_9 r hr
  unfold klCertRowB at h
  exact of_decide_eq_true h

/-! ### 4. Soundness, Disjointness, and Weight Bounds for `primMaps` -/

private theorem two_pow_two_mul_aux (t : Nat) : 2 ^ (2 * t) = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h, Nat.pow_add, Nat.pow_succ, ih]; rfl

private theorem primMap_m_eq_1_or_2 {f : PrimMap} (hf : f ∈ primMaps) : f.m = 1 ∨ f.m = 2 := by
  have hval : primMapValidB f = true := List.all_eq_true.mp primMaps_all_valid f hf
  unfold primMapValidB at hval
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  have hform := hval.1.1.1.1
  by_cases h1 : f.m = 1
  · exact Or.inl h1
  · by_cases h2 : f.m = 2
    · exact Or.inr h2
    · simp only [h1, h2, ↓reduceIte] at hform
      exact absurd hform Bool.false_ne_true

private theorem primMap_dom_of_mod9 {f : PrimMap} (hf : f ∈ primMaps) {r k : Nat}
    (hkr : k % 9 = r) (hdom : r % 3 ^ f.m = f.domR) : k % 3 ^ f.m = f.domR := by
  rcases primMap_m_eq_1_or_2 hf with hm1 | hm2
  · rw [hm1] at hdom ⊢
    have : k % 3 = (k % 9) % 3 := by omega
    rw [this, hkr]; exact hdom
  · rw [hm2] at hdom ⊢
    have h9 : 3 ^ 2 = 9 := rfl
    rw [h9] at hdom ⊢
    have : k % 9 = (k % 9) % 9 := (Nat.mod_mod k 9).symm
    rw [this, hkr]; exact hdom

theorem primMap_sound {f : PrimMap} (hf : f ∈ primMaps) {k : Nat}
    (hk1 : 1 ≤ k) (hdom : k % (3 ^ f.m) = f.domR) :
    3 ^ f.m * evalMap f k = 2 ^ f.a * k + f.h ∧
    1 ≤ evalMap f k ∧
    forwardSteps (evalMap f k) = f.m ∧
    forwardK (evalMap f k) = k := by
  have hval : primMapValidB f = true := List.all_eq_true.mp primMaps_all_valid f hf
  unfold primMapValidB at hval
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨⟨hform, hdiv⟩, _⟩, _⟩, _⟩
  have hmod0 : (2 ^ f.a * k + f.h) % 3 ^ f.m = 0 := by
    have hq : k = 3 ^ f.m * (k / 3 ^ f.m) + f.domR := by
      rw [← hdom]; exact (Nat.div_add_mod k (3 ^ f.m)).symm
    rw [hq, Nat.mul_add]
    have h1 : 2 ^ f.a * (3 ^ f.m * (k / 3 ^ f.m)) + 2 ^ f.a * f.domR + f.h =
        3 ^ f.m * (2 ^ f.a * (k / 3 ^ f.m)) + (2 ^ f.a * f.domR + f.h) := by
      have : 2 ^ f.a * (3 ^ f.m * (k / 3 ^ f.m)) = 3 ^ f.m * (2 ^ f.a * (k / 3 ^ f.m)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ f.a) (3 ^ f.m), Nat.mul_assoc]
      omega
    rw [h1, Nat.mul_add_mod, hdiv]
  have hmul : 3 ^ f.m * evalMap f k = 2 ^ f.a * k + f.h := by
    unfold evalMap
    have := Nat.div_add_mod (2 ^ f.a * k + f.h) (3 ^ f.m)
    omega
  rcases primMap_m_eq_1_or_2 hf with hm1 | hm2
  · simp only [hm1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hform
    rcases hform with ⟨ha, hh⟩
    have hkp1 : 1 ≤ evalMap f k := by
      have h2a : 2 ^ f.a ≥ 4 := by
        rw [ha, Nat.pow_add]
        have : 2 ^ f.param1 ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
        omega
      rw [hm1] at hmul
      have : 2 ^ f.a * k ≥ 4 := Nat.le_trans h2a (Nat.le_mul_of_pos_right _ hk1)
      omega
    have hrev : forwardSteps (evalMap f k) = 1 ∧ forwardK (evalMap f k) = k := by
      apply (L1_reverse_complete k (evalMap f k)).mpr
      refine ⟨f.param1, ?_⟩
      rw [hm1, ha, hh] at hmul
      simpa using hmul
    exact ⟨hmul, hkp1, by rw [hm1]; exact hrev.1, hrev.2⟩
  · rw [hm2] at hform
    simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hform
    rcases hform with ⟨⟨⟨hd, ha⟩, hsub_le⟩, hh⟩
    have hkp1 : 1 ≤ evalMap f k := by
      have h2a : 2 ^ f.a ≥ 16 := by
        have hge : f.a ≥ 4 := by
          cases hd2 : f.param2 with
          | zero =>
            cases ht1 : f.param1 with
            | zero => rw [hd2, ht1] at hsub_le; simp at hsub_le
            | succ t' => rw [hd2, ht1] at ha; omega
          | succ d' => rw [hd2] at ha; omega
        exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
      rw [hm2] at hmul
      have : 2 ^ f.a * k ≥ 16 := Nat.le_trans h2a (Nat.le_mul_of_pos_right _ hk1)
      omega
    have hrev : forwardSteps (evalMap f k) = 2 ∧ forwardK (evalMap f k) = k := by
      apply (Ln_reverse_complete (n := 2) (by omega) k (evalMap f k)).mpr
      refine ⟨f.param1, f.param2, hd, ?_⟩
      have h2pow : 2 ^ f.a = 2 ^ (2 + 1 + f.param2) * 4 ^ f.param1 := by
        rw [ha, Nat.pow_add, two_pow_two_mul_aux]
      have hhmul : 3 ^ 2 * evalMap f k = 2 ^ f.a * k + f.h := by simpa [hm2] using hmul
      have hsub_nat : f.h + (4 ^ f.param1 + 2) = 2 ^ (1 + f.param2) * 4 ^ f.param1 := by
        rw [hh]; omega
      rw [← h2pow]
      have h1 : ((3 ^ 2 : Nat) : Int) * (evalMap f k : Int) =
          ((2 ^ f.a : Nat) : Int) * (k : Int) + (f.h : Int) := by
        exact_mod_cast hhmul
      have h2 : (f.h : Int) = ((2 ^ (2 - 1 + f.param2) * 4 ^ f.param1 : Nat) : Int) -
          ((3 ^ (2 - 2) * (4 ^ f.param1 + 2) : Nat) : Int) := by
        have h30 : 3 ^ (2 - 2) = 1 := rfl
        have h21 : 2 - 1 + f.param2 = 1 + f.param2 := rfl
        rw [h30, h21, Nat.one_mul]
        omega
      rw [← h2]
      exact h1
    exact ⟨hmul, hkp1, by rw [hm2]; exact hrev.1, hrev.2⟩

theorem primMap_disjoint {f1 f2 : PrimMap} (hf1 : f1 ∈ primMaps) (hf2 : f2 ∈ primMaps)
    {k1 k2 : Nat} (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hd1 : k1 % 3 ^ f1.m = f1.domR) (hd2 : k2 % 3 ^ f2.m = f2.domR)
    (heq : evalMap f1 k1 = evalMap f2 k2) :
    f1 = f2 ∧ k1 = k2 := by
  have hs1 := primMap_sound hf1 hk1 hd1
  have hs2 := primMap_sound hf2 hk2 hd2
  have hm : f1.m = f2.m := by rw [← hs1.2.2.1, heq, hs2.2.2.1]
  have hk : k1 = k2 := by rw [← hs1.2.2.2, heq, hs2.2.2.2]
  subst hk
  have hlin : 2 ^ f1.a * k1 + f1.h = 2 ^ f2.a * k1 + f2.h := by
    rw [← hs1.1, heq, hm, hs2.1]
  have hmon := List.all_eq_true.mp (List.all_eq_true.mp primMaps_monotone f1 hf1) f2 hf2
  simp only [hm, beq_self_eq_true, ↓reduceIte] at hmon
  cases Nat.lt_or_ge f1.a f2.a with
  | inl hlt =>
    simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hmon
    have hpow : 2 ^ f1.a < 2 ^ f2.a := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have hmul_lt : 2 ^ f1.a * k1 < 2 ^ f2.a * k1 := Nat.mul_lt_mul_of_pos_right hpow hk1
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
      have hmul_lt : 2 ^ f2.a * k1 < 2 ^ f1.a * k1 := Nat.mul_lt_mul_of_pos_right hpow hk1
      omega

theorem primMap_minWeight_le {f : PrimMap} (hf : f ∈ primMaps) {r k : Nat}
    (hk1 : 1 ≤ k) (hkr : k % 9 = r) (hdom : r % 3 ^ f.m = f.domR) :
    minWeight f r ≤ wtMod3 (evalMap f k % 9) := by
  unfold minWeight
  by_cases hm1 : f.m = 1
  · simp only [hm1, ↓reduceIte]
    have hkdom := primMap_dom_of_mod9 hf hkr hdom
    have hmul := (primMap_sound hf hk1 hkdom).1
    rw [hm1] at hmul
    let q := k / 9
    have hq : k = 9 * q + r := by rw [← hkr]; exact (Nat.div_add_mod k 9).symm
    have hdiv3 : (2 ^ f.a * r + f.h) % 3 = 0 := by
      have hval := List.all_eq_true.mp primMaps_all_valid f hf
      unfold primMapValidB at hval
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      have hdiv := hval.1.1.1.2
      rw [hm1] at hdiv hdom
      let rq := r / 3
      have hrq : r = 3 * rq + f.domR := by rw [← hdom]; exact (Nat.div_add_mod r 3).symm
      rw [hrq, Nat.mul_add]
      have hre : 2 ^ f.a * (3 * rq) + 2 ^ f.a * f.domR + f.h =
          3 * (2 ^ f.a * rq) + (2 ^ f.a * f.domR + f.h) := by
        have : 2 ^ f.a * (3 * rq) = 3 * (2 ^ f.a * rq) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ f.a) 3, Nat.mul_assoc]
        omega
      rw [hre, Nat.mul_add_mod]
      simpa using hdiv
    have hmod3 : evalMap f k % 3 = ((2 ^ f.a * r + f.h) / 3) % 3 := by
      have hstep1 : 2 ^ f.a * (9 * q) = 9 * (2 ^ f.a * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ f.a) 9, Nat.mul_assoc]
      have hstep2 : 3 * ((2 ^ f.a * r + f.h) / 3) = 2 ^ f.a * r + f.h := by
        have := Nat.div_add_mod (2 ^ f.a * r + f.h) 3; omega
      have hmul_q : 3 * evalMap f k = 9 * (2 ^ f.a * q) + 3 * ((2 ^ f.a * r + f.h) / 3) := by
        have h1 : 3 * evalMap f k = 2 ^ f.a * (9 * q + r) + f.h := by
          have h0 : 3 * evalMap f k = 2 ^ f.a * k + f.h := by simpa using hmul
          rw [h0, ← hq]
        rw [Nat.mul_add, hstep1] at h1
        omega
      have heval : evalMap f k = 3 * (2 ^ f.a * q) + (2 ^ f.a * r + f.h) / 3 := by omega
      rw [heval, Nat.mul_add_mod]
    unfold wtMod3
    have h93 : (evalMap f k % 9) % 3 = evalMap f k % 3 := by omega
    rw [h93, hmod3, Nat.mod_mod]
    exact Nat.le_refl _
  · simp only [hm1, ↓reduceIte]
    unfold wtMod3
    split <;> omega

/-! ### 5. One-Step Weighted Disjointness Inequality at Any `N` -/

/-- Image predicate of `f` restricted to reachable `k ∈ {1, ..., M}` with `k ≡ r (mod 9)`. -/
def ImagePred (f : PrimMap) (r M : Nat) (k' : Nat) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ M ∧ ReachesZero k ∧ k % 9 = r ∧ evalMap f k = k'

/-- All active `(r, f)` pairs across `r ∈ 0..8` and `f ∈ primMaps`. -/
def activePairs : List (Nat × PrimMap) :=
  (List.range 9).flatMap fun r =>
    (primMaps.filter fun f => r % (3 ^ f.m) == f.domR).map fun f => (r, f)

private theorem activePairs_nodup : activePairs.Nodup := by decide

private theorem activePairs_mem {r : Nat} {f : PrimMap} :
    (r, f) ∈ activePairs ↔ r < 9 ∧ f ∈ primMaps ∧ r % (3 ^ f.m) = f.domR := by
  unfold activePairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨r', hr', f', ⟨hf', hdom⟩, hpair⟩
    cases hpair
    exact ⟨hr', hf', hdom⟩
  · rintro ⟨hr, hf, hdom⟩
    exact ⟨r, hr, f, ⟨hf, hdom⟩, rfl⟩

theorem weighted_disjoint_step (N : Nat) (Mof : PrimMap → Nat)
    (hMof : ∀ f ∈ primMaps, 2 ^ f.a * Mof f + f.h ≤ 3 ^ f.m * N) :
    (activePairs.map fun p => minWeight p.2 p.1 * resCount p.1 (Mof p.2)).sum ≤ WCount N := by
  rw [← weightedCount_eq_WCount]
  let items : List (Nat × (Nat → Prop)) :=
    activePairs.map fun p => (minWeight p.2 p.1, ImagePred p.2 p.1 (Mof p.2))
  have hinj_sum :
      (activePairs.map fun p => minWeight p.2 p.1 * resCount p.1 (Mof p.2)).sum ≤
      (items.map fun it => it.1 * countUpTo it.2 N).sum := by
    have hmap_le : ∀ (L : List (Nat × PrimMap)),
        (∀ p ∈ L, p ∈ activePairs) →
        (L.map fun p => minWeight p.2 p.1 * resCount p.1 (Mof p.2)).sum ≤
        (L.map fun p => minWeight p.2 p.1 * countUpTo (ImagePred p.2 p.1 (Mof p.2)) N).sum := by
      intro L hL
      induction L with
      | nil => exact Nat.le_refl 0
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases activePairs_mem.mp (hL p (List.mem_cons_self ..)) with ⟨_, hf, hdom⟩
        have hcount : resCount p.1 (Mof p.2) ≤ countUpTo (ImagePred p.2 p.1 (Mof p.2)) N := by
          unfold resCount
          apply countUpTo_le_of_inj (f := evalMap p.2)
          · intro k hk1 hkM ⟨hRk, hkr⟩
            have hkdom := primMap_dom_of_mod9 hf hkr hdom
            have hs := primMap_sound hf hk1 hkdom
            have hleN : evalMap p.2 k ≤ N := by
              have h1 := hMof p.2 hf
              have h2 : 2 ^ p.2.a * k ≤ 2 ^ p.2.a * Mof p.2 := Nat.mul_le_mul_left _ hkM
              have h3 : 3 ^ p.2.m * evalMap p.2 k ≤ 3 ^ p.2.m * N := by omega
              exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide : 0 < 3))
            exact ⟨hs.2.1, hleN, k, hk1, hkM, hRk, hkr, rfl⟩
          · intro k1 k2 hk1 _ hk2 _ ⟨_, hkr1⟩ ⟨_, hkr2⟩ heq
            exact (primMap_disjoint hf hf hk1 hk2
              (primMap_dom_of_mod9 hf hkr1 hdom) (primMap_dom_of_mod9 hf hkr2 hdom) heq).2
        have htl := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        have hmul := Nat.mul_le_mul_left (minWeight p.2 p.1) hcount
        omega
    simpa [items, List.map_map, Function.comp_def] using hmap_le activePairs (fun _ hp => hp)
  have hdisj_items : PairwiseDisjointPreds items := by
    have hgen : ∀ (L : List (Nat × PrimMap)),
        L.Nodup → (∀ p ∈ L, p ∈ activePairs) →
        PairwiseDisjointPreds (L.map fun p => (minWeight p.2 p.1, ImagePred p.2 p.1 (Mof p.2))) := by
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
        rcases activePairs_mem.mp (hsub p (List.mem_cons_self ..)) with ⟨_, hf1, hdom1⟩
        rcases activePairs_mem.mp (hsub q (List.mem_cons_of_mem _ hq_mem)) with ⟨_, hf2, hdom2⟩
        have hpair_eq := primMap_disjoint hf1 hf2 hk1 hk2
          (primMap_dom_of_mod9 hf1 hkr1 hdom1) (primMap_dom_of_mod9 hf2 hkr2 hdom2) (heq1.trans heq2.symm)
        have hr_eq : p.1 = q.1 := by rw [← hkr1, hpair_eq.2, hkr2]
        have hpq : p = q := Prod.ext hr_eq hpair_eq.1
        exact hnd.1 (hpq ▸ hq_mem)
    exact hgen activePairs activePairs_nodup (fun _ hp => hp)
  have hdom_items : ∀ it ∈ items, ∀ k', 1 ≤ k' → it.2 k' →
      ReachesZero k' ∧ it.1 ≤ wtMod3 (k' % 9) := by
    intro it hit k' _ hP
    rw [List.mem_map] at hit
    rcases hit with ⟨p, hp_mem, rfl⟩
    rcases hP with ⟨k, hk1, _, ⟨i, hi⟩, hkr, heq⟩
    rcases activePairs_mem.mp hp_mem with ⟨_, hf, hdom⟩
    have hs := primMap_sound hf hk1 (primMap_dom_of_mod9 hf hkr hdom)
    subst heq
    exact ⟨⟨i + 1, InFloor.step hi ⟨hs.2.1, hs.2.2.2⟩⟩, primMap_minWeight_le hf hk1 hkr hdom⟩
  exact Nat.le_trans hinj_sum (weightedCount_ge_disjoint_sum items hdisj_items hdom_items N)

/-! ### 6. Geometric Grid `grid j = ⌊64 * (17/16)^(2j)⌋` & Pure-`Nat` Telescoping Sum -/

/-- Exact integer geometric grid on `r = 17/16` (so `grid j ≈ 64 * (17/16)^(2j)`). -/
def grid (j : Nat) : Nat := (X0 * 17 ^ (2 * j)) / 16 ^ (2 * j)

theorem grid_ge_X0 (j : Nat) : X0 ≤ grid j := by
  unfold grid
  have hpow : 16 ^ (2 * j) ≤ 17 ^ (2 * j) := Nat.pow_le_pow_left (by decide : 16 ≤ 17) _
  have hmul : X0 * 16 ^ (2 * j) ≤ X0 * 17 ^ (2 * j) := Nat.mul_le_mul_left X0 hpow
  have hpos : 0 < 16 ^ (2 * j) := Nat.pow_pos (by decide : 0 < 16)
  exact (Nat.le_div_iff_mul_le hpos).mpr hmul

theorem grid_succ_gt (j : Nat) : grid j + 1 ≤ grid (j + 1) := by
  unfold grid
  have hpos2 : 0 < 16 ^ (2 * (j + 1)) := Nat.pow_pos (by decide : 0 < 16)
  have h16 : 16 ^ (2 * (j + 1)) = 256 * 16 ^ (2 * j) := by
    have : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h17 : 17 ^ (2 * (j + 1)) = 289 * 17 ^ (2 * j) := by
    have : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have hdiv : (X0 * 17 ^ (2 * j)) / 16 ^ (2 * j) * 16 ^ (2 * j) ≤ X0 * 17 ^ (2 * j) :=
    Nat.div_mul_le_self _ _
  have hpow : 16 ^ (2 * j) ≤ 17 ^ (2 * j) := Nat.pow_le_pow_left (by decide : 16 ≤ 17) _
  have htarget : ((X0 * 17 ^ (2 * j)) / 16 ^ (2 * j) + 1) * 16 ^ (2 * (j + 1)) ≤
      X0 * 17 ^ (2 * (j + 1)) := by
    rw [h16, h17, Nat.add_mul, Nat.one_mul]
    have hmul256 : (X0 * 17 ^ (2 * j)) / 16 ^ (2 * j) * (256 * 16 ^ (2 * j)) =
        256 * ((X0 * 17 ^ (2 * j)) / 16 ^ (2 * j) * 16 ^ (2 * j)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ 256, Nat.mul_assoc]
    rw [hmul256]
    have h256_le : 256 * ((X0 * 17 ^ (2 * j)) / 16 ^ (2 * j) * 16 ^ (2 * j)) ≤
        256 * (X0 * 17 ^ (2 * j)) := Nat.mul_le_mul_left 256 hdiv
    have hdiff : 256 * 16 ^ (2 * j) ≤ 33 * (X0 * 17 ^ (2 * j)) := by
      calc 256 * 16 ^ (2 * j)
          ≤ (33 * X0) * 16 ^ (2 * j) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (33 * X0) * 17 ^ (2 * j) := Nat.mul_le_mul_left _ hpow
        _ = 33 * (X0 * 17 ^ (2 * j)) := Nat.mul_assoc _ _ _
    have hsum : 256 * (X0 * 17 ^ (2 * j)) + 33 * (X0 * 17 ^ (2 * j)) =
        X0 * (289 * 17 ^ (2 * j)) := by
      have : X0 * (289 * 17 ^ (2 * j)) = 289 * (X0 * 17 ^ (2 * j)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm X0 289, Nat.mul_assoc]
      omega
    omega
  exact (Nat.le_div_iff_mul_le hpos2).mpr htarget

theorem grid_mono {a b : Nat} (h : a ≤ b) : grid a ≤ grid b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
    exact Nat.le_refl _
  | succ b ih =>
    cases Nat.lt_or_ge a (b + 1) with
    | inl hlt => exact Nat.le_trans (ih (by omega)) (Nat.le_trans (Nat.le_succ _) (grid_succ_gt b))
    | inr hge =>
      have ha : a = b + 1 := by omega
      rw [ha]
      exact Nat.le_refl _

theorem grid_step_bound {f : PrimMap} (hf : f ∈ primMaps) {j : Nat} (hj : D ≤ j) :
    2 ^ f.a * grid (j - f.lag) + f.h ≤ 3 ^ f.m * grid j := by
  have hval := List.all_eq_true.mp primMaps_all_valid f hf
  unfold primMapValidB at hval
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨_, ⟨_, hlagD⟩⟩, hexp⟩, hx0⟩
  have hlag_le : f.lag ≤ j := Nat.le_trans hlagD hj
  let u := j - f.lag
  have hpos_j : 0 < 16 ^ (2 * j) := Nat.pow_pos (by decide : 0 < 16)
  have h_u : grid u * 16 ^ (2 * u) ≤ X0 * 17 ^ (2 * u) := Nat.div_mul_le_self _ _
  have h_j : X0 * 17 ^ (2 * j) ≤ grid j * 16 ^ (2 * j) + 16 ^ (2 * j) := by
    have := Nat.div_add_mod (X0 * 17 ^ (2 * j)) (16 ^ (2 * j))
    have hlt := Nat.mod_lt (X0 * 17 ^ (2 * j)) hpos_j
    rw [Nat.mul_comm] at this
    unfold grid
    omega
  have h16j : 16 ^ (2 * j) = 16 ^ (2 * u) * 16 ^ (2 * f.lag) := by
    have : 2 * j = 2 * u + 2 * f.lag := by omega
    rw [this, Nat.pow_add]
  have h17j : 17 ^ (2 * j) = 17 ^ (2 * u) * 17 ^ (2 * f.lag) := by
    have : 2 * j = 2 * u + 2 * f.lag := by omega
    rw [this, Nat.pow_add]
  have hpow_u : 16 ^ (2 * u) ≤ 17 ^ (2 * u) := Nat.pow_le_pow_left (by decide : 16 ≤ 17) _
  have h1 : (f.h + 3 ^ f.m) * 16 ^ (2 * j) ≤
      X0 * 17 ^ (2 * u) * (3 ^ f.m * 17 ^ (2 * f.lag) - 2 ^ f.a * 16 ^ (2 * f.lag)) := by
    have ha : (f.h + 3 ^ f.m) * 16 ^ (2 * j) =
        16 ^ (2 * u) * ((f.h + 3 ^ f.m) * 16 ^ (2 * f.lag)) := by
      rw [h16j, ← Nat.mul_assoc, Nat.mul_comm (f.h + 3 ^ f.m) (16 ^ (2 * u)), Nat.mul_assoc]
    rw [ha]
    have hb := Nat.mul_le_mul_left (16 ^ (2 * u)) hx0
    have hc : 16 ^ (2 * u) * (X0 * (3 ^ f.m * 17 ^ (2 * f.lag) - 2 ^ f.a * 16 ^ (2 * f.lag))) ≤
        17 ^ (2 * u) * (X0 * (3 ^ f.m * 17 ^ (2 * f.lag) - 2 ^ f.a * 16 ^ (2 * f.lag))) :=
      Nat.mul_le_mul_right _ hpow_u
    have hd : 17 ^ (2 * u) * (X0 * (3 ^ f.m * 17 ^ (2 * f.lag) - 2 ^ f.a * 16 ^ (2 * f.lag))) =
        X0 * 17 ^ (2 * u) * (3 ^ f.m * 17 ^ (2 * f.lag) - 2 ^ f.a * 16 ^ (2 * f.lag)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (17 ^ (2 * u)) X0]
    exact Nat.le_trans hb (hd ▸ hc)
  have h2 : (2 ^ f.a * grid u + f.h) * 16 ^ (2 * j) + 3 ^ f.m * 16 ^ (2 * j) ≤
      3 ^ f.m * (X0 * 17 ^ (2 * j)) := by
    have hgu : 2 ^ f.a * grid u * 16 ^ (2 * j) ≤ X0 * 17 ^ (2 * u) * (2 ^ f.a * 16 ^ (2 * f.lag)) := by
      have hre1 : 2 ^ f.a * grid u * 16 ^ (2 * j) =
          (grid u * 16 ^ (2 * u)) * (2 ^ f.a * 16 ^ (2 * f.lag)) := by
        rw [h16j, Nat.mul_comm (2 ^ f.a) (grid u), Nat.mul_assoc, Nat.mul_assoc,
            Nat.mul_comm (2 ^ f.a) (16 ^ (2 * u) * 16 ^ (2 * f.lag)),
            Nat.mul_assoc, Nat.mul_comm (16 ^ (2 * f.lag)) (2 ^ f.a)]
      rw [hre1]
      exact Nat.mul_le_mul_right _ h_u
    have hcombine :
        X0 * 17 ^ (2 * u) * (2 ^ f.a * 16 ^ (2 * f.lag)) +
        X0 * 17 ^ (2 * u) * (3 ^ f.m * 17 ^ (2 * f.lag) - 2 ^ f.a * 16 ^ (2 * f.lag)) =
        3 ^ f.m * (X0 * 17 ^ (2 * j)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hexp), h17j]
      calc X0 * 17 ^ (2 * u) * (3 ^ f.m * 17 ^ (2 * f.lag))
          = (X0 * 17 ^ (2 * u)) * 3 ^ f.m * 17 ^ (2 * f.lag) := (Nat.mul_assoc _ _ _).symm
        _ = 3 ^ f.m * (X0 * 17 ^ (2 * u)) * 17 ^ (2 * f.lag) := by
              rw [Nat.mul_comm (X0 * 17 ^ (2 * u)) (3 ^ f.m)]
        _ = 3 ^ f.m * (X0 * (17 ^ (2 * u) * 17 ^ (2 * f.lag))) := by
              rw [Nat.mul_assoc, Nat.mul_assoc]
    have hdist : (2 ^ f.a * grid u + f.h) * 16 ^ (2 * j) + 3 ^ f.m * 16 ^ (2 * j) =
        2 ^ f.a * grid u * 16 ^ (2 * j) + (f.h + 3 ^ f.m) * 16 ^ (2 * j) := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    rw [hdist]
    omega
  have h3 : 3 ^ f.m * (X0 * 17 ^ (2 * j)) ≤
      3 ^ f.m * grid j * 16 ^ (2 * j) + 3 ^ f.m * 16 ^ (2 * j) := by
    have hmul3 := Nat.mul_le_mul_left (3 ^ f.m) h_j
    rw [Nat.mul_add] at hmul3
    have hassoc : 3 ^ f.m * (grid j * 16 ^ (2 * j)) = 3 ^ f.m * grid j * 16 ^ (2 * j) :=
      (Nat.mul_assoc _ _ _).symm
    exact hassoc ▸ hmul3
  have h4 : (2 ^ f.a * grid u + f.h) * 16 ^ (2 * j) ≤ (3 ^ f.m * grid j) * 16 ^ (2 * j) := by omega
  exact Nat.le_of_mul_le_mul_right h4 hpos_j

/-- Sum of `F a + F (a + 1) + ... + F (a + len - 1)`. -/
def sumRange (F : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumRange F a len + F (a + len)

theorem sumRange_add_left (F : Nat → Nat) (a len : Nat) :
    F a + sumRange F (a + 1) len = sumRange F a (len + 1) := by
  induction len with
  | zero => simp [sumRange]
  | succ len ih =>
    rw [sumRange, sumRange, ← Nat.add_assoc, ih, sumRange]
    have h : a + 1 + len = a + (len + 1) := by omega
    rw [h]

/-- Pure-`Nat` telescoping shift identity (zero subtraction!). -/
theorem sumRange_shift (F : Nat → Nat) {a d : Nat} (hd : d ≤ a) (len : Nat) :
    sumRange (fun j => F (j - d)) a len + sumRange F (a + len - d) d =
      sumRange F a len + sumRange F (a - d) d := by
  induction len with
  | zero => simp [sumRange]
  | succ len ih =>
    rw [sumRange]
    have h1 : F (a + len - d) + sumRange F (a + (len + 1) - d) d =
        sumRange F (a + len - d) d + F (a + len) := by
      have hidx : a + (len + 1) - d = (a + len - d) + 1 := by omega
      rw [hidx, sumRange_add_left, sumRange]
      have hend : a + len - d + d = a + len := by omega
      rw [hend]
    rw [Nat.add_assoc, h1, ← Nat.add_assoc, ih, sumRange]
    omega

theorem sumRange_mul_left (c : Nat) (F : Nat → Nat) (a len : Nat) :
    c * sumRange F a len = sumRange (fun j => c * F j) a len := by
  induction len with
  | zero => simp [sumRange]
  | succ len ih => rw [sumRange, sumRange, Nat.mul_add, ih]

theorem sumRange_le_of_pointwise {F G : Nat → Nat} {a len : Nat}
    (h : ∀ j, a ≤ j → j < a + len → F j ≤ G j) :
    sumRange F a len ≤ sumRange G a len := by
  induction len with
  | zero => exact Nat.le_refl 0
  | succ len ih =>
    rw [sumRange, sumRange]
    have h1 := ih (fun j hj1 hj2 => h j hj1 (by omega))
    have h2 := h (a + len) (by omega) (by omega)
    omega

theorem sumRange_list_sum (L : List α) (F : α → Nat → Nat) (a len : Nat) :
    sumRange (fun j => (L.map fun x => F x j).sum) a len =
      (L.map fun x => sumRange (F x) a len).sum := by
  induction len with
  | zero =>
    rw [sumRange]
    induction L with
    | nil => rfl
    | cons x tl ih =>
      rw [List.map_cons, List.sum_cons, sumRange, Nat.zero_add]
      exact ih
  | succ len ih =>
    rw [sumRange, ih]
    clear ih
    induction L with
    | nil => rfl
    | cons x tl ih =>
      rw [List.map_cons, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons, List.sum_cons, sumRange, ← ih]
      omega

theorem sumRange_ge_elem (F : Nat → Nat) {a len k : Nat} (hk1 : a ≤ k) (hk2 : k < a + len) :
    F k ≤ sumRange F a len := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [sumRange]
    cases Nat.lt_or_ge k (a + len) with
    | inl hlt => exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)
    | inr hge =>
      have heq : k = a + len := by omega
      rw [heq]
      exact Nat.le_add_left _ _

theorem sumRange_le_const (F : Nat → Nat) {a len B : Nat}
    (hB : ∀ j, a ≤ j → j < a + len → F j ≤ B) :
    sumRange F a len ≤ len * B := by
  induction len with
  | zero => simp [sumRange]
  | succ len ih =>
    rw [sumRange, Nat.succ_mul]
    have h1 := ih (fun j hj1 hj2 => hB j hj1 (by omega))
    have h2 := hB (a + len) (by omega) (by omega)
    omega

private theorem list_sum_flatMap (L : List α) (g : α → List β) (f : β → Nat) :
    ((L.flatMap g).map f).sum = (L.map fun x => ((g x).map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons x tl ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem list_le_sum_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => cases h
  | cons x tl ih =>
    rw [List.sum_cons]
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)

/-! ### 7. Proof of Theorem 41 (`power_law_density_half`) -/

/-- Scaling factor `16^j * 17^(J - j)` for `j ≤ J`. -/
def scale (J j : Nat) : Nat := 16 ^ j * 17 ^ (J - j)

theorem scale_lag_eq {J j d : Nat} (hd : d ≤ D) (hdj : d ≤ j) (hjJ : j ≤ J) :
    17 ^ D * scale J j = (16 ^ d * 17 ^ (D - d)) * scale J (j - d) := by
  unfold scale
  have h16 : 16 ^ j = 16 ^ d * 16 ^ (j - d) := by
    have h1 := Nat.pow_add 16 d (j - d)
    have h2 : d + (j - d) = j := by omega
    rwa [h2] at h1
  have h17 : 17 ^ D * 17 ^ (J - j) = 17 ^ (D - d) * 17 ^ (J - (j - d)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have : D + (J - j) = (D - d) + (J - (j - d)) := by omega
    rw [this]
  calc 17 ^ D * (16 ^ j * 17 ^ (J - j))
      = 16 ^ j * (17 ^ D * 17 ^ (J - j)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (17 ^ D) (16 ^ j), Nat.mul_assoc]
    _ = (16 ^ d * 16 ^ (j - d)) * (17 ^ (D - d) * 17 ^ (J - (j - d))) := by
          rw [h16, h17]
    _ = (16 ^ d * 17 ^ (D - d)) * (16 ^ (j - d) * 17 ^ (J - (j - d))) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (16 ^ (j - d)),
              Nat.mul_comm (16 ^ (j - d)) (17 ^ (D - d)),
              Nat.mul_assoc (17 ^ (D - d)), ← Nat.mul_assoc]

theorem scale_upper_tail {J j : Nat} (hj1 : J - D ≤ j) (hj2 : j ≤ J) :
    16 ^ D * scale J j ≤ 17 ^ D * 16 ^ J := by
  unfold scale
  have h16 : 16 ^ D * 16 ^ j = 16 ^ J * 16 ^ (D - (J - j)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have : D + j = J + (D - (J - j)) := by omega
    rw [this]
  have hle : 16 ^ (D - (J - j)) ≤ 17 ^ (D - (J - j)) :=
    Nat.pow_le_pow_left (by decide : 16 ≤ 17) _
  calc 16 ^ D * (16 ^ j * 17 ^ (J - j))
      = (16 ^ D * 16 ^ j) * 17 ^ (J - j) := (Nat.mul_assoc _ _ _).symm
    _ = 16 ^ J * (16 ^ (D - (J - j)) * 17 ^ (J - j)) := by rw [h16, Nat.mul_assoc]
    _ ≤ 16 ^ J * (17 ^ (D - (J - j)) * 17 ^ (J - j)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
    _ = 17 ^ D * 16 ^ J := by
          rw [← Nat.pow_add]
          have : D - (J - j) + (J - j) = D := by omega
          rw [this, Nat.mul_comm]

/-- Scaled residue count `g(J, r, j) = resCount r (grid j) * scale J j`. -/
noncomputable def gCount (J r j : Nat) : Nat := resCount r (grid j) * scale J j

/-- Explicit constant `K_LHS` bounding the telescoping upper boundary sum. -/
def K_LHS : Nat :=
  5 * (activePairs.map fun p => minWeight p.2 p.1 * (16 ^ p.2.lag * 17 ^ (D - p.2.lag)) * p.2.lag).sum * 17 ^ D

/-- Core geometric-grid lower bound: for all `J ≥ D`,
    `17^(J - D + 1) ≤ K_LHS * reachableCount (grid J) * 16^J`. -/
theorem grid_power_law_bound {J : Nat} (hJD : D ≤ J) :
    17 ^ (J - D + 1) ≤ K_LHS * reachableCount (grid J) * 16 ^ J := by
  let len := J - D + 1
  have hDlen : D + len = J + 1 := by omega
  let coeff (p : Nat × PrimMap) : Nat := minWeight p.2 p.1 * (16 ^ p.2.lag * 17 ^ (D - p.2.lag))
  -- Step 1: Pointwise scaled inequality for every `j ∈ [D, J]`.
  have hpoint : ∀ j, D ≤ j → j < D + len →
      (activePairs.map fun p => coeff p * gCount J p.1 (j - p.2.lag)).sum ≤
      17 ^ D * ((List.range 9).map fun r => wtMod3 r * gCount J r j).sum := by
    intro j hjD hjlen
    have hjJ : j ≤ J := by omega
    have hstep := weighted_disjoint_step (grid j) (fun f => grid (j - f.lag))
      (fun f hf => grid_step_bound hf hjD)
    have hmul := Nat.mul_le_mul_left (17 ^ D * scale J j) hstep
    have hrhs : 17 ^ D * scale J j * WCount (grid j) =
        17 ^ D * ((List.range 9).map fun r => wtMod3 r * gCount J r j).sum := by
      unfold WCount gCount
      rw [Nat.mul_assoc]
      congr 1
      have hdist : ∀ (L : List Nat),
          scale J j * (L.map fun r => wtMod3 r * resCount r (grid j)).sum =
          (L.map fun r => wtMod3 r * (resCount r (grid j) * scale J j)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons r tl ih =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
          congr 1
          rw [Nat.mul_comm (scale J j), Nat.mul_assoc]
      exact hdist (List.range 9)
    have hlhs : 17 ^ D * scale J j *
        (activePairs.map fun p => minWeight p.2 p.1 * resCount p.1 (grid (j - p.2.lag))).sum =
        (activePairs.map fun p => coeff p * gCount J p.1 (j - p.2.lag)).sum := by
      have hgen : ∀ (L : List (Nat × PrimMap)),
          (∀ p ∈ L, p.2.lag ≤ D) →
          17 ^ D * scale J j *
            (L.map fun p => minWeight p.2 p.1 * resCount p.1 (grid (j - p.2.lag))).sum =
          (L.map fun p => coeff p * gCount J p.1 (j - p.2.lag)).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          congr 1
          have hlagD : p.2.lag ≤ D := hL p (List.mem_cons_self ..)
          have hsc := scale_lag_eq hlagD (Nat.le_trans hlagD hjD) hjJ
          dsimp only [coeff, gCount]
          let w := minWeight p.2 p.1
          let c := 16 ^ p.2.lag * 17 ^ (D - p.2.lag)
          let rc := resCount p.1 (grid (j - p.2.lag))
          let sc := scale J (j - p.2.lag)
          calc 17 ^ D * scale J j * (w * rc)
              = w * (17 ^ D * scale J j) * rc := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (17 ^ D * scale J j) w]
            _ = w * (c * sc) * rc := by rw [hsc]
            _ = w * c * (rc * sc) := by
                  rw [← Nat.mul_assoc w c sc, Nat.mul_assoc (w * c) sc rc, Nat.mul_comm sc rc]
      exact hgen activePairs fun p hp => by
        have hf := (activePairs_mem.mp hp).2.1
        have hval := List.all_eq_true.mp primMaps_all_valid p.2 hf
        unfold primMapValidB at hval
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
        exact hval.1.1.2.2
    rw [← hlhs, ← hrhs]
    exact hmul
  -- Step 2: Sum over `j ∈ [D, J]` (length `len`).
  have hsum := sumRange_le_of_pointwise hpoint
  rw [sumRange_list_sum, ← sumRange_mul_left, sumRange_list_sum] at hsum
  -- Step 3: Certificate inequality on the interior sums `S_r = sumRange (gCount J r) D len`.
  have hcert_interior :
      17 ^ D * ((List.range 9).map fun r => wtMod3 r * sumRange (gCount J r) D len).sum ≤
      (activePairs.map fun p => coeff p * sumRange (gCount J p.1) D len).sum := by
    have hgroup :
        (activePairs.map fun p => coeff p * sumRange (gCount J p.1) D len).sum =
        ((List.range 9).map fun r =>
          (primMaps.map fun f =>
            if r % (3 ^ f.m) == f.domR then
              minWeight f r * (16 ^ f.lag * 17 ^ (D - f.lag))
            else 0).sum * sumRange (gCount J r) D len).sum := by
      unfold activePairs
      rw [list_sum_flatMap]
      congr 1
      apply List.map_congr_left
      intro r _
      have hfilt : ∀ (L : List PrimMap),
          (((L.filter fun f => r % 3 ^ f.m == f.domR).map fun f => (r, f)).map
            fun p => coeff p * sumRange (gCount J p.1) D len).sum =
          (L.map fun f =>
            if r % 3 ^ f.m == f.domR then
              minWeight f r * (16 ^ f.lag * 17 ^ (D - f.lag))
            else 0).sum * sumRange (gCount J r) D len := by
        intro L
        induction L with
        | nil => simp
        | cons f tl ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          cases hb : (r % 3 ^ f.m == f.domR)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ih
          · simp only [↓reduceIte, List.map_cons, List.sum_cons, Nat.add_mul]
            rw [ih]
      exact hfilt primMaps
    rw [hgroup]
    have hdist_lhs :
        17 ^ D * ((List.range 9).map fun r => wtMod3 r * sumRange (gCount J r) D len).sum =
        ((List.range 9).map fun r => (wtMod3 r * 17 ^ D) * sumRange (gCount J r) D len).sum := by
      have hgen : ∀ (L : List Nat),
          17 ^ D * (L.map fun r => wtMod3 r * sumRange (gCount J r) D len).sum =
          (L.map fun r => (wtMod3 r * 17 ^ D) * sumRange (gCount J r) D len).sum := by
        intro L
        induction L with
        | nil => simp
        | cons r tl ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add, ih]
          exact congrArg (· + _) (by rw [← Nat.mul_assoc, Nat.mul_comm (17 ^ D) (wtMod3 r)])
      exact hgen (List.range 9)
    rw [hdist_lhs]
    have hrow : ∀ (L : List Nat), (∀ r ∈ L, r ∈ List.range 9) →
        (L.map fun r => (wtMod3 r * 17 ^ D) * sumRange (gCount J r) D len).sum ≤
        (L.map fun r =>
          (primMaps.map fun f =>
            if r % (3 ^ f.m) == f.domR then
              minWeight f r * (16 ^ f.lag * 17 ^ (D - f.lag))
            else 0).sum * sumRange (gCount J r) D len).sum := by
      intro L hL
      induction L with
      | nil => exact Nat.le_refl 0
      | cons r tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        have hr_cert := kl_cert_le (hL r (List.mem_cons_self ..))
        have h1 := Nat.mul_le_mul_right (sumRange (gCount J r) D len) hr_cert
        have h2 := ih (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr'))
        exact Nat.add_le_add h1 h2
    exact hrow (List.range 9) (fun _ hr => hr)
  -- Step 4: Combine `hsum` and `hcert_interior`, pull out constants, apply `sumRange_shift`!
  have hcomb :
      (activePairs.map fun p => coeff p * sumRange (fun j => gCount J p.1 (j - p.2.lag)) D len).sum ≤
      (activePairs.map fun p => coeff p * sumRange (gCount J p.1) D len).sum := by
    have hpull1 :
        (activePairs.map fun p => sumRange (fun j => coeff p * gCount J p.1 (j - p.2.lag)) D len).sum =
        (activePairs.map fun p => coeff p * sumRange (fun j => gCount J p.1 (j - p.2.lag)) D len).sum :=
      congrArg List.sum (List.map_congr_left fun p _ => (sumRange_mul_left _ _ D len).symm)
    have hpull2 :
        ((List.range 9).map fun r => sumRange (fun j => wtMod3 r * gCount J r j) D len).sum =
        ((List.range 9).map fun r => wtMod3 r * sumRange (gCount J r) D len).sum :=
      congrArg List.sum (List.map_congr_left fun r _ => (sumRange_mul_left _ _ D len).symm)
    rw [hpull1, hpull2] at hsum
    exact Nat.le_trans hsum hcert_interior
  have hshift_eq :
      (activePairs.map fun p => coeff p * sumRange (fun j => gCount J p.1 (j - p.2.lag)) D len).sum +
      (activePairs.map fun p => coeff p * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag).sum =
      (activePairs.map fun p => coeff p * sumRange (gCount J p.1) D len).sum +
      (activePairs.map fun p => coeff p * sumRange (gCount J p.1) (D - p.2.lag) p.2.lag).sum := by
    have hgen : ∀ (L : List (Nat × PrimMap)),
        (∀ p ∈ L, p.2.lag ≤ D) →
        (L.map fun p => coeff p * sumRange (fun j => gCount J p.1 (j - p.2.lag)) D len).sum +
        (L.map fun p => coeff p * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag).sum =
        (L.map fun p => coeff p * sumRange (gCount J p.1) D len).sum +
        (L.map fun p => coeff p * sumRange (gCount J p.1) (D - p.2.lag) p.2.lag).sum := by
      intro L hL
      induction L with
      | nil => rfl
      | cons p tl ih =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons]
        have h1 := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        have hsh := sumRange_shift (gCount J p.1) (hL p (List.mem_cons_self ..)) len
        have hmul := congrArg (coeff p * ·) hsh
        rw [Nat.mul_add, Nat.mul_add] at hmul
        omega
    exact hgen activePairs fun p hp => by
      have hf := (activePairs_mem.mp hp).2.1
      have hval := List.all_eq_true.mp primMaps_all_valid p.2 hf
      unfold primMapValidB at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      exact hval.1.1.2.2
  have hboundary :
      (activePairs.map fun p => coeff p * sumRange (gCount J p.1) (D - p.2.lag) p.2.lag).sum ≤
      (activePairs.map fun p => coeff p * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag).sum := by
    omega
  -- Step 5: Lower bound the LHS boundary using the single witness `(r = 2, L1_j4)` at `j = D - 1`!
  have hlower : 17 ^ (J - D + 1) ≤
      (activePairs.map fun p => coeff p * sumRange (gCount J p.1) (D - p.2.lag) p.2.lag).sum := by
    let f2 : PrimMap := ⟨1, 4, 0, 6, 10, 2, 26⟩
    have hf2_mem : (2, f2) ∈ activePairs := by decide
    have hterm_le :
        coeff (2, f2) * sumRange (gCount J 2) (D - f2.lag) f2.lag ≤
        (activePairs.map fun p => coeff p * sumRange (gCount J p.1) (D - p.2.lag) p.2.lag).sum :=
      list_le_sum_of_mem (List.mem_map_of_mem hf2_mem)
    have hge_Dm1 : gCount J 2 (D - 1) ≤ sumRange (gCount J 2) (D - f2.lag) f2.lag :=
      sumRange_ge_elem (gCount J 2) (by decide) (by decide)
    have hres2 : 1 ≤ resCount 2 (grid (D - 1)) := by
      unfold resCount
      apply countUpTo_pos_of_witness (k := 2) (by omega)
      · exact Nat.le_trans (by decide : 2 ≤ X0) (grid_ge_X0 (D - 1))
      · exact ⟨reachesZero_two, rfl⟩
    have hsc_Dm1 : 17 ^ (J - D + 1) ≤ scale J (D - 1) := by
      unfold scale
      have hD1 : 1 ≤ D := by decide
      have hexp : J - (D - 1) = J - D + 1 := by omega
      rw [hexp]
      have hpos : 1 ≤ 16 ^ (D - 1) := Nat.pow_pos (by decide : 0 < 16)
      calc 17 ^ (J - D + 1) = 1 * 17 ^ (J - D + 1) := (Nat.one_mul _).symm
        _ ≤ 16 ^ (D - 1) * 17 ^ (J - D + 1) := Nat.mul_le_mul_right _ hpos
    have hg_ge : 17 ^ (J - D + 1) ≤ gCount J 2 (D - 1) := by
      unfold gCount
      calc 17 ^ (J - D + 1) = 1 * 17 ^ (J - D + 1) := (Nat.one_mul _).symm
        _ ≤ resCount 2 (grid (D - 1)) * scale J (D - 1) := Nat.mul_le_mul hres2 hsc_Dm1
    have hcoeff_pos : 1 ≤ coeff (2, f2) := by decide
    have h1 : 17 ^ (J - D + 1) ≤ coeff (2, f2) * sumRange (gCount J 2) (D - f2.lag) f2.lag := by
      calc 17 ^ (J - D + 1) = 1 * 17 ^ (J - D + 1) := (Nat.one_mul _).symm
        _ ≤ coeff (2, f2) * sumRange (gCount J 2) (D - f2.lag) f2.lag :=
            Nat.mul_le_mul hcoeff_pos (Nat.le_trans hg_ge hge_Dm1)
    exact Nat.le_trans h1 hterm_le
  -- Step 6: Upper bound the RHS boundary multiplied by `16^D`.
  have htight :
      16 ^ D * (activePairs.map fun p => coeff p * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag).sum ≤
      K_LHS * reachableCount (grid J) * 16 ^ J := by
    have hgen : ∀ (L : List (Nat × PrimMap)),
        (∀ p ∈ L, p ∈ activePairs) →
        16 ^ D * (L.map fun p => coeff p * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag).sum ≤
        (L.map fun p => coeff p * p.2.lag).sum * (5 * reachableCount (grid J) * (17 ^ D * 16 ^ J)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons p tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
        have htl := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        rcases activePairs_mem.mp (hL p (List.mem_cons_self ..)) with ⟨hr, hf, _⟩
        have hval := List.all_eq_true.mp primMaps_all_valid p.2 hf
        unfold primMapValidB at hval
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
        have hlagD : p.2.lag ≤ D := hval.1.1.2.2
        have hsum_le : 16 ^ D * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag ≤
            p.2.lag * (5 * reachableCount (grid J) * (17 ^ D * 16 ^ J)) := by
          rw [sumRange_mul_left]
          apply sumRange_le_const
          intro j hj1 hj2
          unfold gCount
          have hjJ : j ≤ J := by omega
          have hj_lo : J - D ≤ j := by omega
          have hres_le : resCount p.1 (grid j) ≤ 5 * reachableCount (grid J) := by
            have h1 := countUpTo_mono (fun k => ReachesZero k ∧ k % 9 = p.1) (grid_mono hjJ)
            have h2 := resCount_le_WCount hr (grid J)
            have h3 := WCount_le_five_mul (grid J)
            exact Nat.le_trans h1 (Nat.le_trans h2 h3)
          have hsc_le := scale_upper_tail hj_lo hjJ
          calc 16 ^ D * (resCount p.1 (grid j) * scale J j)
              = resCount p.1 (grid j) * (16 ^ D * scale J j) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (16 ^ D), Nat.mul_assoc]
            _ ≤ (5 * reachableCount (grid J)) * (17 ^ D * 16 ^ J) :=
                  Nat.mul_le_mul hres_le hsc_le
        have hhead : 16 ^ D * (coeff p * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag) ≤
            coeff p * p.2.lag * (5 * reachableCount (grid J) * (17 ^ D * 16 ^ J)) := by
          calc 16 ^ D * (coeff p * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag)
              = coeff p * (16 ^ D * sumRange (gCount J p.1) (D + len - p.2.lag) p.2.lag) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (16 ^ D), Nat.mul_assoc]
            _ ≤ coeff p * (p.2.lag * (5 * reachableCount (grid J) * (17 ^ D * 16 ^ J))) :=
                  Nat.mul_le_mul_left _ hsum_le
            _ = coeff p * p.2.lag * (5 * reachableCount (grid J) * (17 ^ D * 16 ^ J)) :=
                  (Nat.mul_assoc _ _ _).symm
        exact Nat.add_le_add hhead htl
    have hfinal := hgen activePairs (fun _ hp => hp)
    have hre :
        (activePairs.map fun p => coeff p * p.2.lag).sum * (5 * reachableCount (grid J) * (17 ^ D * 16 ^ J)) =
        K_LHS * reachableCount (grid J) * 16 ^ J := by
      unfold K_LHS
      dsimp only [coeff]
      let S := (activePairs.map fun p => minWeight p.2 p.1 * (16 ^ p.2.lag * 17 ^ (D - p.2.lag)) * p.2.lag).sum
      let R := reachableCount (grid J)
      calc S * (5 * R * (17 ^ D * 16 ^ J))
          = (S * 5) * (R * (17 ^ D * 16 ^ J)) := by
              rw [Nat.mul_assoc 5 R, ← Nat.mul_assoc S 5]
        _ = (5 * S) * ((17 ^ D * R) * 16 ^ J) := by
              rw [Nat.mul_comm S 5, ← Nat.mul_assoc R (17 ^ D), Nat.mul_comm R (17 ^ D)]
        _ = (5 * S * 17 ^ D) * R * 16 ^ J := by
              rw [← Nat.mul_assoc (5 * S), ← Nat.mul_assoc (5 * S)]
    rw [hre] at hfinal
    exact hfinal
  have h16D_ge1 : 1 ≤ 16 ^ D := Nat.pow_pos (by decide : 0 < 16)
  have h1 : 17 ^ (J - D + 1) ≤ 16 ^ D * 17 ^ (J - D + 1) :=
    Nat.le_mul_of_pos_left _ h16D_ge1
  have h2 := Nat.mul_le_mul_left (16 ^ D) (Nat.le_trans hlower hboundary)
  exact Nat.le_trans h1 (Nat.le_trans h2 htight)

/-- **Theorem 41 (Unconditional Power-Law Lower Bound in `k`-CC)**:
    There exist explicit constants `C > 0` and `N0` such that for every `N ≥ N0`,
    `C * (reachableCount N)^2 ≥ N` (i.e. `|{k ≤ N : k ∈ ⋃ Aᵢ}| = Ω(√N)`). -/
theorem power_law_density_half :
    ∃ C N0 : Nat, C > 0 ∧ ∀ N ≥ N0, C * (reachableCount N) ^ 2 ≥ N := by
  let A := K_LHS * 17 ^ (D - 1)
  refine ⟨289 * A ^ 2, grid D, ?_, ?_⟩
  · have hK : 0 < K_LHS := by decide
    have h17 : 0 < 17 ^ (D - 1) := Nat.pow_pos (by decide : 0 < 17)
    have hA : 0 < A := Nat.mul_pos hK h17
    have hA2 : 0 < A ^ 2 := Nat.pow_pos hA
    exact Nat.mul_pos (by decide : 0 < 289) hA2
  · intro N hN
    have hexists_J : ∃ J ≥ D, grid J ≤ N ∧ N < grid (J + 1) := by
      have hge_lin : ∀ k, grid D + k ≤ grid (D + k) := by
        intro k
        induction k with
        | zero => exact Nat.le_refl _
        | succ k ih =>
          have hstep := grid_succ_gt (D + k)
          have heq : D + (k + 1) = (D + k) + 1 := by omega
          rw [heq]; omega
      have hfind : ∀ m, grid D ≤ N → N < grid (D + m) → ∃ J ≥ D, grid J ≤ N ∧ N < grid (J + 1) := by
        intro m
        induction m with
        | zero =>
          intro h1 h2
          rw [Nat.add_zero] at h2
          omega
        | succ m ih =>
          intro h1 h2
          cases Nat.lt_or_ge N (grid (D + m)) with
          | inl hlt => exact ih h1 hlt
          | inr hge =>
            have heq : D + (m + 1) = (D + m) + 1 := by omega
            rw [heq] at h2
            exact ⟨D + m, by omega, hge, h2⟩
      exact hfind (N + 1) hN (Nat.lt_of_lt_of_le (by omega : N < grid D + (N + 1)) (hge_lin (N + 1)))
    rcases hexists_J with ⟨J, hJD, hgridJ_le, hN_lt⟩
    have hpowJ : 17 ^ J ≤ A * reachableCount (grid J) * 16 ^ J := by
      have hb := grid_power_law_bound hJD
      have hmul := Nat.mul_le_mul_left (17 ^ (D - 1)) hb
      have hD1 : 1 ≤ D := by decide
      have h17eq : 17 ^ (D - 1) * 17 ^ (J - D + 1) = 17 ^ J := by
        rw [← Nat.pow_add]
        have : D - 1 + (J - D + 1) = J := by omega
        rw [this]
      rw [h17eq] at hmul
      have hrhs : 17 ^ (D - 1) * (K_LHS * reachableCount (grid J) * 16 ^ J) =
          A * reachableCount (grid J) * 16 ^ J := by
        dsimp only [A]
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (17 ^ (D - 1)) K_LHS]
      exact hrhs ▸ hmul
    have hrc_mono : reachableCount (grid J) ≤ reachableCount N :=
      countUpTo_mono ReachesZero hgridJ_le
    have hpowJ_N : 17 ^ J ≤ A * reachableCount N * 16 ^ J :=
      Nat.le_trans hpowJ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrc_mono))
    have hsq : 17 ^ (2 * J) ≤ A ^ 2 * (reachableCount N) ^ 2 * 16 ^ (2 * J) := by
      have hmul := Nat.mul_le_mul hpowJ_N hpowJ_N
      have h2J : J + J = 2 * J := by omega
      have hlhs : 17 ^ J * 17 ^ J = 17 ^ (2 * J) := by rw [← Nat.pow_add, h2J]
      have h16 : 16 ^ J * 16 ^ J = 16 ^ (2 * J) := by rw [← Nat.pow_add, h2J]
      have hA2 : A * A = A ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      have hR2 : reachableCount N * reachableCount N = (reachableCount N) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
      let R := reachableCount N
      let P := 16 ^ J
      have hrhs : (A * R * P) * (A * R * P) = A ^ 2 * R ^ 2 * 16 ^ (2 * J) := by
        have hstep1 : (A * R * P) * (A * R * P) = ((A * A) * (R * R)) * (P * P) := by
          calc (A * R * P) * (A * R * P)
              = (A * R) * (P * (A * R)) * P := by rw [← Nat.mul_assoc, Nat.mul_assoc (A * R)]
            _ = (A * R) * ((A * R) * P) * P := by rw [Nat.mul_comm P (A * R)]
            _ = ((A * R) * (A * R)) * (P * P) := by rw [← Nat.mul_assoc (A * R), Nat.mul_assoc]
            _ = ((A * A) * (R * R)) * (P * P) := by
                  congr 1
                  calc (A * R) * (A * R)
                      = A * (R * A) * R := by rw [← Nat.mul_assoc, Nat.mul_assoc A]
                    _ = A * (A * R) * R := by rw [Nat.mul_comm R A]
                    _ = (A * A) * (R * R) := by rw [← Nat.mul_assoc A, Nat.mul_assoc]
        rw [hstep1, hA2, hR2, h16]
      rw [hlhs, hrhs] at hmul
      exact hmul
    have hN_le : N * 16 ^ (2 * J) ≤ 289 * 17 ^ (2 * J) := by
      have hle_grid : N ≤ grid (J + 1) := Nat.le_of_lt hN_lt
      unfold grid at hle_grid
      have hmul := Nat.mul_le_mul_right (16 ^ (2 * (J + 1))) hle_grid
      have hdiv := Nat.div_mul_le_self (X0 * 17 ^ (2 * (J + 1))) (16 ^ (2 * (J + 1)))
      have h1 : N * 16 ^ (2 * (J + 1)) ≤ X0 * 17 ^ (2 * (J + 1)) := Nat.le_trans hmul hdiv
      have h16 : 16 ^ (2 * (J + 1)) = 256 * 16 ^ (2 * J) := by
        have : 2 * (J + 1) = 2 * J + 2 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      have h17 : 17 ^ (2 * (J + 1)) = 289 * 17 ^ (2 * J) := by
        have : 2 * (J + 1) = 2 * J + 2 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      rw [h16, h17] at h1
      have hX0 : X0 = 64 := rfl
      rw [hX0] at h1
      have hre1 : N * (256 * 16 ^ (2 * J)) = 64 * (4 * (N * 16 ^ (2 * J))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm N 256, Nat.mul_assoc]
        omega
      rw [hre1] at h1
      omega
    have hfinal : N * 16 ^ (2 * J) ≤ (289 * A ^ 2 * (reachableCount N) ^ 2) * 16 ^ (2 * J) := by
      have h1 := Nat.mul_le_mul_left 289 hsq
      have hre : 289 * (A ^ 2 * (reachableCount N) ^ 2 * 16 ^ (2 * J)) =
          (289 * A ^ 2 * (reachableCount N) ^ 2) * 16 ^ (2 * J) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.le_trans hN_le (hre ▸ h1)
    exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos (by decide : 0 < 16))

end CollatzLean
