import CollatzLean.PrimitiveMaps

/-!
# CollatzLean.NoSelfLoops

Formalization of **Conjectures 8, 15, and 30** — accurately capturing what is
elementarily provable vs. where Baker's theorem / Diophantine approximation enters:

## 1. Conjecture 8 & Conjecture 15 (Primitive Fixed Points & Crossing Analysis)
- **No `L₁ → L₁` positive fixed points (`no_L1_pos_fixed_point`)**:
  For all `k > 0`, `forwardSteps k = 1 → forwardK k ≠ k`.
- **No shrinking primitive fixed points (`no_shrinking_primitive_fixed_point`)**:
  Every shrinking `higherReverseMap n t d` (`2^(n+1+d) * 4^t < 3^n`) satisfies
  `k' < k` for all `k, k' ∈ ℕ` in its graph (so never `k' = k`).
- **Refutation of Conjecture 15 over `ℝ_{>0}` (`conj15_real_counterexample`)**:
  Expanding primitives with `h < 0` DO cross `y = k` in the first quadrant — e.g.
  `L3_r1d_j0 = (32k - 1)/27` crosses at `k₀ = 1/5 > 0`.
- **Diophantine Reduction for Expanding Primitives (`expanding_primitive_diophantine_bound`, `pos_fixed_point_diophantine_bound`)**:
  Because `k ≥ arrivalKRes n` on the integer domain of any `Lₙ`-mediated primitive (`n ≥ 2`),
  an expanding primitive can map downward or fix a positive integer (`k' ≤ k`) ONLY if
  $$0 < 2^{n+1+d} \cdot 4^t - 3^n \le \frac{4 \cdot 4^t - 1}{3 c_n}$$
  (where `c_n = 1` for `n` odd, `3` for `n` even) — an exponentially sharp Diophantine
  approximation to `log₂ 3` (the exact Steiner 1977 / Baker's theorem obstruction).

## 2. Conjecture 30 (`M = 9` Primitive Sealing of the Backward `3`-adic Sieve)
- **Exact upper bound (`shrinking_primitive_in_sieve`)**:
  Every shrinking primitive (`n ≥ 2`) has its integer domain contained in
  `{k | k % 9 = 8 ∨ k % 27 = 2 ∨ k % 27 = 20}` (3-adic Haar measure `5/27`).
- **Exact sealing at `M = 9` (`sieve_covered_by_M9`)**:
  Conversely, every `k` with `k % 9 = 8 ∨ k % 27 = 2 ∨ k % 27 = 20` has a strictly
  smaller preimage `k' < k` with `forwardK k' = k` and `forwardSteps k' ≤ 9`.
  Thus all shrinking primitives for `n ≥ 10` are 100% redundant!
- **Minimal-counterexample corollary (`minimal_unreached_outside_sieve`)**:
  Any minimal `k` outside `⋃ Aᵢ` must avoid `8 (mod 9) ∪ 2 (mod 27) ∪ 20 (mod 27)`.
-/

namespace CollatzLean

/-! ### 1. Conjecture 8 & 15: Elementary Cases, Counterexample, and Diophantine Reduction -/

/-- **Conjecture 8 (`n = 1` case)**:
    No `L₁ → L₁` primitive reverse map has a positive fixed point (`k > 0`). -/
theorem no_L1_pos_fixed_point {k : Nat} (hk : k > 0) (hs : forwardSteps k = 1) :
    forwardK k ≠ k := by
  intro hfix
  rcases (L1_reverse_complete k k).mp ⟨hs, hfix⟩ with ⟨j, hj⟩
  have hpow : 2 ^ (j + 2) ≥ 4 := by
    calc 4 = 2 ^ 2 := by rfl
      _    ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hmul : 2 ^ (j + 2) * k ≥ 4 * k := Nat.mul_le_mul_right k hpow
  omega

/-- Every `higherReverseMap n t d` (`n ≥ 2`, `d ≤ 1`) satisfies the `-1/3` barrier,
    so whenever it is shrinking (`2^(n+1+d) * 4^t < 3^n`), its constant term is negative
    and it strictly decreases every `k ≥ 0` (`k' < k`). -/
theorem shrinking_higher_strictly_decreases {n t d k k' : Nat} (hn : n ≥ 2)
    (hshrink : 2 ^ (n + 1 + d) * 4 ^ t < 3 ^ n)
    (hlin : ((3 ^ n : Nat) : Int) * (k' : Int) =
      ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
      (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int))) :
    k' < k := by
  -- Check `h < 0` directly from `2^(n+1+d) * 4^t < 3^n`:
  -- `4 * (2^(n-1+d) * 4^t) = 2^(n+1+d) * 4^t < 3^n = 9 * 3^(n-2)`,
  -- while `4 * (3^(n-2) * (4^t + 2)) ≥ 12 * 3^(n-2) > 9 * 3^(n-2)`!
  have h2 : 2 ^ (n + 1 + d) = 4 * 2 ^ (n - 1 + d) := by
    have hexp : n + 1 + d = (n - 1 + d) + 2 := by omega
    rw [hexp, Nat.pow_add, Nat.mul_comm]
  have h3 : 3 ^ n = 9 * 3 ^ (n - 2) := by
    calc 3 ^ n = 3 ^ (n - 2 + 2) := by congr 1; omega
      _        = 3 ^ (n - 2) * 9 := Nat.pow_add 3 (n - 2) 2
      _        = 9 * 3 ^ (n - 2) := Nat.mul_comm _ _
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h3pos : 3 ^ (n - 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
  have hconst_lt : 2 ^ (n - 1 + d) * 4 ^ t < 3 ^ (n - 2) * (4 ^ t + 2) := by
    have hmul1 : 4 * (2 ^ (n - 1 + d) * 4 ^ t) = 2 ^ (n + 1 + d) * 4 ^ t := by
      rw [h2, Nat.mul_assoc]
    have hmul2 : 3 ^ (n - 2) * (4 ^ t + 2) ≥ 3 * 3 ^ (n - 2) := by
      calc 3 * 3 ^ (n - 2) = 3 ^ (n - 2) * 3 := Nat.mul_comm _ _
        _                  ≤ 3 ^ (n - 2) * (4 ^ t + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- Now `3^n * k' = g * k + (a - b) < 3^n * k`, so `k' < k`.
  have hgk : ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) ≤ ((3 ^ n : Nat) : Int) * (k : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hlt : ((3 ^ n : Nat) : Int) * (k' : Int) < ((3 ^ n : Nat) : Int) * (k : Int) := by omega
  have h3n_pos : (0 : Int) < ((3 ^ n : Nat) : Int) := by
    have : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)
    omega
  cases Nat.lt_or_ge k' k with
  | inl h => exact h
  | inr hge =>
    have hle : (k : Int) ≤ (k' : Int) := by omega
    have hmul : ((3 ^ n : Nat) : Int) * (k : Int) ≤ ((3 ^ n : Nat) : Int) * (k' : Int) :=
      Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt h3n_pos)
    omega

/-- **Conjecture 15 (Counterexample over `ℝ_{>0}`)**:
    The expanding primitive `L3_r1d_j0 = (32k - 1)/27` crosses `y = k` inside the
    first quadrant at `k₀ = 1/5 ∈ (0, 1)`. -/
theorem conj15_real_counterexample :
    (higherReverseMap 3 0 1).a = 5 ∧
    (higherReverseMap 3 0 1).h = -1 ∧
    (higherReverseMap 3 0 1).m = 3 ∧
    (32 * (0 : Int) + (-1) < 27 * 0) ∧
    (32 * (1 : Int) + (-1) > 27 * 1) := by
  decide

/-- **Diophantine Reduction for Expanding Primitives (Conjectures 8 & 15)**:
    If an expanding `Lₙ`-mediated primitive (`n ≥ 2`, `d ≤ 1`, `g = 2^(n+1+d) * 4^t > 3^n`)
    maps ANY integer `k ≥ arrivalKRes n` to `k' ≤ k`, then `(n, t, d)` must satisfy the
    exponentially sharp Baker-type inequality:
    `3 * c_n * (2^(n+1+d) * 4^t - 3^n) ≤ 4 * 4^t - 1`
    (where `c_n = 1` if `n` is odd, `3` if `n` is even). -/
theorem expanding_primitive_diophantine_bound {n t d k k' : Nat} (hn : n ≥ 2)
    (hexp : 3 ^ n < 2 ^ (n + 1 + d) * 4 ^ t)
    (hk_ge : k ≥ arrivalKRes n)
    (hlin : ((3 ^ n : Nat) : Int) * (k' : Int) =
      ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
      (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)))
    (hle : k' ≤ k) :
    3 * (if n % 2 = 1 then 1 else 3) * (2 ^ (n + 1 + d) * 4 ^ t - 3 ^ n) ≤ 4 * 4 ^ t - 1 := by
  let g : Int := ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int)
  let j : Int := ((3 ^ n : Nat) : Int)
  let c : Nat := if n % 2 = 1 then 1 else 3
  -- Since `g > j` and `k ≥ arrivalKRes n`, `(g - j) * arrivalKRes n ≤ (g - j) * k ≤ -h`.
  have hdiff_pos : 0 < g - j := by omega
  have hmono : (g - j) * ((arrivalKRes n : Nat) : Int) ≤ (g - j) * (k : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hdiff_pos)
  have hle_j : j * (k' : Int) ≤ j * (k : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  -- Clear denominators by multiplying by 4 and using `4 * arrivalKRes n + 1 = c * 3^(n - 1)`.
  have h3_n : 3 ^ n = 3 * 3 ^ (n - 1) := by
    calc 3 ^ n = 3 ^ (n - 1 + 1) := by congr 1; omega
      _        = 3 ^ (n - 1) * 3 := Nat.pow_succ 3 (n - 1)
      _        = 3 * 3 ^ (n - 1) := Nat.mul_comm _ _
  have h3_n1 : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
    calc 3 ^ (n - 1) = 3 ^ (n - 2 + 1) := by congr 1; omega
      _              = 3 ^ (n - 2) * 3 := Nat.pow_succ 3 (n - 2)
      _              = 3 * 3 ^ (n - 2) := Nat.mul_comm _ _
  have h2_n1d : 2 ^ (n + 1 + d) = 4 * 2 ^ (n - 1 + d) := by
    have h : n + 1 + d = (n - 1 + d) + 2 := by omega
    rw [h, Nat.pow_add, Nat.mul_comm]
  have hc_arr : 4 * arrivalKRes n + 1 = c * 3 ^ (n - 1) := by
    have h4 := four_mul_arrivalKRes (n := n) (by omega)
    have hpos : 3 ^ (n - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
    by_cases hodd : n % 2 = 1
    · have hc1 : c = 1 := by simp [c, hodd]
      rw [hc1, Nat.one_mul]
      split at h4 <;> omega
    · have hc3 : c = 3 := by simp [c, hodd]
      rw [hc3]
      split at h4
      · rw [h3_n] at h4; omega
      · omega
  have h4arr_Z : 4 * ((arrivalKRes n : Nat) : Int) + 1 =
      (c : Int) * (3 * ((3 ^ (n - 2) : Nat) : Int)) := by
    have h1 : 4 * arrivalKRes n + 1 = c * (3 * 3 ^ (n - 2)) := by rw [← h3_n1]; exact hc_arr
    have := congrArg (fun x : Nat => (x : Int)) h1
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have h4g : g = 4 * ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) := by
    show ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) = 4 * ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int)
    rw [h2_n1d, Nat.mul_assoc, Int.natCast_mul]; rfl
  have h9B : j = 9 * ((3 ^ (n - 2) : Nat) : Int) := by
    show ((3 ^ n : Nat) : Int) = 9 * ((3 ^ (n - 2) : Nat) : Int)
    have h9 : 3 ^ n = 9 * 3 ^ (n - 2) := by rw [h3_n, h3_n1]; omega
    rw [h9, Int.natCast_mul]; rfl
  -- From `hmono` and `hlin`, `4 * (g - j) * arrivalKRes n + g ≤ 4 * 3^(n-2) * (4^t + 2)`.
  have hstep1 : (g - j) * ((arrivalKRes n : Nat) : Int) ≤
      ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) - ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) := by
    have hlin' : j * (k' : Int) = g * (k : Int) +
        (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)) := hlin
    have : (g - j) * (k : Int) = g * (k : Int) - j * (k : Int) := Int.sub_mul _ _ _
    omega
  have hstep2 : (g - j) * (4 * ((arrivalKRes n : Nat) : Int) + 1) ≤
      4 * ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) - j := by
    have e1 : (g - j) * (4 * ((arrivalKRes n : Nat) : Int) + 1) =
        4 * ((g - j) * ((arrivalKRes n : Nat) : Int)) + (g - j) := by
      rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (g - j) 4, Int.mul_assoc]
    omega
  rw [h4arr_Z] at hstep2
  -- Cancel `B = 3^(n - 2) > 0` from both sides!
  let B : Int := ((3 ^ (n - 2) : Nat) : Int)
  have hB_pos : (0 : Int) < B := by
    have : 0 < 3 ^ (n - 2) := Nat.pow_pos (by decide : 0 < 3)
    omega
  have hlhs_B : (g - j) * ((c : Int) * (3 * B)) = B * (3 * (c : Int) * (g - j)) := by
    have e1 : (c : Int) * (3 * B) = B * (3 * (c : Int)) := by
      rw [Int.mul_comm 3 B, ← Int.mul_assoc, Int.mul_comm (c : Int) B, Int.mul_assoc, Int.mul_comm (c : Int) 3]
    rw [e1, ← Int.mul_assoc, Int.mul_comm (g - j) B, Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm (g - j) 3, Int.mul_assoc, Int.mul_comm (g - j) (c : Int)]
  have hrhs_B : 4 * ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) - j =
      B * (4 * ((4 ^ t : Nat) : Int) - 1) := by
    have hcast : ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) = B * (((4 ^ t : Nat) : Int) + 2) := by
      rw [Int.natCast_mul, Int.natCast_add]; rfl
    rw [hcast, h9B, Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_add]
    have e1 : 4 * (B * ((4 ^ t : Nat) : Int)) = B * (4 * ((4 ^ t : Nat) : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm 4 B, Int.mul_assoc]
    have e2 : 4 * (B * 2) = 8 * B := by
      rw [← Int.mul_assoc, Int.mul_comm 4 B, Int.mul_assoc]
      have : (4 : Int) * 2 = 8 := rfl
      rw [this, Int.mul_comm B 8]
    rw [e1, e2]
    change B * (4 * ((4 ^ t : Nat) : Int)) + 8 * B - 9 * B = B * (4 * ((4 ^ t : Nat) : Int)) - B
    omega
  rw [hlhs_B, hrhs_B] at hstep2
  -- Since `B > 0`, `3 * c * (g - j) ≤ 4 * 4^t - 1`.
  have hcancel : 3 * (c : Int) * (g - j) ≤ 4 * ((4 ^ t : Nat) : Int) - 1 := by
    by_cases h : 3 * (c : Int) * (g - j) ≤ 4 * ((4 ^ t : Nat) : Int) - 1
    · exact h
    · have hlt : 4 * ((4 ^ t : Nat) : Int) - 1 < 3 * (c : Int) * (g - j) := by omega
      have hmul := Int.mul_lt_mul_of_pos_left hlt hB_pos
      omega
  have h4t_pos : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have hsub_Z : ((2 ^ (n + 1 + d) * 4 ^ t - 3 ^ n : Nat) : Int) = g - j := by omega
  have hlhs_Z : ((3 * c * (2 ^ (n + 1 + d) * 4 ^ t - 3 ^ n) : Nat) : Int) = 3 * (c : Int) * (g - j) := by
    rw [Int.natCast_mul, Int.natCast_mul, hsub_Z]; rfl
  change 3 * c * (2 ^ (n + 1 + d) * 4 ^ t - 3 ^ n) ≤ 4 * 4 ^ t - 1
  omega

/-- **Conjecture 8 (Complete Elementary Reduction)**:
    Any positive 1-floor self-loop (`k > 0`, `forwardK k = k`) must have `n = forwardSteps k ≥ 2`
    and must arise from an expanding primitive violating the Baker-type bound
    `3 * c_n * (2^(n+1+d) * 4^t - 3^n) ≤ 4 * 4^t - 1`. -/
theorem pos_fixed_point_diophantine_bound {k : Nat} (hk : k > 0) (hfix : forwardK k = k) :
    forwardSteps k ≥ 2 ∧
    ∃ t d : Nat, d ≤ 1 ∧
      3 ^ (forwardSteps k) < 2 ^ (forwardSteps k + 1 + d) * 4 ^ t ∧
      3 * (if forwardSteps k % 2 = 1 then 1 else 3) *
        (2 ^ (forwardSteps k + 1 + d) * 4 ^ t - 3 ^ (forwardSteps k)) ≤ 4 * 4 ^ t - 1 := by
  have hpos : forwardSteps k ≥ 1 := forwardSteps_pos k
  have hne1 : forwardSteps k ≠ 1 := fun hs => no_L1_pos_fixed_point hk hs hfix
  have hn2 : forwardSteps k ≥ 2 := by omega
  refine ⟨hn2, ?_⟩
  rcases (Ln_reverse_complete hn2 k k).mp ⟨rfl, hfix⟩ with ⟨t, d, hd, hlin⟩
  -- Rule out shrinking (`2^(n+1+d) * 4^t < 3^n`), since shrinking gives `k < k`.
  have hexp : 3 ^ (forwardSteps k) < 2 ^ (forwardSteps k + 1 + d) * 4 ^ t := by
    cases Nat.lt_or_ge (2 ^ (forwardSteps k + 1 + d) * 4 ^ t) (3 ^ (forwardSteps k)) with
    | inl hshrink =>
      have hlt := shrinking_higher_strictly_decreases hn2 hshrink hlin
      omega
    | inr hge =>
      -- Cannot be equal since `2^a ≠ 3^n` for `n ≥ 2` (even vs odd).
      have hne : 2 ^ (forwardSteps k + 1 + d) * 4 ^ t ≠ 3 ^ (forwardSteps k) := by
        intro heq
        have heven : (2 ^ (forwardSteps k + 1 + d) * 4 ^ t) % 2 = 0 := by
          have hexp2 : forwardSteps k + 1 + d = (forwardSteps k + d) + 1 := by omega
          rw [hexp2, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
          omega
        have hodd : 3 ^ (forwardSteps k) % 2 = 1 := by
          clear heq heven
          induction forwardSteps k with
          | zero => decide
          | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
        omega
      omega
  -- Also `k ≥ arrivalKRes (forwardSteps k)` since `k = descendToL1 (forwardSteps k) k0`.
  have hk_ge : k ≥ arrivalKRes (forwardSteps k) := by
    have hspec := decodeLayer_spec (x := 6 * k + 1) (by omega)
    have hdesc : forwardK k = 3 ^ (forwardSteps k - 1) * (decodeLayer (6 * k + 1)).2.1 +
        arrivalKRes (forwardSteps k) := by
      unfold forwardK forwardSteps
      exact descendToL1_closed_form hspec.1 _
    rw [hfix] at hdesc
    omega
  exact ⟨t, d, hd, hexp, expanding_primitive_diophantine_bound hn2 hexp hk_ge hlin (Nat.le_refl k)⟩

/-! ### 2. Conjecture 30: `M = 9` Primitive Sealing of the Backward `3`-adic Sieve -/

/-- Membership in the primitive backward `3`-adic sieve target set (Haar measure `5/27`):
    `8 (mod 9) ∪ 2 (mod 27) ∪ 20 (mod 27)`. -/
def InPrimitiveSieve (k : Nat) : Prop :=
  k % 9 = 8 ∨ k % 27 = 2 ∨ k % 27 = 20

/-- Helper: for all `n ≥ 4`, `arrivalKRes n % 27 = 20`. -/
theorem arrivalKRes_mod27 {n : Nat} (hn : n ≥ 4) : arrivalKRes n % 27 = 20 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases Nat.lt_or_ge m 4 with
    | inl hlt =>
      have hm : m = 3 := by omega
      subst hm
      decide
    | inr hge =>
      rw [arrivalKRes_succ (by omega)]
      split
      · have h27 : 27 ∣ 3 ^ (m - 1) := by
          refine ⟨3 ^ (m - 4), ?_⟩
          calc 3 ^ (m - 1) = 3 ^ (3 + (m - 4)) := by congr 1; omega
            _              = 27 * 3 ^ (m - 4)  := Nat.pow_add 3 3 (m - 4)
        rcases h27 with ⟨q, hq⟩
        rw [hq]
        have hprev := ih hge
        omega
      · exact ih hge

/-- **Conjecture 30 (Upper Bound)**:
    Every shrinking `Lₙ`-mediated primitive (`n ≥ 2`) has its integer domain strictly inside
    `InPrimitiveSieve` (`8 mod 9 ∪ 2 mod 27 ∪ 20 mod 27`). -/
theorem shrinking_primitive_in_sieve {n t d k k' : Nat} (hn : n ≥ 2) (hd : d ≤ 1)
    (hshrink : 2 ^ (n + 1 + d) * 4 ^ t < 3 ^ n)
    (hlin : ((3 ^ n : Nat) : Int) * (k' : Int) =
      ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
      (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int))) :
    InPrimitiveSieve k := by
  unfold InPrimitiveSieve
  cases Nat.lt_or_ge n 4 with
  | inl hlt =>
    have hn23 : n = 2 ∨ n = 3 := by omega
    rcases hn23 with rfl | rfl
    · -- `n = 2`: `2^(3+d) * 4^t < 9` forces `d = 0, t = 0`, giving `9 * k' = 8 * k - 1`, so `k % 9 = 8`.
      have hd0 : d = 0 := by
        cases d with | zero => rfl | succ d' =>
          have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
          have h16 : 2 ^ (2 + 1 + (d' + 1)) ≥ 16 := by
            calc 16 = 2 ^ 4 := by rfl
              _     ≤ 2 ^ (2 + 1 + (d' + 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hmul := Nat.mul_le_mul h16 h4t
          omega
      have ht0 : t = 0 := by
        subst hd0
        cases t with | zero => rfl | succ t' =>
          have h4 : 4 ^ (t' + 1) ≥ 4 := by
            calc 4 = 4 ^ 1 := by rfl
              _    ≤ 4 ^ (t' + 1) := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
          omega
      subst hd0 ht0
      simp only [Nat.reduceAdd, Nat.reducePow, Nat.mul_one, Nat.sub_self, Nat.pow_zero,
        Nat.one_mul] at hlin
      left
      omega
    · -- `n = 3`: `2^(4+d) * 4^t < 27` forces `d = 0, t = 0`, giving `27 * k' = 16 * k - 5`, so `k % 27 = 2`.
      have hd0 : d = 0 := by
        cases d with | zero => rfl | succ d' =>
          have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
          have h32 : 2 ^ (3 + 1 + (d' + 1)) ≥ 32 := by
            calc 32 = 2 ^ 5 := by rfl
              _     ≤ 2 ^ (3 + 1 + (d' + 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hmul := Nat.mul_le_mul h32 h4t
          omega
      have ht0 : t = 0 := by
        subst hd0
        cases t with | zero => rfl | succ t' =>
          have : 4 ^ (t' + 1) ≥ 4 := by
            calc 4 = 4 ^ 1 := by rfl
              _    ≤ 4 ^ (t' + 1) := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
          omega
      subst hd0 ht0
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.mul_one, Nat.pow_zero] at hlin
      right; left
      omega
  | inr hn4 =>
    -- For all `n ≥ 4`, `forwardK k' = k` with `forwardSteps k' = n` gives `k = 3^(n-1) * k0 + arrivalKRes n`,
    -- and since `27 ∣ 3^(n-1)` and `arrivalKRes n % 27 = 20`, we have `k % 27 = 20`!
    have hcomp := (Ln_reverse_complete hn k k').mpr ⟨t, d, hd, hlin⟩
    have hspec := decodeLayer_spec (x := 6 * k' + 1) (by omega)
    have hk_desc : k = 3 ^ (n - 1) * (decodeLayer (6 * k' + 1)).2.1 + arrivalKRes n := by
      rw [← hcomp.2]
      unfold forwardK
      have hs : (decodeLayer (6 * k' + 1)).1 = n := hcomp.1
      rw [hs]
      exact descendToL1_closed_form (by omega) _
    have h27 : 27 ∣ 3 ^ (n - 1) := by
      refine ⟨3 ^ (n - 4), ?_⟩
      calc 3 ^ (n - 1) = 3 ^ (3 + (n - 4)) := by congr 1; omega
        _              = 27 * 3 ^ (n - 4)  := Nat.pow_add 3 3 (n - 4)
    rcases h27 with ⟨q, hq⟩
    have harr := arrivalKRes_mod27 hn4
    rw [hq, Nat.mul_assoc] at hk_desc
    right; right
    omega

/-- Helper: build a strictly smaller preimage `k' < k` with `forwardSteps k' = n` and
    `forwardK k' = k` from a concrete shrinking witness `(n, t, d)`. -/
private theorem witness_shrinking {n t d k k' : Nat} (hn : n ≥ 2) (hd : d ≤ 1)
    (hshrink : 2 ^ (n + 1 + d) * 4 ^ t < 3 ^ n)
    (hlin : ((3 ^ n : Nat) : Int) * (k' : Int) =
      ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
      (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int))) :
    k' < k ∧ forwardSteps k' = n ∧ forwardK k' = k := by
  refine ⟨shrinking_higher_strictly_decreases hn hshrink hlin, ?_⟩
  exact (Ln_reverse_complete hn k k').mpr ⟨t, d, hd, hlin⟩

/-- **Conjecture 30 (`M = 9` Primitive Sealing)**:
    Every `k ∈ ℕ` in `8 (mod 9) ∪ 2 (mod 27) ∪ 20 (mod 27)` has a strictly smaller preimage
    `k' < k` with `forwardK k' = k` and `forwardSteps k' ≤ 9`.
    Combined with `shrinking_primitive_in_sieve`, all shrinking primitives for `n ≥ 10`
    are completely redundant! -/
theorem sieve_covered_by_M9 {k : Nat} (hk : InPrimitiveSieve k) :
    ∃ k' < k, forwardSteps k' ≤ 9 ∧ forwardK k' = k := by
  rcases hk with h8 | h2 | h20
  · -- `k % 9 = 8`: `n = 2, t = 0, d = 0` (`(8k - 1)/9`)
    have hw := witness_shrinking (n := 2) (t := 0) (d := 0) (k := k) (k' := (8 * k - 1) / 9)
      (by omega) (by omega) (by decide) (by omega)
    exact ⟨_, hw.1, by omega, hw.2.2⟩
  · -- `k % 27 = 2`: `n = 3, t = 0, d = 0` (`(16k - 5)/27`)
    have hw := witness_shrinking (n := 3) (t := 0) (d := 0) (k := k) (k' := (16 * k - 5) / 27)
      (by omega) (by omega) (by decide) (by omega)
    exact ⟨_, hw.1, by omega, hw.2.2⟩
  · -- `k % 27 = 20`: telescope `M = 4, 5, 6, 7, 8, 9`!
    by_cases h4a : k % 81 = 74
    · have hw := witness_shrinking (n := 4) (t := 0) (d := 0) (k := k) (k' := (32 * k - 19) / 81)
        (by omega) (by omega) (by decide) (by omega)
      exact ⟨_, hw.1, by omega, hw.2.2⟩
    · by_cases h4b : k % 81 = 47
      · have hw := witness_shrinking (n := 4) (t := 0) (d := 1) (k := k) (k' := (64 * k - 11) / 81)
          (by omega) (by omega) (by decide) (by omega)
        exact ⟨_, hw.1, by omega, hw.2.2⟩
      · -- Remaining lift: `k % 81 = 20`
        by_cases h5a : k % 243 = 20
        · have hw := witness_shrinking (n := 5) (t := 0) (d := 0) (k := k) (k' := (64 * k - 65) / 243)
            (by omega) (by omega) (by decide) (by omega)
          exact ⟨_, hw.1, by omega, hw.2.2⟩
        · by_cases h5b : k % 243 = 101
          · have hw := witness_shrinking (n := 5) (t := 0) (d := 1) (k := k) (k' := (128 * k - 49) / 243)
              (by omega) (by omega) (by decide) (by omega)
            exact ⟨_, hw.1, by omega, hw.2.2⟩
          · -- Remaining lift: `k % 243 = 182`
            by_cases h6a : k % 729 = 668
            · have hw := witness_shrinking (n := 6) (t := 0) (d := 0) (k := k) (k' := (128 * k - 211) / 729)
                (by omega) (by omega) (by decide) (by omega)
              exact ⟨_, hw.1, by omega, hw.2.2⟩
            · by_cases h6b : k % 729 = 425
              · have hw := witness_shrinking (n := 6) (t := 0) (d := 1) (k := k) (k' := (256 * k - 179) / 729)
                  (by omega) (by omega) (by decide) (by omega)
                exact ⟨_, hw.1, by omega, hw.2.2⟩
              · -- Remaining lift: `k % 729 = 182`
                by_cases h7a : k % 2187 = 182
                · have hw := witness_shrinking (n := 7) (t := 0) (d := 0) (k := k) (k' := (256 * k - 665) / 2187)
                    (by omega) (by omega) (by decide) (by omega)
                  exact ⟨_, hw.1, by omega, hw.2.2⟩
                · by_cases h7b : k % 2187 = 911
                  · have hw := witness_shrinking (n := 7) (t := 0) (d := 1) (k := k) (k' := (512 * k - 601) / 2187)
                      (by omega) (by omega) (by decide) (by omega)
                    exact ⟨_, hw.1, by omega, hw.2.2⟩
                  · -- Remaining lift: `k % 2187 = 1640`
                    by_cases h8a : k % 6561 = 6014
                    · have hw := witness_shrinking (n := 8) (t := 0) (d := 0) (k := k) (k' := (512 * k - 2059) / 6561)
                        (by omega) (by omega) (by decide) (by omega)
                      exact ⟨_, hw.1, by omega, hw.2.2⟩
                    · by_cases h8b : k % 6561 = 3827
                      · have hw := witness_shrinking (n := 8) (t := 0) (d := 1) (k := k) (k' := (1024 * k - 1931) / 6561)
                          (by omega) (by omega) (by decide) (by omega)
                        exact ⟨_, hw.1, by omega, hw.2.2⟩
                      · -- Remaining lift: `k % 6561 = 1640`, sealed at `M = 9`!
                        by_cases h9a : k % 19683 = 1640
                        · have hw := witness_shrinking (n := 9) (t := 0) (d := 0) (k := k) (k' := (1024 * k - 6305) / 19683)
                            (by omega) (by omega) (by decide) (by omega)
                          exact ⟨_, hw.1, by omega, hw.2.2⟩
                        · by_cases h9b : k % 19683 = 8201
                          · have hw := witness_shrinking (n := 9) (t := 0) (d := 1) (k := k) (k' := (2048 * k - 6049) / 19683)
                              (by omega) (by omega) (by decide) (by omega)
                            exact ⟨_, hw.1, by omega, hw.2.2⟩
                          · -- Final lift: `k % 19683 = 14762`, sealed by `L9_r3p_j0` (`n = 9, t = 2, d = 0`)!
                            have hw := witness_shrinking (n := 9) (t := 2) (d := 0) (k := k) (k' := (16384 * k - 35270) / 19683)
                              (by omega) (by omega) (by decide) (by omega)
                            exact ⟨_, hw.1, by omega, hw.2.2⟩

/-- **Corollary (Minimal Unreached `k` Avoids the Primitive Sieve)**:
    If `k_min` is the smallest natural number not in any floor `Aᵢ`
    (i.e. `¬ ∃ i, InFloor i k_min`, while every `k' < k_min` lies in some floor),
    then `k_min` cannot lie in `8 (mod 9) ∪ 2 (mod 27) ∪ 20 (mod 27)`. -/
theorem minimal_unreached_outside_sieve {k : Nat}
    (hnot : ¬ ∃ i, InFloor i k)
    (hmin : ∀ k' < k, ∃ i, InFloor i k') :
    ¬ InPrimitiveSieve k := by
  intro hsieve
  rcases sieve_covered_by_M9 hsieve with ⟨k', hlt, _, hfwd⟩
  rcases hmin k' hlt with ⟨i, hi⟩
  -- Since `k' ∈ Aᵢ` and `forwardK k' = k`, we must have `k ∈ A_{i-1}` (or `k = 0 ∈ A₀`), contradicting `hnot`!
  cases hi with
  | zero =>
    rw [forwardK_zero] at hfwd
    exact hnot ⟨0, hfwd ▸ InFloor.zero⟩
  | step hprev hr =>
    rw [hr.2] at hfwd
    exact hnot ⟨_, hfwd ▸ hprev⟩

/-! ### 3. Refutation of Conjecture 23.1 -/

/-- `k`-fold self-composition of a `ReverseMap` (for `k ≥ 1`). -/
def iterCompose (f : ReverseMap) : Nat → ReverseMap
  | 0 => ⟨0, 0, 0⟩
  | 1 => f
  | k + 1 => f.compose (iterCompose f k)

/-- **Refutation of Conjecture 23.1**:
    Conjecture 23.1 claimed that if `f₂` has `f₂.codRes ≠ 0`, then `(f₂ ∘ f₁).codRes ≠ f₁.codRes`.
    In fact, for the primitive `L₇`-mediated reverse map `f₂ = higherReverseMap 7 0 1`
    (`(512k - 601) / 2187`, which has `f₂.codRes = 213 ≠ 0`) and its 10-fold self-composition
    `f₁ = f₂^10` (manifestly achievable), the 2-adic expansion of the fixed point
    `-601 / (2187 - 512) = -601 / 1675 ∈ ℤ₂` has nine consecutive `0` bits at positions
    `90..98`, forcing `(f₂ ∘ f₁).codRes = f₁.codRes = 756806328494465314326389973`. -/
theorem conj23_1_counterexample :
    let f2 := higherReverseMap 7 0 1
    let f1 := iterCompose f2 10
    f2.codRes ≠ 0 ∧ (f2.compose f1).codRes = f1.codRes := by
  let f2 := higherReverseMap 7 0 1
  let f1 := iterCompose f2 10
  let B : Int := 756806328494465314326389973
  have hf2_cod : f2.codRes = 213 := by
    have hin : f2.InCodomain 213 := by
      unfold ReverseMap.InCodomain
      refine ⟨911, by decide⟩
    have hmod := (ReverseMap.inCodomain_iff_modEq f2 213).mp hin
    have hlt : (213 : Int) % ((2 ^ f2.a : Nat) : Int) = 213 := by decide
    omega
  have hf1_cod : f1.codRes = B := by
    have hin : f1.InCodomain B := by
      unfold ReverseMap.InCodomain
      refine ⟨(((3 ^ f1.m : Nat) : Int) * B - f1.h) / ((2 ^ f1.a : Nat) : Int), ?_⟩
      have hrem : (((3 ^ f1.m : Nat) : Int) * B - f1.h) % ((2 ^ f1.a : Nat) : Int) = 0 := by decide
      have hdiv := Int.mul_ediv_add_emod (((3 ^ f1.m : Nat) : Int) * B - f1.h) ((2 ^ f1.a : Nat) : Int)
      rw [hrem, Int.add_zero] at hdiv
      exact hdiv.symm
    have hmod := (ReverseMap.inCodomain_iff_modEq f1 B).mp hin
    have hlt : B % ((2 ^ f1.a : Nat) : Int) = B := by decide
    omega
  have hf21_cod : (f2.compose f1).codRes = B := by
    have hin : (f2.compose f1).InCodomain B := by
      unfold ReverseMap.InCodomain
      refine ⟨(((3 ^ (f2.compose f1).m : Nat) : Int) * B - (f2.compose f1).h) / ((2 ^ (f2.compose f1).a : Nat) : Int), ?_⟩
      have hrem : (((3 ^ (f2.compose f1).m : Nat) : Int) * B - (f2.compose f1).h) % ((2 ^ (f2.compose f1).a : Nat) : Int) = 0 := by decide
      have hdiv := Int.mul_ediv_add_emod (((3 ^ (f2.compose f1).m : Nat) : Int) * B - (f2.compose f1).h) ((2 ^ (f2.compose f1).a : Nat) : Int)
      rw [hrem, Int.add_zero] at hdiv
      exact hdiv.symm
    have hmod := (ReverseMap.inCodomain_iff_modEq (f2.compose f1) B).mp hin
    have hlt : B % ((2 ^ (f2.compose f1).a : Nat) : Int) = B := by decide
    omega
  exact ⟨by rw [hf2_cod]; decide, by rw [hf21_cod, hf1_cod]⟩

end CollatzLean
