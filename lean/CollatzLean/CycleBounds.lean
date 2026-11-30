import CollatzLean.Cycles

/-!
# CollatzLean.CycleBounds

Formalization of **Theorem 35 ($d$-Floor Cycle Product Theorem)** and its corollaries:

1. **Barrier for All Achievable Maps (`achievable_satisfiesBarrier`)**:
   Every `Achievable` reverse map satisfies the `-1/3` barrier `3 * h < 2^a - 3^m`.
2. **Unconditional Primitive Drop Lemma (`Ln_step_drop_bound`)**:
   For every `Lₙ`-mediated step (`n = forwardSteps k' ≥ 2`, `forwardK k' = k`),
   `2^(n - 1) * (3^n * k') > (2^(n - 1) - 1) * (2^a * k)`,
   independent of `t` and `d`. For every `L₁` step (`n = 1`), `3 * k' ≥ 2^a * k`.
3. **No Pure-`L₁` Cycles (`no_pure_L1_cycle`)**:
   Every non-trivial `d`-floor cycle (`k > 0, d ≥ 1, iter forwardK d k = k`) must pass
   through at least one higher-layer step `forwardSteps ≥ 2`.
4. **Theorem 35 (`dfloor_cycle_product_bound`)**:
   For every non-trivial `d`-floor cycle (`k > 0, d ≥ 1, iter forwardK d k = k`),
   the realized achievable map `F` satisfies:
   `3^F.m < 2^F.a ∧ F.h < 0 ∧ 2^F.a * cycleDen d k < 3^F.m * cycleNum d k`,
   where `cycleNum d k = ∏_{i < d, mᵢ ≥ 2} 2^(mᵢ - 1)` and
   `cycleDen d k = ∏_{i < d, mᵢ ≥ 2} (2^(mᵢ - 1) - 1)`.
5. **Single-`Lₙ` Cycle Baker Bound (`single_Ln_cycle_baker_bound`)**:
   If a `d`-floor cycle has exactly one higher-layer step (of depth `n ≥ 2`) and
   arbitrarily many `L₁` steps, then `0 < 2^F.a - 3^F.m` and
   `2^(n - 1) * (2^F.a - 3^F.m) < 2^F.a`.
-/

namespace CollatzLean

/-! ### 1. Barrier Invariant for All Achievable Maps -/

theorem L1ReverseMap_satisfiesBarrier (j : Nat) : (L1ReverseMap j).SatisfiesBarrier := by
  simp only [ReverseMap.SatisfiesBarrier, L1ReverseMap, Nat.pow_one]
  have h3a : 3 * aL1 j + 2 = (if j % 2 = 0 then 2 else 5) * 4 ^ (j / 2) := by
    unfold aL1
    have hmod : 4 ^ (j / 2) % 3 = 1 := by
      induction (j / 2) with
      | zero => decide
      | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    have hge : 4 ^ (j / 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
    by_cases he : j % 2 = 0 <;> simp only [he, ↓reduceIte] <;> omega
  have hpow2 : 2 ^ (j + 2) = (if j % 2 = 0 then 4 else 8) * 4 ^ (j / 2) := by
    have h4 : 4 ^ (j / 2) = 2 ^ (2 * (j / 2)) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4]
    by_cases he : j % 2 = 0
    · simp only [he, ↓reduceIte]
      have hj : j + 2 = 2 + 2 * (j / 2) := by omega
      rw [hj, Nat.pow_add]
    · simp only [he, ↓reduceIte]
      have hj : j + 2 = 3 + 2 * (j / 2) := by omega
      rw [hj, Nat.pow_add]
  have h4pos : 4 ^ (j / 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  by_cases he : j % 2 = 0 <;> simp only [he, ↓reduceIte] at h3a hpow2 <;>
    rw [hpow2] <;> omega

theorem higherReverseMap_satisfiesBarrier {n t d : Nat} (hn : n ≥ 2) :
    (higherReverseMap n t d).SatisfiesBarrier := by
  simp only [ReverseMap.SatisfiesBarrier, higherReverseMap]
  have h2a : 2 ^ (n + 1 + d + 2 * t) = 4 * (2 ^ (n - 1 + d) * 4 ^ t) := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4, ← Nat.pow_add, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
    congr 1; omega
  have h3n : 3 ^ n = 9 * 3 ^ (n - 2) := by
    have : n = 2 + (n - 2) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have h4pos : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h2pos : 2 ^ (n - 1 + d) * 4 ^ t ≥ 1 :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) h4pos
  have h3pos : 3 ^ (n - 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
  have h1 : 3 * (3 ^ (n - 2) * (4 ^ t + 2)) ≥ 9 * 3 ^ (n - 2) := by
    have hft : 4 ^ t + 2 ≥ 3 := by omega
    have hmul : 3 ^ (n - 2) * (4 ^ t + 2) ≥ 3 ^ (n - 2) * 3 := Nat.mul_le_mul_left _ hft
    omega
  rw [h2a, h3n]
  have h1I : ((9 * 3 ^ (n - 2) : Nat) : Int) ≤ ((3 * (3 ^ (n - 2) * (4 ^ t + 2)) : Nat) : Int) :=
    Int.ofNat_le.mpr h1
  rw [Int.natCast_mul] at h1I
  have h3I : 3 * ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) ≥ ((9 * 3 ^ (n - 2) : Nat) : Int) := h1I
  have h2I : ((4 * (2 ^ (n - 1 + d) * 4 ^ t) : Nat) : Int) = 4 * ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) := by
    rw [Int.natCast_mul]; rfl
  rw [h2I]
  omega

theorem achievable_satisfiesBarrier {F : ReverseMap} (hA : Achievable F) : F.SatisfiesBarrier := by
  induction hA with
  | primL1 j => exact L1ReverseMap_satisfiesBarrier j
  | primLn hn _ => exact higherReverseMap_satisfiesBarrier hn
  | comp _ _ ih2 ih1 => exact ReverseMap.compose_barrier ih1 ih2

/-! ### 2. Unconditional Primitive Drop Lemma (`1 - 1 / 2^(n - 1)`) -/

/-- Arrival lower bound for any `k'`: `forwardK k' ≥ arrivalKRes (forwardSteps k')`. -/
theorem forwardK_ge_arrivalKRes (k' : Nat) :
    forwardK k' ≥ arrivalKRes (forwardSteps k') := by
  have hspec := decodeLayer_spec (x := 6 * k' + 1) (by omega)
  have hdesc : forwardK k' = 3 ^ (forwardSteps k' - 1) * (decodeLayer (6 * k' + 1)).2.1 +
      arrivalKRes (forwardSteps k') := by
    unfold forwardK forwardSteps
    exact descendToL1_closed_form hspec.1 _
  omega

/-- Per-step product numerator factor: `1` for `L₁`, `2^(n - 1)` for `Lₙ` (`n ≥ 2`). -/
def stepNum (n : Nat) : Nat :=
  if n = 1 then 1 else 2 ^ (n - 1)

/-- Per-step product denominator factor: `1` for `L₁`, `2^(n - 1) - 1` for `Lₙ` (`n ≥ 2`). -/
def stepDen (n : Nat) : Nat :=
  if n = 1 then 1 else 2 ^ (n - 1) - 1

theorem stepNum_pos (n : Nat) : 0 < stepNum n := by
  unfold stepNum
  split
  · omega
  · exact Nat.pow_pos (by decide : 0 < 2)

theorem stepDen_pos {n : Nat} (hn : n ≥ 1) : 0 < stepDen n := by
  unfold stepDen
  split
  · omega
  · next hne =>
    have hge : 2 ^ (n - 1) ≥ 2 := by
      have : n - 1 = 1 + (n - 2) := by omega
      rw [this, Nat.pow_add]
      have hp : 2 ^ (n - 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
      omega
    omega

/-- **Unconditional Primitive Drop Lemma (`Lₙ`, `n ≥ 2`)**:
    For every `Lₙ`-mediated primitive (`n ≥ 2, d ≤ 1, t ≥ 0`) mapping `k ↦ k'`
    with `k ≥ arrivalKRes n`:
    `2^(n - 1) * (3^n * k') > (2^(n - 1) - 1) * (2^(n + 1 + d + 2*t) * k)`. -/
theorem Ln_primitive_drop_bound {n t d k k' : Nat} (hn : n ≥ 2) (hk : k ≥ arrivalKRes n)
    (hlin : ((3 ^ n : Nat) : Int) * (k' : Int) =
      ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
      (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int))) :
    2 ^ (n - 1) * (3 ^ n * k') > (2 ^ (n - 1) - 1) * (2 ^ (n + 1 + d + 2 * t) * k) := by
  have h4arr : 4 * arrivalKRes n ≥ 3 ^ (n - 1) - 1 := by
    have h := four_mul_arrivalKRes (n := n) (by omega)
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte] at h
      have h3 : 3 ^ n ≥ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
    · simp only [he, ↓reduceIte] at h; omega
  have h4k : 4 * k ≥ 3 ^ (n - 1) - 1 := by omega
  have h2a : 2 ^ (n + 1 + d + 2 * t) = 2 ^ (n + 1 + d) * 4 ^ t := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4, Nat.pow_add]
  have h2split : 2 ^ (n + 1 + d) = 2 ^ (n - 1) * (4 * 2 ^ d) := by
    have : n + 1 + d = (n - 1) + (2 + d) := by omega
    rw [this, Nat.pow_add, Nat.pow_add]
  have h2nm1 : 2 ^ (n - 1) ≥ 2 := by
    have : n - 1 = 1 + (n - 2) := by omega
    rw [this, Nat.pow_add]
    have hp : 2 ^ (n - 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
    omega
  have h2d : 2 ^ d ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
  have h2nd : 2 ^ (n - 1 + d) ≥ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h3nm1 : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
    have : n - 1 = 1 + (n - 2) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have h3p : 3 ^ (n - 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
  -- Core Nat inequality: (4 * 2^d * k + 2^(n - 1 + d)) * 4^t > 3^(n - 2) * (4^t + 2)
  have hcore : (4 * 2 ^ d * k + 2 ^ (n - 1 + d)) * 4 ^ t > 3 ^ (n - 2) * (4 ^ t + 2) := by
    have hleft1 : 4 * 2 ^ d * k ≥ 4 * k := by
      have : 4 * 2 ^ d * k = (4 * k) * 2 ^ d := by ac_rfl
      rw [this]
      exact Nat.le_mul_of_pos_right (4 * k) h2d
    have hsum : 4 * 2 ^ d * k + 2 ^ (n - 1 + d) > 3 ^ (n - 1) := by omega
    have hmul1 : (4 * 2 ^ d * k + 2 ^ (n - 1 + d)) * 4 ^ t > 3 ^ (n - 1) * 4 ^ t :=
      Nat.mul_lt_mul_of_pos_right hsum h4t
    have hmul2 : 3 ^ (n - 2) * (4 ^ t + 2) ≤ 3 ^ (n - 1) * 4 ^ t := by
      rw [h3nm1]
      have hft : 4 ^ t + 2 ≤ 3 * 4 ^ t := by omega
      calc 3 ^ (n - 2) * (4 ^ t + 2)
          ≤ 3 ^ (n - 2) * (3 * 4 ^ t) := Nat.mul_le_mul_left _ hft
        _ = 3 * 3 ^ (n - 2) * 4 ^ t := by ac_rfl
    omega
  -- Multiply by 2^(n - 1): 2^(n + 1 + d) * 4^t * k + 2^(n - 1) * h > 0
  have hcore2 : 2 ^ (n + 1 + d) * 4 ^ t * k + 2 ^ (n - 1) * (2 ^ (n - 1 + d) * 4 ^ t) >
      2 ^ (n - 1) * (3 ^ (n - 2) * (4 ^ t + 2)) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hcore (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (n - 1))
    have eL : 2 ^ (n - 1) * ((4 * 2 ^ d * k + 2 ^ (n - 1 + d)) * 4 ^ t) =
        2 ^ (n + 1 + d) * 4 ^ t * k + 2 ^ (n - 1) * (2 ^ (n - 1 + d) * 4 ^ t) := by
      rw [Nat.add_mul, Nat.mul_add, h2split]
      have e1 : 2 ^ (n - 1) * (4 * 2 ^ d * k * 4 ^ t) = 2 ^ (n - 1) * (4 * 2 ^ d) * 4 ^ t * k := by ac_rfl
      have e2 : 2 ^ (n - 1) * (2 ^ (n - 1 + d) * 4 ^ t) = 2 ^ (n - 1) * (2 ^ (n - 1 + d) * 4 ^ t) := rfl
      rw [e1]
    rw [eL] at hmul
    exact hmul
  -- Lift to Int and combine with hlin
  have hcoreI : ((2 ^ (n - 1) : Nat) : Int) * ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) <
      ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
      ((2 ^ (n - 1) : Nat) : Int) * ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) := by
    have h := Int.ofNat_lt.mpr hcore2
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at h
    exact h
  have hlin_mul : ((2 ^ (n - 1) : Nat) : Int) * (((3 ^ n : Nat) : Int) * (k' : Int)) =
      ((2 ^ (n - 1) : Nat) : Int) * (((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int)) +
      ((2 ^ (n - 1) : Nat) : Int) * ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) -
      ((2 ^ (n - 1) : Nat) : Int) * ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) := by
    rw [hlin, Int.mul_add, Int.mul_sub]; omega
  have hsubI : (((2 ^ (n - 1) - 1 : Nat) : Int)) = ((2 ^ (n - 1) : Nat) : Int) - 1 := by omega
  have hgoalI : (((2 ^ (n - 1) - 1) * (2 ^ (n + 1 + d + 2 * t) * k) : Nat) : Int) <
      ((2 ^ (n - 1) * (3 ^ n * k') : Nat) : Int) := by
    rw [h2a]
    have eL : (((2 ^ (n - 1) - 1) * (2 ^ (n + 1 + d) * 4 ^ t * k) : Nat) : Int) =
        ((2 ^ (n - 1) : Nat) : Int) * (((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int)) -
        ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul (2 ^ (n + 1 + d) * 4 ^ t) k, hsubI, Int.sub_mul, Int.one_mul]
    have eR : ((2 ^ (n - 1) * (3 ^ n * k') : Nat) : Int) =
        ((2 ^ (n - 1) : Nat) : Int) * (((3 ^ n : Nat) : Int) * (k' : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul]
    rw [eL, eR]
    omega
  exact Int.ofNat_lt.mp hgoalI

/-! ### 3. Chain Products Along `d` Steps of `forwardK` -/

/-- Product of `stepNum (forwardSteps (iter forwardK i k))` for `i = 0 .. d - 1`. -/
def cycleNum : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, k => stepNum (forwardSteps k) * cycleNum d (forwardK k)

/-- Product of `stepDen (forwardSteps (iter forwardK i k))` for `i = 0 .. d - 1`. -/
def cycleDen : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, k => stepDen (forwardSteps k) * cycleDen d (forwardK k)

/-- Sum of `forwardSteps (iter forwardK i k)` for `i = 0 .. d - 1`. -/
def cycleM : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, k => forwardSteps k + cycleM d (forwardK k)

/-- Whether at least one step `i < d` has `forwardSteps (iter forwardK i k) ≥ 2`. -/
def hasHigherStep : Nat → Nat → Prop
  | 0, _ => False
  | d + 1, k => forwardSteps k ≥ 2 ∨ hasHigherStep d (forwardK k)

theorem cycleNum_pos (d k : Nat) : 0 < cycleNum d k := by
  induction d generalizing k with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    simp only [cycleNum]
    exact Nat.mul_pos (stepNum_pos _) (ih _)

theorem cycleDen_pos (d k : Nat) : 0 < cycleDen d k := by
  induction d generalizing k with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    simp only [cycleDen]
    exact Nat.mul_pos (stepDen_pos (forwardSteps_pos _)) (ih _)

/-- One-step primitive realization + drop inequality for any `k'`. -/
theorem forwardK_one_step_drop (k' : Nat) :
    ∃ p : ReverseMap, Achievable p ∧
      p.m = forwardSteps k' ∧
      p.InDomain ((forwardK k' : Nat) : Int) ∧
      p.eval ((forwardK k' : Nat) : Int) = (k' : Int) ∧
      stepDen (forwardSteps k') * (2 ^ p.a * forwardK k') ≤
        stepNum (forwardSteps k') * (3 ^ p.m * k') ∧
      (forwardSteps k' ≥ 2 →
        stepDen (forwardSteps k') * (2 ^ p.a * forwardK k') <
          stepNum (forwardSteps k') * (3 ^ p.m * k')) := by
  have hpos := forwardSteps_pos k'
  by_cases hs1 : forwardSteps k' = 1
  · rcases (L1_reverse_complete (forwardK k') k').mp ⟨hs1, rfl⟩ with ⟨j, hj⟩
    refine ⟨L1ReverseMap j, Achievable.primL1 j, by simp [L1ReverseMap, hs1], ?_, ?_, ?_, ?_⟩
    · simp only [ReverseMap.InDomain, L1ReverseMap, Nat.pow_one]
      refine ⟨(k' : Int), ?_⟩
      have hcast : ((3 * k' : Nat) : Int) = ((2 ^ (j + 2) * forwardK k' + aL1 j : Nat) : Int) :=
        congrArg (fun x : Nat => (x : Int)) hj
      simp only [Int.natCast_add, Int.natCast_mul] at hcast
      omega
    · simp only [ReverseMap.eval, L1ReverseMap, Nat.pow_one]
      have hcast : ((2 ^ (j + 2) : Nat) : Int) * ((forwardK k' : Nat) : Int) + (aL1 j : Int) =
          (3 : Int) * (k' : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hj
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      rw [hcast]
      exact Int.mul_ediv_cancel_left (k' : Int) (by decide)
    · simp only [stepDen, stepNum, hs1, ↓reduceIte, Nat.one_mul, L1ReverseMap, Nat.pow_one]
      omega
    · intro hge; omega
  · have hn2 : forwardSteps k' ≥ 2 := by omega
    rcases (Ln_reverse_complete hn2 (forwardK k') k').mp ⟨rfl, rfl⟩ with ⟨t, d, hd, hlin⟩
    have hdrop := Ln_primitive_drop_bound hn2 (forwardK_ge_arrivalKRes k') hlin
    refine ⟨higherReverseMap (forwardSteps k') t d, Achievable.primLn hn2 hd, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [ReverseMap.InDomain, higherReverseMap]
      refine ⟨(k' : Int), ?_⟩
      have h2a : 2 ^ (forwardSteps k' + 1 + d + 2 * t) = 2 ^ (forwardSteps k' + 1 + d) * 4 ^ t := by
        have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
        rw [h4, Nat.pow_add]
      rw [h2a]; omega
    · unfold ReverseMap.eval higherReverseMap
      have h2a : 2 ^ (forwardSteps k' + 1 + d + 2 * t) = 2 ^ (forwardSteps k' + 1 + d) * 4 ^ t := by
        have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
        rw [h4, Nat.pow_add]
      rw [h2a]
      have h3pos : ((3 ^ forwardSteps k' : Nat) : Int) ≠ 0 := by
        have : 0 < 3 ^ forwardSteps k' := Nat.pow_pos (by decide : 0 < 3)
        omega
      have heq : ((2 ^ (forwardSteps k' + 1 + d) * 4 ^ t : Nat) : Int) * ((forwardK k' : Nat) : Int) +
          (((2 ^ (forwardSteps k' - 1 + d) * 4 ^ t : Nat) : Int) -
            ((3 ^ (forwardSteps k' - 2) * (4 ^ t + 2) : Nat) : Int)) =
          ((3 ^ forwardSteps k' : Nat) : Int) * (k' : Int) := hlin.symm
      rw [heq, Int.mul_ediv_cancel_left (k' : Int) h3pos]
    · simp only [stepDen, stepNum, hs1, ↓reduceIte, higherReverseMap]
      exact Nat.le_of_lt hdrop
    · intro _
      simp only [stepDen, stepNum, hs1, ↓reduceIte, higherReverseMap]
      exact hdrop

/-- Helper: `forwardK 0 = 0`, so if `iter forwardK d k = k > 0` then all iterates are `> 0`. -/
theorem forwardK_zero_eq : forwardK 0 = 0 :=
  ((L1_reverse_complete 0 0).mpr ⟨0, by decide⟩).2

theorem iter_forwardK_zero (d : Nat) : iter forwardK d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iter_succ, forwardK_zero_eq, ih]

theorem forwardK_pos_of_iter_pos {d k : Nat} (hpos : 0 < iter forwardK (d + 1) k) :
    0 < forwardK k := by
  by_cases h0 : forwardK k = 0
  · rw [iter_succ, h0, iter_forwardK_zero] at hpos
    omega
  · omega

/-- Multi-step realization + product bound along `d ≥ 1` steps of `forwardK`, assuming
    all intermediate iterates are positive (`iter forwardK d k > 0`). -/
theorem forwardK_chain_drop (d : Nat) (hd : d ≥ 1) :
    ∀ k : Nat, 0 < iter forwardK d k →
      ∃ F : ReverseMap, Achievable F ∧
        F.m = cycleM d k ∧
        F.InDomain ((iter forwardK d k : Nat) : Int) ∧
        F.eval ((iter forwardK d k : Nat) : Int) = (k : Int) ∧
        cycleDen d k * 2 ^ F.a * iter forwardK d k ≤ cycleNum d k * 3 ^ F.m * k ∧
        (hasHigherStep d k →
          cycleDen d k * 2 ^ F.a * iter forwardK d k < cycleNum d k * 3 ^ F.m * k) := by
  induction d with
  | zero => omega
  | succ d ih =>
    intro k hpos
    rcases forwardK_one_step_drop k with ⟨p, hpA, hpm, hpDom, hpEv, hpLe, hpLt⟩
    cases d with
    | zero =>
      refine ⟨p, hpA, by simp [cycleM, hpm], by simpa [iter] using hpDom,
        by simpa [iter] using hpEv, ?_, ?_⟩
      · simp only [cycleDen, cycleNum, iter, Nat.mul_one]
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact hpLe
      · intro hh
        simp only [hasHigherStep, or_false] at hh
        simp only [cycleDen, cycleNum, iter, Nat.mul_one]
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact hpLt hh
    | succ d' =>
      have hfk_pos : 0 < forwardK k := forwardK_pos_of_iter_pos hpos
      have hiter_eq : iter forwardK (d' + 1 + 1) k = iter forwardK (d' + 1) (forwardK k) :=
        iter_succ forwardK (d' + 1) k
      have hpos' : 0 < iter forwardK (d' + 1) (forwardK k) := by rw [← hiter_eq]; exact hpos
      rcases ih (by omega) (forwardK k) hpos' with ⟨F, hFA, hFm, hFDom, hFEv, hFLe, hFLt⟩
      refine ⟨p.compose F, Achievable.comp hpA hFA, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ReverseMap.compose, cycleM, hpm, hFm]; omega
      · rw [hiter_eq, ReverseMap.compose_inDomain_iff]
        exact ⟨hFDom, by rw [hFEv]; exact hpDom⟩
      · have hdom : (p.compose F).InDomain ((iter forwardK (d' + 1 + 1) k : Nat) : Int) := by
          rw [hiter_eq, ReverseMap.compose_inDomain_iff]
          exact ⟨hFDom, by rw [hFEv]; exact hpDom⟩
        rw [ReverseMap.compose_eval hdom, hiter_eq, hFEv, hpEv]
      · have hprod := Nat.mul_le_mul hpLe hFLe
        refine Nat.le_of_mul_le_mul_left ?_ hfk_pos
        have hcd : cycleDen (d' + 1 + 1) k = stepDen (forwardSteps k) * cycleDen (d' + 1) (forwardK k) := rfl
        have hcn : cycleNum (d' + 1 + 1) k = stepNum (forwardSteps k) * cycleNum (d' + 1) (forwardK k) := rfl
        simp only [ReverseMap.compose]
        rw [hcd, hcn, hiter_eq, Nat.pow_add 2 F.a p.a, Nat.pow_add 3 F.m p.m]
        have eL : forwardK k * (stepDen (forwardSteps k) * cycleDen (d' + 1) (forwardK k) *
            (2 ^ F.a * 2 ^ p.a) * iter forwardK (d' + 1) (forwardK k)) =
            stepDen (forwardSteps k) * (2 ^ p.a * forwardK k) *
            (cycleDen (d' + 1) (forwardK k) * 2 ^ F.a * iter forwardK (d' + 1) (forwardK k)) := by ac_rfl
        have eR : forwardK k * (stepNum (forwardSteps k) * cycleNum (d' + 1) (forwardK k) *
            (3 ^ F.m * 3 ^ p.m) * k) =
            stepNum (forwardSteps k) * (3 ^ p.m * k) *
            (cycleNum (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) := by ac_rfl
        rw [eL, eR]
        exact hprod
      · intro hh
        change forwardSteps k ≥ 2 ∨ hasHigherStep (d' + 1) (forwardK k) at hh
        apply Nat.lt_of_mul_lt_mul_left (a := forwardK k)
        have hcd : cycleDen (d' + 1 + 1) k = stepDen (forwardSteps k) * cycleDen (d' + 1) (forwardK k) := rfl
        have hcn : cycleNum (d' + 1 + 1) k = stepNum (forwardSteps k) * cycleNum (d' + 1) (forwardK k) := rfl
        simp only [ReverseMap.compose]
        rw [hcd, hcn, hiter_eq, Nat.pow_add 2 F.a p.a, Nat.pow_add 3 F.m p.m]
        have eL : forwardK k * (stepDen (forwardSteps k) * cycleDen (d' + 1) (forwardK k) *
            (2 ^ F.a * 2 ^ p.a) * iter forwardK (d' + 1) (forwardK k)) =
            stepDen (forwardSteps k) * (2 ^ p.a * forwardK k) *
            (cycleDen (d' + 1) (forwardK k) * 2 ^ F.a * iter forwardK (d' + 1) (forwardK k)) := by ac_rfl
        have eR : forwardK k * (stepNum (forwardSteps k) * cycleNum (d' + 1) (forwardK k) *
            (3 ^ F.m * 3 ^ p.m) * k) =
            stepNum (forwardSteps k) * (3 ^ p.m * k) *
            (cycleNum (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) := by ac_rfl
        rw [eL, eR]
        rcases hh with hh1 | hh2
        · have hlt1 := hpLt hh1
          have hposR : 0 < cycleNum (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k :=
            Nat.mul_pos (Nat.mul_pos (cycleNum_pos _ _) (Nat.pow_pos (by decide : 0 < 3))) hfk_pos
          calc stepDen (forwardSteps k) * (2 ^ p.a * forwardK k) *
                (cycleDen (d' + 1) (forwardK k) * 2 ^ F.a * iter forwardK (d' + 1) (forwardK k))
              ≤ stepDen (forwardSteps k) * (2 ^ p.a * forwardK k) *
                (cycleNum (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) :=
                Nat.mul_le_mul_left _ hFLe
            _ < stepNum (forwardSteps k) * (3 ^ p.m * k) *
                (cycleNum (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) :=
                Nat.mul_lt_mul_of_pos_right hlt1 hposR
        · have hlt2 := hFLt hh2
          have hposL : 0 < stepNum (forwardSteps k) * (3 ^ p.m * k) := by
            have hk_pos : 0 < k := by
              have h1 : 0 < stepDen (forwardSteps k) * (2 ^ p.a * forwardK k) :=
                Nat.mul_pos (stepDen_pos (forwardSteps_pos _))
                  (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hfk_pos)
              have h2 : 0 < stepNum (forwardSteps k) * (3 ^ p.m * k) := Nat.lt_of_lt_of_le h1 hpLe
              by_cases hk0 : k = 0
              · rw [hk0, Nat.mul_zero, Nat.mul_zero] at h2; omega
              · omega
            exact Nat.mul_pos (stepNum_pos _) (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hk_pos)
          calc stepDen (forwardSteps k) * (2 ^ p.a * forwardK k) *
                (cycleDen (d' + 1) (forwardK k) * 2 ^ F.a * iter forwardK (d' + 1) (forwardK k))
              ≤ stepNum (forwardSteps k) * (3 ^ p.m * k) *
                (cycleDen (d' + 1) (forwardK k) * 2 ^ F.a * iter forwardK (d' + 1) (forwardK k)) :=
                Nat.mul_le_mul_right _ hpLe
            _ < stepNum (forwardSteps k) * (3 ^ p.m * k) *
                (cycleNum (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) :=
                Nat.mul_lt_mul_of_pos_left hlt2 hposL

/-! ### 4. No Pure-`L₁` Cycles & Theorem 35 (`dfloor_cycle_product_bound`) -/

/-- If a `d`-step chain has no higher-layer step, `cycleNum d k = 1` and `cycleDen d k = 1`. -/
theorem no_higher_step_num_den : ∀ d k, ¬ hasHigherStep d k →
    cycleNum d k = 1 ∧ cycleDen d k = 1 := by
  intro d
  induction d with
  | zero => intro k _; exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro k hno
    simp only [hasHigherStep, not_or] at hno
    have hs1 : forwardSteps k = 1 := by
      have := forwardSteps_pos k; omega
    have ⟨h1, h2⟩ := ih (forwardK k) hno.2
    simp only [cycleNum, cycleDen, stepNum, stepDen, hs1, ↓reduceIte, h1, h2, Nat.one_mul, and_self]

/-- **Theorem 35 ($d$-Floor Cycle Product Theorem)**:
    For every non-trivial `d`-floor cycle (`k > 0`, `d ≥ 1`, `iter forwardK d k = k`):
    1. At least one step visits a higher layer `Lₙ` (`n ≥ 2`).
    2. The realizing achievable map `F` is expanding (`3^F.m < 2^F.a`) with `F.h < 0`.
    3. `2^F.a * cycleDen d k < 3^F.m * cycleNum d k`, i.e.
       `1 < 2^F.a / 3^F.m < ∏_{i < d, mᵢ ≥ 2} (2^(mᵢ - 1) / (2^(mᵢ - 1) - 1))`. -/
theorem dfloor_cycle_product_bound {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k) :
    hasHigherStep d k ∧
    ∃ F : ReverseMap, Achievable F ∧
      F.m = cycleM d k ∧
      F.InDomain (k : Int) ∧
      F.eval (k : Int) = (k : Int) ∧
      3 ^ F.m < 2 ^ F.a ∧
      F.h < 0 ∧
      2 ^ F.a * cycleDen d k < 3 ^ F.m * cycleNum d k := by
  have hpos : 0 < iter forwardK d k := by rw [hcyc]; exact hk
  rcases forwardK_chain_drop d hd k hpos with ⟨F, hFA, hFm, hFDom, hFEv, hFLe, hFLt⟩
  rw [hcyc] at hFDom hFEv hFLe hFLt
  -- From Barrier (C29), 3^F.m < 2^F.a and F.h < 0
  have hbar := achievable_satisfiesBarrier hFA
  have hfix_lin : ((2 ^ F.a : Nat) : Int) * (k : Int) + F.h = ((3 ^ F.m : Nat) : Int) * (k : Int) := by
    have h := ReverseMap.eval_mul_eq hFDom
    rw [hFEv] at h
    exact h.symm
  have ⟨hexp, hneg_fn⟩ := ReverseMap.cycle_must_be_expanding hbar (Int.natCast_nonneg k) hfix_lin
  have hneg : F.h < 0 := hneg_fn (by omega)
  -- Deduce hasHigherStep d k: if not, cycleNum = cycleDen = 1, giving 2^F.a * k ≤ 3^F.m * k, contradicting hexp!
  have hhigher : hasHigherStep d k := by
    by_cases hh : hasHigherStep d k
    · exact hh
    · have ⟨hnum, hden⟩ := no_higher_step_num_den d k hh
      rw [hnum, hden, Nat.one_mul, Nat.one_mul] at hFLe
      have hle : 2 ^ F.a ≤ 3 ^ F.m := Nat.le_of_mul_le_mul_right hFLe hk
      omega
  have hstrict := hFLt hhigher
  have hprod : 2 ^ F.a * cycleDen d k < 3 ^ F.m * cycleNum d k := by
    apply Nat.lt_of_mul_lt_mul_right (a := k)
    have eL : 2 ^ F.a * cycleDen d k * k = cycleDen d k * 2 ^ F.a * k := by ac_rfl
    have eR : 3 ^ F.m * cycleNum d k * k = cycleNum d k * 3 ^ F.m * k := by ac_rfl
    rw [eL, eR]
    exact hstrict
  exact ⟨hhigher, F, hFA, hFm, hFDom, hFEv, hexp, hneg, hprod⟩

/-- **Corollary (Single-`Lₙ` Cycle Baker Bound)**:
    If a `d`-floor cycle has exactly one higher-layer step (of depth `n ≥ 2`) and
    arbitrarily many `L₁` steps (so `cycleNum d k = 2^(n - 1)` and `cycleDen d k = 2^(n - 1) - 1`),
    then `3^F.m < 2^F.a` and `2^(n - 1) * (2^F.a - 3^F.m) < 2^F.a`. -/
theorem single_Ln_cycle_baker_bound {d k n : Nat} (hd : d ≥ 1) (hk : k > 0) (hn : n ≥ 2)
    (hcyc : iter forwardK d k = k)
    (hnum : cycleNum d k = 2 ^ (n - 1))
    (hden : cycleDen d k = 2 ^ (n - 1) - 1) :
    ∃ F : ReverseMap, Achievable F ∧
      3 ^ F.m < 2 ^ F.a ∧
      2 ^ (n - 1) * (2 ^ F.a - 3 ^ F.m) < 2 ^ F.a := by
  rcases dfloor_cycle_product_bound hd hk hcyc with ⟨_, F, hFA, _, _, _, hexp, _, hprod⟩
  rw [hnum, hden] at hprod
  have h2ge : 2 ^ (n - 1) ≥ 2 := by
    have : n - 1 = 1 + (n - 2) := by omega
    rw [this, Nat.pow_add]
    have hp : 2 ^ (n - 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
    omega
  refine ⟨F, hFA, hexp, ?_⟩
  have h1 : 2 ^ F.a * (2 ^ (n - 1) - 1) + 2 ^ F.a = 2 ^ (n - 1) * 2 ^ F.a := by
    have : 2 ^ (n - 1) - 1 + 1 = 2 ^ (n - 1) := by omega
    calc 2 ^ F.a * (2 ^ (n - 1) - 1) + 2 ^ F.a
        = 2 ^ F.a * (2 ^ (n - 1) - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 ^ (n - 1) * 2 ^ F.a := by rw [this, Nat.mul_comm]
  have h2 : 2 ^ (n - 1) * (2 ^ F.a - 3 ^ F.m) + 3 ^ F.m * 2 ^ (n - 1) = 2 ^ (n - 1) * 2 ^ F.a := by
    rw [Nat.mul_comm (3 ^ F.m) (2 ^ (n - 1)), ← Nat.mul_add]
    congr 1; omega
  omega

/-! ### 5. Theorem 36: $x_{\min}$-Tightened $d$-Floor Cycle Bound ($k$-CC Simons–de Weger) -/

/-- Exact count of higher-layer steps (`forwardSteps ≥ 2`) along `d` steps of `forwardK`. -/
def cycleHigherCount : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, k => (if forwardSteps k ≥ 2 then 1 else 0) + cycleHigherCount d (forwardK k)

/-- Every higher-layer step contributes at least `2` to `cycleM`, so `2 * h ≤ M`. -/
theorem two_mul_cycleHigherCount_le_cycleM : ∀ d k,
    2 * cycleHigherCount d k ≤ cycleM d k := by
  intro d
  induction d with
  | zero => intro k; simp [cycleHigherCount, cycleM]
  | succ d ih =>
    intro k
    simp only [cycleHigherCount, cycleM]
    have hih := ih (forwardK k)
    have hpos := forwardSteps_pos k
    split <;> omega

/-- `hasHigherStep d k ↔ 1 ≤ cycleHigherCount d k`. -/
theorem hasHigherStep_iff_higherCount_pos : ∀ d k,
    hasHigherStep d k ↔ 1 ≤ cycleHigherCount d k := by
  intro d
  induction d with
  | zero => intro k; simp [hasHigherStep, cycleHigherCount]
  | succ d ih =>
    intro k
    simp only [hasHigherStep, cycleHigherCount, ih]
    split <;> omega

/-- `xmin` lower-bounds the odd Collatz steps (`6 * k_i + 1` and `collatzOdd (6 * k_i + 1)`)
    at every step `i < d` along the `forwardK` orbit starting from `k`. -/
def OrbitOddLowerBound (xmin : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | d + 1, k =>
    xmin ≤ 6 * k + 1 ∧ xmin ≤ collatzOdd (6 * k + 1) ∧ OrbitOddLowerBound xmin d (forwardK k)

/-- For any odd `x`, `2 * collatzOdd x ≤ 3 * x + 1`. -/
theorem two_mul_collatzOdd_le {x : Nat} (hx : x % 2 = 1) :
    2 * collatzOdd x ≤ 3 * x + 1 := by
  unfold collatzOdd
  have hev : (3 * x + 1) % 2 = 0 := by omega
  have hv : val2 (3 * x + 1) ≥ 1 := val2_pos_of_even (by omega) hev
  have hpow : 2 ≤ 2 ^ val2 (3 * x + 1) := by
    have : val2 (3 * x + 1) = 1 + (val2 (3 * x + 1) - 1) := by omega
    rw [this, Nat.pow_add]
    have hp : 2 ^ (val2 (3 * x + 1) - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hspec := two_pow_val2_mul_oddPart (3 * x + 1)
  have hmul : 2 * oddPart (3 * x + 1) ≤ 2 ^ val2 (3 * x + 1) * oddPart (3 * x + 1) :=
    Nat.mul_le_mul_right _ hpow
  omega

/-- For all `n ≥ 1`, `layerPrincipal n k0 ≥ 2^n - 1` and `layerDual n k0 ≥ 2^n - 1`. -/
theorem layerRes_ge_two_pow_sub_one {n : Nat} (hn : n ≥ 1) :
    layerRes n ≥ 2 ^ n - 1 := by
  unfold layerRes
  have hpos : 2 ^ n ≥ 2 := by
    calc 2 = 2 ^ 1 := by rfl
      _    ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  split <;> omega

/-- For all `n ≥ 2`, `(2^n - 1) * 2^(n - 1) > 3^(n - 1)`. -/
theorem two_pow_sub_one_mul_gt_three_pow : ∀ n : Nat, n ≥ 2 →
    (2 ^ n - 1) * 2 ^ (n - 1) > 3 ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; decide
    · have hm2 : m ≥ 2 := by omega
      have hih := ih hm2
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m = (m - 1) + 1 := by omega
      have h2m : 2 ^ m ≥ 4 := by
        calc 4 = 2 ^ 2 := by rfl
          _    ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm2
      have h2m1 : 2 ^ (m - 1) ≥ 2 := by
        calc 2 = 2 ^ 1 := by rfl
          _    ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv => lhs; rw [hsub2, Nat.pow_succ, Nat.mul_comm]
      have hpow3 : 3 ^ m = 3 * 3 ^ (m - 1) := by
        conv => lhs; rw [hsub2, Nat.pow_succ, Nat.mul_comm]
      rw [hsub1, hpow_m1, hpow_m, hpow3]
      have hstep : (2 * (2 * 2 ^ (m - 1)) - 1) * (2 * 2 ^ (m - 1)) ≥
          4 * ((2 * 2 ^ (m - 1) - 1) * 2 ^ (m - 1)) := by
        have h4eq : 2 * (2 * 2 ^ (m - 1)) = 4 * 2 ^ (m - 1) := by omega
        have heq1 : (2 * (2 * 2 ^ (m - 1)) - 1) * (2 * 2 ^ (m - 1)) =
            2 * ((4 * 2 ^ (m - 1) - 1) * 2 ^ (m - 1)) := by
          rw [h4eq]; ac_rfl
        have heq2 : 4 * ((2 * 2 ^ (m - 1) - 1) * 2 ^ (m - 1)) =
            2 * ((4 * 2 ^ (m - 1) - 2) * 2 ^ (m - 1)) := by
          have h2sub : 2 * (2 * 2 ^ (m - 1) - 1) = 4 * 2 ^ (m - 1) - 2 := by omega
          have h4_22 : (4 : Nat) = 2 * 2 := rfl
          calc 4 * ((2 * 2 ^ (m - 1) - 1) * 2 ^ (m - 1))
              = (2 * 2) * ((2 * 2 ^ (m - 1) - 1) * 2 ^ (m - 1)) := by rw [h4_22]
            _ = 2 * (2 * (2 * 2 ^ (m - 1) - 1) * 2 ^ (m - 1)) := by ac_rfl
            _ = 2 * ((4 * 2 ^ (m - 1) - 2) * 2 ^ (m - 1)) := by rw [h2sub]
        rw [heq1, heq2]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
      rw [hpow_m] at hih
      omega

/-- **Sharp `x_min` Primitive Step Bound (`xmin + 2`)**:
    For any `k' ≥ 1` with `n = forwardSteps k' ≥ 2`, `k = forwardK k'`, and
    `xmin ≤ 6 * k' + 1`, `xmin ≤ collatzOdd (6 * k' + 1)`:
    `xmin * (2^a * k) < (xmin + 2) * (3^n * k')`. -/
theorem forwardK_one_step_xmin_bound {k' xmin : Nat} (hk' : k' ≥ 1)
    (hge1 : xmin ≤ 6 * k' + 1) (hge2 : xmin ≤ collatzOdd (6 * k' + 1)) :
    ∃ p : ReverseMap, Achievable p ∧
      p.m = forwardSteps k' ∧
      p.InDomain ((forwardK k' : Nat) : Int) ∧
      p.eval ((forwardK k' : Nat) : Int) = (k' : Int) ∧
      (if forwardSteps k' ≥ 2 then xmin else 1) * (2 ^ p.a * forwardK k') ≤
        (if forwardSteps k' ≥ 2 then xmin + 2 else 1) * (3 ^ p.m * k') ∧
      (forwardSteps k' ≥ 2 →
        xmin * (2 ^ p.a * forwardK k') < (xmin + 2) * (3 ^ p.m * k')) := by
  have hpos := forwardSteps_pos k'
  by_cases hs1 : forwardSteps k' = 1
  · rcases forwardK_one_step_drop k' with ⟨p, hpA, hpm, hpDom, hpEv, hpLe, _⟩
    have hnot : ¬ (forwardSteps k' ≥ 2) := by omega
    simp only [stepDen, stepNum, hs1, ↓reduceIte, Nat.one_mul] at hpLe
    refine ⟨p, hpA, hpm, hpDom, hpEv, ?_, fun h => absurd h hnot⟩
    simp only [hnot, ↓reduceIte, Nat.one_mul]
    exact hpLe
  · have hn2 : forwardSteps k' ≥ 2 := by omega
    have hspec := decodeLayer_spec (x := 6 * k' + 1) (by omega)
    let n := forwardSteps k'
    let k0 := (decodeLayer (6 * k' + 1)).2.1
    let i := (decodeLayer (6 * k' + 1)).2.2
    let t := i / 2
    let d := i % 2
    have hd : d ≤ 1 := by omega
    have hi : 2 * t + d = i := by omega
    have hnode : 6 * k' + 1 = layerNode n k0 (2 * t + d) := by
      have : (decodeLayer (6 * k' + 1)).1 = n := rfl
      rw [← this, hi]; exact hspec.2.symm
    have hlin : ((3 ^ n : Nat) : Int) * (k' : Int) =
        ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * ((forwardK k' : Nat) : Int) +
        (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)) := by
      have h := (Ln_node_iff_linear hn2 k0 k' t d hd).mp hnode
      exact h
    -- Express 6*k' + 1 = iter f4 t x0 where x0 is principal or dual of L_n(k0), with x0 ≥ 2^n - 1
    have hx0_exists : ∃ x0 : Nat, x0 % 2 = 1 ∧ x0 ≥ 2 ^ n - 1 ∧ 6 * k' + 1 = iter f4 t x0 := by
      have hres := layerRes_ge_two_pow_sub_one (n := n) (by omega)
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with hd0 | hd1
      · refine ⟨layerPrincipal n k0, layerPrincipal_odd (by omega) k0, ?_, ?_⟩
        · unfold layerPrincipal; omega
        · rw [hnode, hd0, Nat.add_zero, layerNode_even]
      · refine ⟨layerDual n k0, by unfold layerDual; omega, ?_, ?_⟩
        · unfold layerDual layerPrincipal; omega
        · rw [hnode, hd1, layerNode_odd]
    rcases hx0_exists with ⟨x0, hx0_odd, hx0_ge, hx0_eq⟩
    have h2a : 2 ^ (n + 1 + d + 2 * t) = 2 ^ (n + 1 + d) * 4 ^ t := by
      have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    have h3n : 3 ^ n = 9 * 3 ^ (n - 2) := by
      have : n = 2 + (n - 2) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    have h3p : 0 < 3 ^ (n - 2) := Nat.pow_pos (by decide : 0 < 3)
    have hstrict : xmin * (2 ^ (n + 1 + d + 2 * t) * forwardK k') <
        (xmin + 2) * (3 ^ n * k') := by
      by_cases ht0 : t = 0
      · -- Case t = 0: 6*k' + 1 = x0 ≥ 2^n - 1, and
        -- 2^a * k = 3^n * k' + 3^(n-1) - 2^(n-1+d).
        -- Since xmin ≤ 6*k' + 1 and (6*k' + 1) * 2^(n-1+d) ≥ (2^n - 1) * 2^(n-1) > 3^(n-1),
        -- we get xmin * (2^a * k) < (xmin + 2) * (3^n * k').
        have hx0_6k : 6 * k' + 1 = x0 := by simpa [ht0, iter] using hx0_eq
        have h6k_ge : 6 * k' + 1 ≥ 2 ^ n - 1 := by omega
        have h2nd_ge : 2 ^ (n - 1 + d) ≥ 2 ^ (n - 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hgt3 : (6 * k' + 1) * 2 ^ (n - 1 + d) > 3 ^ (n - 1) := by
          have h1 := two_pow_sub_one_mul_gt_three_pow n hn2
          have h2 : (2 ^ n - 1) * 2 ^ (n - 1) ≤ (6 * k' + 1) * 2 ^ (n - 1 + d) :=
            Nat.mul_le_mul h6k_ge h2nd_ge
          omega
        have h3nm1 : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
          have : n - 1 = 1 + (n - 2) := by omega
          conv => lhs; rw [this, Nat.pow_add]
        have hlin0 : 2 ^ (n + 1 + d + 2 * t) * forwardK k' + 2 ^ (n - 1 + d) =
            3 ^ n * k' + 3 ^ (n - 1) := by
          rw [h2a, h3nm1]
          have hI : ((2 ^ (n + 1 + d) * 4 ^ t * forwardK k' + 2 ^ (n - 1 + d) : Nat) : Int) =
              ((3 ^ n * k' + 3 * 3 ^ (n - 2) : Nat) : Int) := by
            simp only [ht0, Nat.pow_zero, Nat.mul_one] at hlin ⊢
            rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul (2 ^ (n + 1 + d)) (forwardK k'),
                Int.natCast_mul (3 ^ n) k', Int.natCast_mul 3 (3 ^ (n - 2))]
            omega
          exact Int.ofNat.inj hI
        -- Multiply hlin0 by xmin:
        -- xmin * (2^a * k) + xmin * 2^(n-1+d) = xmin * (3^n * k') + xmin * 3^(n-1)
        -- Need: xmin * 3^(n-1) < 2 * (3^n * k') + xmin * 2^(n-1+d)
        -- If 3^(n-1) ≤ 2^(n-1+d), trivial since 2 * (3^n * k') > 0.
        -- If 3^(n-1) > 2^(n-1+d), since xmin ≤ 6*k' + 1:
        --   xmin * (3^(n-1) - 2^(n-1+d)) ≤ (6*k' + 1) * (3^(n-1) - 2^(n-1+d))
        --                                = 6*k' * 3^(n-1) + 3^(n-1) - (6*k' + 1) * 2^(n-1+d)
        --                                < 6*k' * 3^(n-1) = 2 * (3^n * k').
        have h2mul : 2 * (3 ^ n * k') = 6 * k' * 3 ^ (n - 1) := by
          rw [h3n, h3nm1]
          calc 2 * (9 * 3 ^ (n - 2) * k')
              = (2 * 9) * (k' * 3 ^ (n - 2)) := by ac_rfl
            _ = (6 * 3) * (k' * 3 ^ (n - 2)) := rfl
            _ = 6 * k' * (3 * 3 ^ (n - 2)) := by ac_rfl
        have hdiff : xmin * 3 ^ (n - 1) < 2 * (3 ^ n * k') + xmin * 2 ^ (n - 1 + d) := by
          by_cases hle : 3 ^ (n - 1) ≤ 2 ^ (n - 1 + d)
          · have h1 : xmin * 3 ^ (n - 1) ≤ xmin * 2 ^ (n - 1 + d) := Nat.mul_le_mul_left _ hle
            have h2 : 0 < 2 * (3 ^ n * k') :=
              Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (by omega))
            omega
          · have hlt : 2 ^ (n - 1 + d) < 3 ^ (n - 1) := by omega
            have h1 : xmin * (3 ^ (n - 1) - 2 ^ (n - 1 + d)) ≤
                (6 * k' + 1) * (3 ^ (n - 1) - 2 ^ (n - 1 + d)) :=
              Nat.mul_le_mul_right _ hge1
            rw [Nat.mul_sub, Nat.mul_sub, Nat.add_mul, Nat.one_mul] at h1
            have hle_sub : (6 * k' + 1) * 2 ^ (n - 1 + d) ≤ 6 * k' * 3 ^ (n - 1) + 3 ^ (n - 1) := by
              have h := Nat.mul_le_mul_left (6 * k' + 1) (Nat.le_of_lt hlt)
              rw [Nat.add_mul (6 * k') 1 (3 ^ (n - 1)), Nat.one_mul] at h
              exact h
            have hle_xmin : xmin * 2 ^ (n - 1 + d) ≤ xmin * 3 ^ (n - 1) :=
              Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
            rw [h2mul]
            omega
        have hmul_eq : xmin * (2 ^ (n + 1 + d + 2 * t) * forwardK k') + xmin * 2 ^ (n - 1 + d) =
            xmin * (3 ^ n * k') + xmin * 3 ^ (n - 1) := by
          rw [← Nat.mul_add, ← Nat.mul_add, hlin0]
        rw [Nat.add_mul]
        omega
      · -- Case t ≥ 1: 4^t ≥ 4, and 4^t * xmin ≤ 9*k' + 2.
        -- Thus 2 * (xmin * (4^t + 2)) = 2 * (4^t * xmin) + 4 * xmin
        --   ≤ 2 * (9*k' + 2) + (9*k' + 2) = 27*k' + 6 < 36*k' (for all k' ≥ 1).
        -- Hence xmin * (4^t + 2) < 18 * k', giving xmin * 3^(n-2) * (4^t + 2) < 2 * (3^n * k').
        have ht1 : t ≥ 1 := by omega
        have h4t_ge4 : 4 ^ t ≥ 4 := by
          calc 4 = 4 ^ 1 := by rfl
            _    ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) ht1
        have h4t_xmin : 4 ^ t * xmin ≤ 9 * k' + 2 := by
          have hcol : collatzOdd (6 * k' + 1) = collatzOdd x0 := by
            rw [hx0_eq, collatzOdd_iter_f4]
          have hle_half : 2 * xmin ≤ 3 * x0 + 1 := by
            have h1 := two_mul_collatzOdd_le hx0_odd
            omega
          have h3f4 : 18 * k' + 4 = 4 ^ t * (3 * x0 + 1) := by
            have h := three_mul_iter_f4_add_one t x0
            rw [← hx0_eq] at h
            omega
          have hmul : 4 ^ t * (2 * xmin) ≤ 4 ^ t * (3 * x0 + 1) := Nat.mul_le_mul_left _ hle_half
          have e1 : 4 ^ t * (2 * xmin) = 2 * (4 ^ t * xmin) := by ac_rfl
          omega
        have h4xmin : 4 * xmin ≤ 4 ^ t * xmin := Nat.mul_le_mul_right xmin h4t_ge4
        have h18 : xmin * (4 ^ t + 2) < 18 * k' := by
          have e1 : xmin * (4 ^ t + 2) = 4 ^ t * xmin + 2 * xmin := by
            rw [Nat.mul_add, Nat.mul_comm xmin (4 ^ t), Nat.mul_comm xmin 2]
          omega
        have hmul2 : xmin * (3 ^ (n - 2) * (4 ^ t + 2)) < 2 * (3 ^ n * k') := by
          have h1 := Nat.mul_lt_mul_of_pos_left h18 h3p
          have eL : 3 ^ (n - 2) * (xmin * (4 ^ t + 2)) = xmin * (3 ^ (n - 2) * (4 ^ t + 2)) := by ac_rfl
          have eR : 3 ^ (n - 2) * (18 * k') = 2 * (9 * 3 ^ (n - 2) * k') := by
            have : 18 = 2 * 9 := rfl; rw [this]; ac_rfl
          rw [h3n, ← eL, ← eR]; exact h1
        have h2ak_lt : 2 ^ (n + 1 + d + 2 * t) * forwardK k' ≤
            3 ^ n * k' + 3 ^ (n - 2) * (4 ^ t + 2) := by
          rw [h2a]
          have h2nd_nonneg : (0 : Int) ≤ ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) := Int.natCast_nonneg _
          have hI : ((2 ^ (n + 1 + d) * 4 ^ t * forwardK k' : Nat) : Int) ≤
              ((3 ^ n * k' + 3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) := by
            rw [Int.natCast_add, Int.natCast_mul (2 ^ (n + 1 + d) * 4 ^ t) (forwardK k'),
                Int.natCast_mul (3 ^ n) k']
            omega
          exact Int.ofNat_le.mp hI
        calc xmin * (2 ^ (n + 1 + d + 2 * t) * forwardK k')
            ≤ xmin * (3 ^ n * k' + 3 ^ (n - 2) * (4 ^ t + 2)) := Nat.mul_le_mul_left _ h2ak_lt
          _ = xmin * (3 ^ n * k') + xmin * (3 ^ (n - 2) * (4 ^ t + 2)) := Nat.mul_add _ _ _
          _ < xmin * (3 ^ n * k') + 2 * (3 ^ n * k') := Nat.add_lt_add_left hmul2 _
          _ = (xmin + 2) * (3 ^ n * k') := (Nat.add_mul xmin 2 _).symm
    refine ⟨higherReverseMap n t d, Achievable.primLn hn2 hd, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [ReverseMap.InDomain, higherReverseMap]
      refine ⟨(k' : Int), ?_⟩
      rw [h2a]; omega
    · simp only [ReverseMap.eval, higherReverseMap]
      rw [h2a]
      have h3ne : ((3 ^ n : Nat) : Int) ≠ 0 := by
        have : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)
        omega
      have heq : ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * ((forwardK k' : Nat) : Int) +
          (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)) =
          ((3 ^ n : Nat) : Int) * (k' : Int) := hlin.symm
      rw [heq, Int.mul_ediv_cancel_left (k' : Int) h3ne]
    · simp only [hn2, ↓reduceIte, higherReverseMap]
      exact Nat.le_of_lt hstrict
    · intro _
      simp only [higherReverseMap]
      exact hstrict

/-- Multi-step `x_min` chain bound along `d ≥ 1` steps of `forwardK`. -/
theorem forwardK_chain_xmin (xmin : Nat) (hxmin : xmin ≥ 1) (d : Nat) (hd : d ≥ 1) :
    ∀ k : Nat, 0 < iter forwardK d k → OrbitOddLowerBound xmin d k →
      ∃ F : ReverseMap, Achievable F ∧
        F.m = cycleM d k ∧
        F.InDomain ((iter forwardK d k : Nat) : Int) ∧
        F.eval ((iter forwardK d k : Nat) : Int) = (k : Int) ∧
        xmin ^ cycleHigherCount d k * 2 ^ F.a * iter forwardK d k ≤
          (xmin + 2) ^ cycleHigherCount d k * 3 ^ F.m * k ∧
        (hasHigherStep d k →
          xmin ^ cycleHigherCount d k * 2 ^ F.a * iter forwardK d k <
            (xmin + 2) ^ cycleHigherCount d k * 3 ^ F.m * k) := by
  induction d with
  | zero => omega
  | succ d ih =>
    intro k hpos hlb
    have hk_pos : k ≥ 1 := by
      by_cases hk0 : k = 0
      · rw [hk0, iter_forwardK_zero] at hpos; omega
      · omega
    rcases hlb with ⟨hge1, hge2, hlb_rest⟩
    rcases forwardK_one_step_xmin_bound hk_pos hge1 hge2 with
      ⟨p, hpA, hpm, hpDom, hpEv, hpLe, hpLt⟩
    cases d with
    | zero =>
      refine ⟨p, hpA, by simp [cycleM, hpm], by simpa [iter] using hpDom,
        by simpa [iter] using hpEv, ?_, ?_⟩
      · simp only [cycleHigherCount, iter, Nat.add_zero]
        by_cases hh : forwardSteps k ≥ 2
        · simp only [hh, ↓reduceIte, Nat.pow_one] at hpLe ⊢
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact hpLe
        · simp only [hh, ↓reduceIte, Nat.pow_zero, Nat.one_mul] at hpLe ⊢
          exact hpLe
      · intro hh
        simp only [hasHigherStep, or_false] at hh
        simp only [cycleHigherCount, iter, Nat.add_zero, hh, ↓reduceIte, Nat.pow_one]
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact hpLt hh
    | succ d' =>
      have hfk_pos : 0 < forwardK k := forwardK_pos_of_iter_pos hpos
      have hiter_eq : iter forwardK (d' + 1 + 1) k = iter forwardK (d' + 1) (forwardK k) :=
        iter_succ forwardK (d' + 1) k
      have hpos' : 0 < iter forwardK (d' + 1) (forwardK k) := by rw [← hiter_eq]; exact hpos
      rcases ih (by omega) (forwardK k) hpos' hlb_rest with ⟨F, hFA, hFm, hFDom, hFEv, hFLe, hFLt⟩
      refine ⟨p.compose F, Achievable.comp hpA hFA, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ReverseMap.compose, cycleM, hpm, hFm]; omega
      · rw [hiter_eq, ReverseMap.compose_inDomain_iff]
        exact ⟨hFDom, by rw [hFEv]; exact hpDom⟩
      · have hdom : (p.compose F).InDomain ((iter forwardK (d' + 1 + 1) k : Nat) : Int) := by
          rw [hiter_eq, ReverseMap.compose_inDomain_iff]
          exact ⟨hFDom, by rw [hFEv]; exact hpDom⟩
        rw [ReverseMap.compose_eval hdom, hiter_eq, hFEv, hpEv]
      · have hprod := Nat.mul_le_mul hpLe hFLe
        refine Nat.le_of_mul_le_mul_left ?_ hfk_pos
        have hhc : cycleHigherCount (d' + 1 + 1) k =
            (if forwardSteps k ≥ 2 then 1 else 0) + cycleHigherCount (d' + 1) (forwardK k) := rfl
        have hpow_l : xmin ^ (if forwardSteps k ≥ 2 then 1 else 0) =
            (if forwardSteps k ≥ 2 then xmin else 1) := by split <;> simp
        have hpow_r : (xmin + 2) ^ (if forwardSteps k ≥ 2 then 1 else 0) =
            (if forwardSteps k ≥ 2 then xmin + 2 else 1) := by split <;> simp
        simp only [ReverseMap.compose]
        rw [hhc, Nat.pow_add xmin, Nat.pow_add (xmin + 2), hpow_l, hpow_r, hiter_eq,
            Nat.pow_add 2 F.a p.a, Nat.pow_add 3 F.m p.m]
        have eL : forwardK k * ((if forwardSteps k ≥ 2 then xmin else 1) *
            xmin ^ cycleHigherCount (d' + 1) (forwardK k) * (2 ^ F.a * 2 ^ p.a) *
            iter forwardK (d' + 1) (forwardK k)) =
            (if forwardSteps k ≥ 2 then xmin else 1) * (2 ^ p.a * forwardK k) *
            (xmin ^ cycleHigherCount (d' + 1) (forwardK k) * 2 ^ F.a *
              iter forwardK (d' + 1) (forwardK k)) := by ac_rfl
        have eR : forwardK k * ((if forwardSteps k ≥ 2 then xmin + 2 else 1) *
            (xmin + 2) ^ cycleHigherCount (d' + 1) (forwardK k) * (3 ^ F.m * 3 ^ p.m) * k) =
            (if forwardSteps k ≥ 2 then xmin + 2 else 1) * (3 ^ p.m * k) *
            ((xmin + 2) ^ cycleHigherCount (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) := by ac_rfl
        rw [eL, eR]; exact hprod
      · intro hh
        change forwardSteps k ≥ 2 ∨ hasHigherStep (d' + 1) (forwardK k) at hh
        apply Nat.lt_of_mul_lt_mul_left (a := forwardK k)
        have hhc : cycleHigherCount (d' + 1 + 1) k =
            (if forwardSteps k ≥ 2 then 1 else 0) + cycleHigherCount (d' + 1) (forwardK k) := rfl
        have hpow_l : xmin ^ (if forwardSteps k ≥ 2 then 1 else 0) =
            (if forwardSteps k ≥ 2 then xmin else 1) := by split <;> simp
        have hpow_r : (xmin + 2) ^ (if forwardSteps k ≥ 2 then 1 else 0) =
            (if forwardSteps k ≥ 2 then xmin + 2 else 1) := by split <;> simp
        simp only [ReverseMap.compose]
        rw [hhc, Nat.pow_add xmin, Nat.pow_add (xmin + 2), hpow_l, hpow_r, hiter_eq,
            Nat.pow_add 2 F.a p.a, Nat.pow_add 3 F.m p.m]
        have eL : forwardK k * ((if forwardSteps k ≥ 2 then xmin else 1) *
            xmin ^ cycleHigherCount (d' + 1) (forwardK k) * (2 ^ F.a * 2 ^ p.a) *
            iter forwardK (d' + 1) (forwardK k)) =
            (if forwardSteps k ≥ 2 then xmin else 1) * (2 ^ p.a * forwardK k) *
            (xmin ^ cycleHigherCount (d' + 1) (forwardK k) * 2 ^ F.a *
              iter forwardK (d' + 1) (forwardK k)) := by ac_rfl
        have eR : forwardK k * ((if forwardSteps k ≥ 2 then xmin + 2 else 1) *
            (xmin + 2) ^ cycleHigherCount (d' + 1) (forwardK k) * (3 ^ F.m * 3 ^ p.m) * k) =
            (if forwardSteps k ≥ 2 then xmin + 2 else 1) * (3 ^ p.m * k) *
            ((xmin + 2) ^ cycleHigherCount (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) := by ac_rfl
        rw [eL, eR]
        rcases hh with hh1 | hh2
        · have hlt1 : (if forwardSteps k ≥ 2 then xmin else 1) * (2 ^ p.a * forwardK k) <
              (if forwardSteps k ≥ 2 then xmin + 2 else 1) * (3 ^ p.m * k) := by
            simp only [hh1, ↓reduceIte]; exact hpLt hh1
          have hposR : 0 < (xmin + 2) ^ cycleHigherCount (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k :=
            Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide : 0 < 3))) hfk_pos
          calc (if forwardSteps k ≥ 2 then xmin else 1) * (2 ^ p.a * forwardK k) *
                (xmin ^ cycleHigherCount (d' + 1) (forwardK k) * 2 ^ F.a *
                  iter forwardK (d' + 1) (forwardK k))
              ≤ (if forwardSteps k ≥ 2 then xmin else 1) * (2 ^ p.a * forwardK k) *
                ((xmin + 2) ^ cycleHigherCount (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) :=
                Nat.mul_le_mul_left _ hFLe
            _ < (if forwardSteps k ≥ 2 then xmin + 2 else 1) * (3 ^ p.m * k) *
                ((xmin + 2) ^ cycleHigherCount (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) :=
                Nat.mul_lt_mul_of_pos_right hlt1 hposR
        · have hlt2 := hFLt hh2
          have hposL : 0 < (if forwardSteps k ≥ 2 then xmin + 2 else 1) * (3 ^ p.m * k) := by
            have h1 : 0 < (if forwardSteps k ≥ 2 then xmin + 2 else 1) := by split <;> omega
            exact Nat.mul_pos h1 (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (by omega))
          calc (if forwardSteps k ≥ 2 then xmin else 1) * (2 ^ p.a * forwardK k) *
                (xmin ^ cycleHigherCount (d' + 1) (forwardK k) * 2 ^ F.a *
                  iter forwardK (d' + 1) (forwardK k))
              ≤ (if forwardSteps k ≥ 2 then xmin + 2 else 1) * (3 ^ p.m * k) *
                (xmin ^ cycleHigherCount (d' + 1) (forwardK k) * 2 ^ F.a *
                  iter forwardK (d' + 1) (forwardK k)) :=
                Nat.mul_le_mul_right _ hpLe
            _ < (if forwardSteps k ≥ 2 then xmin + 2 else 1) * (3 ^ p.m * k) *
                ((xmin + 2) ^ cycleHigherCount (d' + 1) (forwardK k) * 3 ^ F.m * forwardK k) :=
                Nat.mul_lt_mul_of_pos_left hlt2 hposL

/-- **Theorem 36 ($x_{\min}$-Tightened $d$-Floor Cycle Bound / $k$-CC Simons–de Weger)**:
    For every non-trivial `d`-floor cycle (`k > 0`, `d ≥ 1`, `iter forwardK d k = k`)
    whose odd Collatz steps are all `≥ xmin ≥ 1`, let `h = cycleHigherCount d k` be the
    number of higher-layer (`L₂+`) steps. Then `1 ≤ h`, `2 * h ≤ F.m`, and:
    `3^F.m < 2^F.a ∧ 2^F.a * xmin^h < 3^F.m * (xmin + 2)^h`. -/
theorem dfloor_cycle_xmin_bound {d k xmin : Nat} (hd : d ≥ 1) (hk : k > 0) (hxmin : xmin ≥ 1)
    (hcyc : iter forwardK d k = k) (hlb : OrbitOddLowerBound xmin d k) :
    ∃ F : ReverseMap, Achievable F ∧
      F.m = cycleM d k ∧
      1 ≤ cycleHigherCount d k ∧
      2 * cycleHigherCount d k ≤ F.m ∧
      3 ^ F.m < 2 ^ F.a ∧
      F.h < 0 ∧
      2 ^ F.a * xmin ^ cycleHigherCount d k < 3 ^ F.m * (xmin + 2) ^ cycleHigherCount d k := by
  have hpos : 0 < iter forwardK d k := by rw [hcyc]; exact hk
  rcases forwardK_chain_xmin xmin hxmin d hd k hpos hlb with
    ⟨F, hFA, hFm, hFDom, hFEv, _, hFLt⟩
  rw [hcyc] at hFDom hFEv hFLt
  have hbar := achievable_satisfiesBarrier hFA
  have hfix_lin : ((2 ^ F.a : Nat) : Int) * (k : Int) + F.h = ((3 ^ F.m : Nat) : Int) * (k : Int) := by
    have h := ReverseMap.eval_mul_eq hFDom
    rw [hFEv] at h
    exact h.symm
  have ⟨hexp, hneg_fn⟩ := ReverseMap.cycle_must_be_expanding hbar (Int.natCast_nonneg k) hfix_lin
  have hneg : F.h < 0 := hneg_fn (by omega)
  have hhigher : hasHigherStep d k := (dfloor_cycle_product_bound hd hk hcyc).1
  have hh1 : 1 ≤ cycleHigherCount d k := (hasHigherStep_iff_higherCount_pos d k).mp hhigher
  have h2h : 2 * cycleHigherCount d k ≤ F.m := by
    rw [hFm]; exact two_mul_cycleHigherCount_le_cycleM d k
  have hstrict := hFLt hhigher
  have hprod : 2 ^ F.a * xmin ^ cycleHigherCount d k < 3 ^ F.m * (xmin + 2) ^ cycleHigherCount d k := by
    apply Nat.lt_of_mul_lt_mul_right (a := k)
    have eL : 2 ^ F.a * xmin ^ cycleHigherCount d k * k =
        xmin ^ cycleHigherCount d k * 2 ^ F.a * k := by ac_rfl
    have eR : 3 ^ F.m * (xmin + 2) ^ cycleHigherCount d k * k =
        (xmin + 2) ^ cycleHigherCount d k * 3 ^ F.m * k := by ac_rfl
    rw [eL, eR]; exact hstrict
  exact ⟨F, hFA, hFm, hh1, h2h, hexp, hneg, hprod⟩

/-! ### 6. $L_1$-Contraction & Theorem 38 (Generalized Steiner: No $h = 1$ Cycles) -/

/-- One-step `k`-contraction (`L₁`) and `k`-growth (`Lₙ`, `n ≥ 2`):
    - Every `L₁` step contracts `k`: `4 * forwardK k' ≤ 3 * k'`.
    - Every `Lₙ` step (`n ≥ 2`, `k' ≥ 1`) satisfies `2^(n - 1) * forwardK k' < 3^(n - 1) * k'`. -/
theorem forwardK_one_step_L1_le {k' : Nat} (hs1 : forwardSteps k' = 1) :
    4 * forwardK k' ≤ 3 * k' := by
  rcases (L1_reverse_complete (forwardK k') k').mp ⟨hs1, rfl⟩ with ⟨j, hj⟩
  have hpow : 4 ≤ 2 ^ (j + 2) := by
    calc 4 = 2 ^ 2 := by rfl
      _    ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hmul : 4 * forwardK k' ≤ 2 ^ (j + 2) * forwardK k' := Nat.mul_le_mul_right _ hpow
  omega

theorem forwardK_one_step_Ln_lt {k' : Nat} (hn2 : forwardSteps k' ≥ 2) (hk' : k' ≥ 1) :
    2 ^ (forwardSteps k' - 1) * forwardK k' < 3 ^ (forwardSteps k' - 1) * k' := by
  rcases (Ln_reverse_complete hn2 (forwardK k') k').mp ⟨rfl, rfl⟩ with ⟨t, d, hd, hlin⟩
  let n := forwardSteps k'
  change ((3 ^ n : Nat) : Int) * (k' : Int) =
    ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * ((forwardK k' : Nat) : Int) +
    (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)) at hlin
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h2d : 2 ^ d ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
  have h2nd_pos : 0 < 2 ^ (n - 1 + d) * 4 ^ t :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) h4t
  have h3p : 0 < 3 ^ (n - 2) := Nat.pow_pos (by decide : 0 < 3)
  have h3n : 3 ^ n = 9 * 3 ^ (n - 2) := by
    have : n = 2 + (n - 2) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have h3nm1 : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
    have : n - 1 = 1 + (n - 2) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have h2split : 2 ^ (n + 1 + d) = 4 * 2 ^ d * 2 ^ (n - 1) := by
    have : n + 1 + d = (2 + d) + (n - 1) := by omega
    rw [this, Nat.pow_add, Nat.pow_add]
  have hlt1 : 2 ^ (n + 1 + d) * 4 ^ t * forwardK k' < 3 ^ n * k' + 3 ^ (n - 2) * (4 ^ t + 2) := by
    have hI : ((2 ^ (n + 1 + d) * 4 ^ t * forwardK k' : Nat) : Int) <
        ((3 ^ n * k' + 3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_mul (2 ^ (n + 1 + d) * 4 ^ t) (forwardK k'),
          Int.natCast_mul (3 ^ n) k']
      omega
    exact Int.ofNat_lt.mp hI
  -- Lower-bound LHS by (4 * 4^t) * (2^(n-1) * forwardK k')
  have hleL : (4 * 4 ^ t) * (2 ^ (n - 1) * forwardK k') ≤ 2 ^ (n + 1 + d) * 4 ^ t * forwardK k' := by
    rw [h2split]
    have h1 : 4 * 4 ^ t ≤ 4 * 2 ^ d * 4 ^ t := by
      have : 4 * 2 ^ d * 4 ^ t = (4 * 4 ^ t) * 2 ^ d := by ac_rfl
      rw [this]; exact Nat.le_mul_of_pos_right _ h2d
    have eL : (4 * 4 ^ t) * (2 ^ (n - 1) * forwardK k') = (4 * 4 ^ t) * (2 ^ (n - 1) * forwardK k') := rfl
    have eR : 4 * 2 ^ d * 2 ^ (n - 1) * 4 ^ t * forwardK k' =
        (4 * 2 ^ d * 4 ^ t) * (2 ^ (n - 1) * forwardK k') := by ac_rfl
    rw [eR]
    exact Nat.mul_le_mul_right _ h1
  -- Upper-bound RHS by (4 * 4^t) * (3^(n-1) * k')
  have hcore : 9 * k' + (4 ^ t + 2) ≤ 12 * 4 ^ t * k' := by
    have h1 : 4 ^ t ≤ 4 ^ t * k' := Nat.le_mul_of_pos_right _ hk'
    have h2 : 11 * k' ≤ 11 * (4 ^ t * k') := by
      have : k' ≤ 4 ^ t * k' := by
        rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ h4t
      omega
    have e : 12 * 4 ^ t * k' = 11 * (4 ^ t * k') + 4 ^ t * k' := by
      rw [Nat.mul_assoc]; omega
    omega
  have hleR : 3 ^ n * k' + 3 ^ (n - 2) * (4 ^ t + 2) ≤ (4 * 4 ^ t) * (3 ^ (n - 1) * k') := by
    rw [h3n, h3nm1]
    have hmul := Nat.mul_le_mul_left (3 ^ (n - 2)) hcore
    have e1 : 3 ^ (n - 2) * (9 * k' + (4 ^ t + 2)) =
        9 * 3 ^ (n - 2) * k' + 3 ^ (n - 2) * (4 ^ t + 2) := by
      rw [Nat.mul_add]; congr 1; ac_rfl
    have e2 : 3 ^ (n - 2) * (12 * 4 ^ t * k') = (4 * 4 ^ t) * (3 * 3 ^ (n - 2) * k') := by
      calc 3 ^ (n - 2) * (12 * 4 ^ t * k')
          = 12 * (4 ^ t * 3 ^ (n - 2) * k') := by ac_rfl
        _ = (4 * 3) * (4 ^ t * 3 ^ (n - 2) * k') := rfl
        _ = (4 * 4 ^ t) * (3 * 3 ^ (n - 2) * k') := by ac_rfl
    rw [e1, e2] at hmul
    exact hmul
  have hcomb : (4 * 4 ^ t) * (2 ^ (n - 1) * forwardK k') < (4 * 4 ^ t) * (3 ^ (n - 1) * k') := by
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- Number of `L₁` steps (`forwardSteps = 1`) along `d` steps of `forwardK`. -/
def cycleL1Count : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, k => (if forwardSteps k = 1 then 1 else 0) + cycleL1Count d (forwardK k)

/-- Sum of depths `n` over higher-layer steps (`forwardSteps ≥ 2`) along `d` steps. -/
def cycleHigherDepthSum : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, k => (if forwardSteps k ≥ 2 then forwardSteps k else 0) + cycleHigherDepthSum d (forwardK k)

theorem cycleL1Count_add_higherDepthSum : ∀ d k,
    cycleL1Count d k + cycleHigherDepthSum d k = cycleM d k := by
  intro d
  induction d with
  | zero => intro k; simp [cycleL1Count, cycleHigherDepthSum, cycleM]
  | succ d ih =>
    intro k
    simp only [cycleL1Count, cycleHigherDepthSum, cycleM]
    have hih := ih (forwardK k)
    have hpos := forwardSteps_pos k
    by_cases hs1 : forwardSteps k = 1
    · simp only [hs1, show ¬ (1 ≥ 2) by decide, ↓reduceIte]; omega
    · have hge : forwardSteps k ≥ 2 := by omega
      simp only [hs1, hge, ↓reduceIte]; omega

theorem two_mul_higherCount_le_higherDepthSum : ∀ d k,
    2 * cycleHigherCount d k ≤ cycleHigherDepthSum d k := by
  intro d
  induction d with
  | zero => intro k; simp [cycleHigherCount, cycleHigherDepthSum]
  | succ d ih =>
    intro k
    simp only [cycleHigherCount, cycleHigherDepthSum]
    have hih := ih (forwardK k)
    split <;> omega

theorem forwardK_chain_contraction (d : Nat) (hd : d ≥ 1) :
    ∀ k : Nat, 0 < iter forwardK d k →
      2 ^ (2 * cycleL1Count d k + (cycleHigherDepthSum d k - cycleHigherCount d k)) *
        iter forwardK d k ≤
        3 ^ (cycleM d k - cycleHigherCount d k) * k ∧
      (hasHigherStep d k →
        2 ^ (2 * cycleL1Count d k + (cycleHigherDepthSum d k - cycleHigherCount d k)) *
          iter forwardK d k <
          3 ^ (cycleM d k - cycleHigherCount d k) * k) := by
  induction d with
  | zero => omega
  | succ d ih =>
    intro k hpos
    have hk_pos : k ≥ 1 := by
      by_cases hk0 : k = 0
      · rw [hk0, iter_forwardK_zero] at hpos; omega
      · omega
    have hsteps_pos := forwardSteps_pos k
    cases d with
    | zero =>
      simp only [cycleL1Count, cycleHigherDepthSum, cycleHigherCount, cycleM, iter, Nat.add_zero]
      by_cases hs1 : forwardSteps k = 1
      · simp only [hs1, show ¬ (1 ≥ 2) by decide, ↓reduceIte, hasHigherStep, or_false]
        exact ⟨forwardK_one_step_L1_le hs1, fun h => absurd h (by decide)⟩
      · have hn2 : forwardSteps k ≥ 2 := by omega
        simp only [hs1, hn2, ↓reduceIte, hasHigherStep, or_false, Nat.mul_zero, Nat.zero_add]
        have hlt := forwardK_one_step_Ln_lt hn2 hk_pos
        exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩
    | succ d' =>
      have hfk_pos : 0 < forwardK k := forwardK_pos_of_iter_pos hpos
      have hiter_eq : iter forwardK (d' + 1 + 1) k = iter forwardK (d' + 1) (forwardK k) :=
        iter_succ forwardK (d' + 1) k
      have hpos' : 0 < iter forwardK (d' + 1) (forwardK k) := by rw [← hiter_eq]; exact hpos
      rcases ih (by omega) (forwardK k) hpos' with ⟨hFLe, hFLt⟩
      have h2hc_le := two_mul_higherCount_le_higherDepthSum (d' + 1) (forwardK k)
      have hM_eq := cycleL1Count_add_higherDepthSum (d' + 1) (forwardK k)
      by_cases hs1 : forwardSteps k = 1
      · have hnot : ¬ (forwardSteps k ≥ 2) := by omega
        have h1 := forwardK_one_step_L1_le hs1
        have hL_exp : 2 * cycleL1Count (d' + 1 + 1) k +
            (cycleHigherDepthSum (d' + 1 + 1) k - cycleHigherCount (d' + 1 + 1) k) =
            2 + (2 * cycleL1Count (d' + 1) (forwardK k) +
              (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) := by
          simp only [cycleL1Count, cycleHigherDepthSum, cycleHigherCount, hs1, show ¬ (1 ≥ 2) by decide, ↓reduceIte]
          omega
        have hR_exp : cycleM (d' + 1 + 1) k - cycleHigherCount (d' + 1 + 1) k =
            1 + (cycleM (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k)) := by
          change (forwardSteps k + cycleM (d' + 1) (forwardK k)) -
            ((if forwardSteps k ≥ 2 then 1 else 0) + cycleHigherCount (d' + 1) (forwardK k)) = _
          simp only [hs1, show ¬ (1 ≥ 2) by decide, ↓reduceIte]
          omega
        rw [hL_exp, hR_exp, hiter_eq, Nat.pow_add 2 2, Nat.pow_add 3 1, Nat.pow_one]
        constructor
        · apply Nat.le_of_mul_le_mul_left _ hfk_pos
          have eL : forwardK k * (2 ^ 2 * 2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
              (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
              iter forwardK (d' + 1) (forwardK k)) =
              (4 * forwardK k) * (2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
                (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
                iter forwardK (d' + 1) (forwardK k)) := by ac_rfl
          have eR : forwardK k * (3 * 3 ^ (cycleM (d' + 1) (forwardK k) -
              cycleHigherCount (d' + 1) (forwardK k)) * k) =
              (3 * k) * (3 ^ (cycleM (d' + 1) (forwardK k) -
                cycleHigherCount (d' + 1) (forwardK k)) * forwardK k) := by ac_rfl
          rw [eL, eR]
          exact Nat.mul_le_mul h1 hFLe
        · intro hh
          change forwardSteps k ≥ 2 ∨ hasHigherStep (d' + 1) (forwardK k) at hh
          have hh2 : hasHigherStep (d' + 1) (forwardK k) := by
            rcases hh with h | h
            · exact absurd h hnot
            · exact h
          apply Nat.lt_of_mul_lt_mul_left (a := forwardK k)
          have eL : forwardK k * (2 ^ 2 * 2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
              (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
              iter forwardK (d' + 1) (forwardK k)) =
              (4 * forwardK k) * (2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
                (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
                iter forwardK (d' + 1) (forwardK k)) := by ac_rfl
          have eR : forwardK k * (3 * 3 ^ (cycleM (d' + 1) (forwardK k) -
              cycleHigherCount (d' + 1) (forwardK k)) * k) =
              (3 * k) * (3 ^ (cycleM (d' + 1) (forwardK k) -
                cycleHigherCount (d' + 1) (forwardK k)) * forwardK k) := by ac_rfl
          rw [eL, eR]
          calc (4 * forwardK k) * (2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
                (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
                iter forwardK (d' + 1) (forwardK k))
              ≤ (3 * k) * (2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
                (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
                iter forwardK (d' + 1) (forwardK k)) := Nat.mul_le_mul_right _ h1
            _ < (3 * k) * (3 ^ (cycleM (d' + 1) (forwardK k) -
                cycleHigherCount (d' + 1) (forwardK k)) * forwardK k) :=
                Nat.mul_lt_mul_of_pos_left (hFLt hh2) (by omega)
      · have hn2 : forwardSteps k ≥ 2 := by omega
        have h1 := forwardK_one_step_Ln_lt hn2 hk_pos
        have hL_exp : 2 * cycleL1Count (d' + 1 + 1) k +
            (cycleHigherDepthSum (d' + 1 + 1) k - cycleHigherCount (d' + 1 + 1) k) =
            (forwardSteps k - 1) + (2 * cycleL1Count (d' + 1) (forwardK k) +
              (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) := by
          change 2 * ((if forwardSteps k = 1 then 1 else 0) + cycleL1Count (d' + 1) (forwardK k)) +
            (((if forwardSteps k ≥ 2 then forwardSteps k else 0) + cycleHigherDepthSum (d' + 1) (forwardK k)) -
              ((if forwardSteps k ≥ 2 then 1 else 0) + cycleHigherCount (d' + 1) (forwardK k))) = _
          simp only [hs1, hn2, ↓reduceIte]
          omega
        have hR_exp : cycleM (d' + 1 + 1) k - cycleHigherCount (d' + 1 + 1) k =
            (forwardSteps k - 1) + (cycleM (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k)) := by
          change (forwardSteps k + cycleM (d' + 1) (forwardK k)) -
            ((if forwardSteps k ≥ 2 then 1 else 0) + cycleHigherCount (d' + 1) (forwardK k)) = _
          simp only [hn2, ↓reduceIte]
          omega
        rw [hL_exp, hR_exp, hiter_eq, Nat.pow_add 2 (forwardSteps k - 1),
            Nat.pow_add 3 (forwardSteps k - 1)]
        have hstrict : 2 ^ (forwardSteps k - 1) * 2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
            (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
            iter forwardK (d' + 1) (forwardK k) <
            3 ^ (forwardSteps k - 1) * 3 ^ (cycleM (d' + 1) (forwardK k) -
              cycleHigherCount (d' + 1) (forwardK k)) * k := by
          apply Nat.lt_of_mul_lt_mul_left (a := forwardK k)
          have eL : forwardK k * (2 ^ (forwardSteps k - 1) * 2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
              (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
              iter forwardK (d' + 1) (forwardK k)) =
              (2 ^ (forwardSteps k - 1) * forwardK k) *
              (2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
                (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
                iter forwardK (d' + 1) (forwardK k)) := by ac_rfl
          have eR : forwardK k * (3 ^ (forwardSteps k - 1) * 3 ^ (cycleM (d' + 1) (forwardK k) -
              cycleHigherCount (d' + 1) (forwardK k)) * k) =
              (3 ^ (forwardSteps k - 1) * k) *
              (3 ^ (cycleM (d' + 1) (forwardK k) -
                cycleHigherCount (d' + 1) (forwardK k)) * forwardK k) := by ac_rfl
          rw [eL, eR]
          have hposR : 0 < 3 ^ (cycleM (d' + 1) (forwardK k) -
              cycleHigherCount (d' + 1) (forwardK k)) * forwardK k :=
            Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hfk_pos
          calc (2 ^ (forwardSteps k - 1) * forwardK k) *
                (2 ^ (2 * cycleL1Count (d' + 1) (forwardK k) +
                  (cycleHigherDepthSum (d' + 1) (forwardK k) - cycleHigherCount (d' + 1) (forwardK k))) *
                  iter forwardK (d' + 1) (forwardK k))
              ≤ (2 ^ (forwardSteps k - 1) * forwardK k) *
                (3 ^ (cycleM (d' + 1) (forwardK k) -
                  cycleHigherCount (d' + 1) (forwardK k)) * forwardK k) :=
                Nat.mul_le_mul_left _ hFLe
            _ < (3 ^ (forwardSteps k - 1) * k) *
                (3 ^ (cycleM (d' + 1) (forwardK k) -
                  cycleHigherCount (d' + 1) (forwardK k)) * forwardK k) :=
                Nat.mul_lt_mul_of_pos_right h1 hposR
        exact ⟨Nat.le_of_lt hstrict, fun _ => hstrict⟩

/-- **Theorem 38a (General $L_1$-Contraction Cycle Inequality)**:
    For every non-trivial `d`-floor cycle (`d ≥ 1`, `k > 0`, `iter forwardK d k = k`),
    `2^(2 * M - N - h) < 3^(M - h)`, where `M = cycleM d k`, `N = cycleHigherDepthSum d k`,
    and `h = cycleHigherCount d k`.
    Equivalently, `r = M - N < (log(3/2) / log(4/3)) * (N - h) ≈ 1.40942 * (N - h)`. -/
theorem dfloor_cycle_L1_contraction {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k) :
    2 ^ (2 * cycleM d k - cycleHigherDepthSum d k - cycleHigherCount d k) <
      3 ^ (cycleM d k - cycleHigherCount d k) := by
  have hpos : 0 < iter forwardK d k := by rw [hcyc]; exact hk
  have hhigher : hasHigherStep d k := (dfloor_cycle_product_bound hd hk hcyc).1
  have hlt := (forwardK_chain_contraction d hd k hpos).2 hhigher
  rw [hcyc] at hlt
  have hM := cycleL1Count_add_higherDepthSum d k
  have h2h := two_mul_higherCount_le_higherDepthSum d k
  have hexp : 2 * cycleL1Count d k + (cycleHigherDepthSum d k - cycleHigherCount d k) =
      2 * cycleM d k - cycleHigherDepthSum d k - cycleHigherCount d k := by omega
  rw [hexp] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-! #### Cycle Rotation Helpers -/

theorem iter_forwardK_add (a b k : Nat) :
    iter forwardK (a + b) k = iter forwardK b (iter forwardK a k) := by
  induction a generalizing k with
  | zero => simp [iter]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, iter_succ, iter_succ, ih]

theorem cycle_rotate_one_step {d k : Nat} (hcyc : iter forwardK d k = k) :
    iter forwardK d (forwardK k) = forwardK k := by
  have h1 : iter forwardK (d + 1) k = iter forwardK d (forwardK k) := iter_succ forwardK d k
  have h2 : iter forwardK (d + 1) k = forwardK (iter forwardK d k) := by
    rw [iter_forwardK_add d 1 k]; rfl
  rw [← h1, h2, hcyc]

/-- Generic additive sum along `d` steps of `forwardK` is invariant under cycle rotation. -/
def orbitSum (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, k => f k + orbitSum f d (forwardK k)

theorem orbitSum_append (f : Nat → Nat) (a b k : Nat) :
    orbitSum f (a + b) k = orbitSum f a k + orbitSum f b (iter forwardK a k) := by
  induction a generalizing k with
  | zero => simp [orbitSum, iter]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, orbitSum, orbitSum, iter_succ, ih, Nat.add_assoc]

theorem orbitSum_rotate_one (f : Nat → Nat) {d k : Nat} (hcyc : iter forwardK d k = k) :
    orbitSum f d (forwardK k) = orbitSum f d k := by
  have h1 : orbitSum f (d + 1) k = f k + orbitSum f d (forwardK k) := rfl
  have h2 : orbitSum f (d + 1) k = orbitSum f d k + f (iter forwardK d k) := by
    rw [orbitSum_append f d 1 k]; simp [orbitSum]
  rw [hcyc] at h2
  omega

/-- Generic multiplicative product along `d` steps of `forwardK` is invariant under cycle rotation. -/
def orbitProd (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, k => f k * orbitProd f d (forwardK k)

theorem orbitProd_append (f : Nat → Nat) (a b k : Nat) :
    orbitProd f (a + b) k = orbitProd f a k * orbitProd f b (iter forwardK a k) := by
  induction a generalizing k with
  | zero => simp [orbitProd, iter]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, orbitProd, orbitProd, iter_succ, ih, Nat.mul_assoc]

theorem orbitProd_rotate_one (f : Nat → Nat) {d k : Nat} (hcyc : iter forwardK d k = k)
    (hf : ∀ x, 0 < f x) :
    orbitProd f d (forwardK k) = orbitProd f d k := by
  have h1 : orbitProd f (d + 1) k = f k * orbitProd f d (forwardK k) := rfl
  have h2 : orbitProd f (d + 1) k = orbitProd f d k * f (iter forwardK d k) := by
    rw [orbitProd_append f d 1 k]; simp [orbitProd]
  rw [hcyc, Nat.mul_comm] at h2
  have heq : f k * orbitProd f d (forwardK k) = f k * orbitProd f d k := by rw [← h1, h2]
  exact Nat.eq_of_mul_eq_mul_left (hf k) heq

theorem cycleM_eq_orbitSum (d k : Nat) : cycleM d k = orbitSum forwardSteps d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [cycleM, orbitSum, ih]

theorem cycleHigherCount_eq_orbitSum (d k : Nat) :
    cycleHigherCount d k = orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [cycleHigherCount, orbitSum, ih]

theorem cycleHigherDepthSum_eq_orbitSum (d k : Nat) :
    cycleHigherDepthSum d k =
      orbitSum (fun x => if forwardSteps x ≥ 2 then forwardSteps x else 0) d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [cycleHigherDepthSum, orbitSum, ih]

theorem cycleNum_eq_orbitProd (d k : Nat) :
    cycleNum d k = orbitProd (fun x => stepNum (forwardSteps x)) d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [cycleNum, orbitProd, ih]

theorem cycleDen_eq_orbitProd (d k : Nat) :
    cycleDen d k = orbitProd (fun x => stepDen (forwardSteps x)) d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [cycleDen, orbitProd, ih]

theorem exists_higher_index : ∀ d k, hasHigherStep d k →
    ∃ i, i < d ∧ forwardSteps (iter forwardK i k) ≥ 2 := by
  intro d
  induction d with
  | zero => intro k h; exact False.elim h
  | succ d ih =>
    intro k hh
    rcases hh with h0 | hrest
    · exact ⟨0, by omega, by simpa [iter] using h0⟩
    · rcases ih (forwardK k) hrest with ⟨i, hi, hstep⟩
      refine ⟨i + 1, by omega, ?_⟩
      rw [iter_succ]; exact hstep

theorem cycle_rotate_i {d k : Nat} (hd : d ≥ 1) (hk : k > 0) (hcyc : iter forwardK d k = k) :
    ∀ i : Nat,
      iter forwardK i k > 0 ∧
      iter forwardK d (iter forwardK i k) = iter forwardK i k ∧
      cycleM d (iter forwardK i k) = cycleM d k ∧
      cycleHigherCount d (iter forwardK i k) = cycleHigherCount d k ∧
      cycleHigherDepthSum d (iter forwardK i k) = cycleHigherDepthSum d k ∧
      cycleNum d (iter forwardK i k) = cycleNum d k ∧
      cycleDen d (iter forwardK i k) = cycleDen d k := by
  intro i
  induction i with
  | zero => simp [iter, hk, hcyc]
  | succ i ih =>
    rcases ih with ⟨hpos, hcyc_i, hM, hH, hN, hNum, hDen⟩
    have hstep_eq : iter forwardK (i + 1) k = forwardK (iter forwardK i k) := by
      rw [iter_forwardK_add i 1 k]; rfl
    rw [hstep_eq]
    have hfk_pos : forwardK (iter forwardK i k) > 0 := by
      by_cases h0 : forwardK (iter forwardK i k) = 0
      · cases d with
        | zero => omega
        | succ d' =>
          rw [iter_succ, h0, iter_forwardK_zero] at hcyc_i
          omega
      · omega
    refine ⟨hfk_pos, cycle_rotate_one_step hcyc_i, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cycleM_eq_orbitSum, orbitSum_rotate_one _ hcyc_i, ← cycleM_eq_orbitSum, hM]
    · rw [cycleHigherCount_eq_orbitSum, orbitSum_rotate_one _ hcyc_i, ← cycleHigherCount_eq_orbitSum, hH]
    · rw [cycleHigherDepthSum_eq_orbitSum, orbitSum_rotate_one _ hcyc_i,
          ← cycleHigherDepthSum_eq_orbitSum, hN]
    · rw [cycleNum_eq_orbitProd, orbitProd_rotate_one _ hcyc_i (fun x => stepNum_pos _),
          ← cycleNum_eq_orbitProd, hNum]
    · rw [cycleDen_eq_orbitProd,
          orbitProd_rotate_one _ hcyc_i (fun x => stepDen_pos (forwardSteps_pos _)),
          ← cycleDen_eq_orbitProd, hDen]

/-- If `cycleHigherCount d k = 0`, then every step is `L₁`, so `cycleM d k = d`,
    `cycleHigherDepthSum d k = 0`, `cycleNum d k = 1`, `cycleDen d k = 1`. -/
theorem zero_higher_step_stats : ∀ d k, cycleHigherCount d k = 0 →
    cycleM d k = d ∧ cycleHigherDepthSum d k = 0 ∧ cycleNum d k = 1 ∧ cycleDen d k = 1 := by
  intro d
  induction d with
  | zero => intro k _; simp [cycleM, cycleHigherDepthSum, cycleNum, cycleDen]
  | succ d ih =>
    intro k h0
    simp only [cycleHigherCount] at h0
    have hnot : ¬ (forwardSteps k ≥ 2) := by
      intro hge; simp only [hge, ↓reduceIte] at h0; omega
    have hs1 : forwardSteps k = 1 := by have := forwardSteps_pos k; omega
    have hrest : cycleHigherCount d (forwardK k) = 0 := by
      simp only [hnot, ↓reduceIte, Nat.zero_add] at h0; exact h0
    rcases ih (forwardK k) hrest with ⟨hM, hN, hNum, hDen⟩
    simp only [cycleM, cycleHigherDepthSum, cycleNum, cycleDen, stepNum, stepDen,
               hs1, show ¬ (1 ≥ 2) by decide, ↓reduceIte, hM, hN, hNum, hDen, Nat.zero_add, Nat.one_mul]
    exact ⟨by omega, trivial, trivial, trivial⟩

/-! #### Finite Small-Case Elimination for $h = 1$ ($M \in \{2, 3, 5\}$) -/

/-- No 1-floor `L₂` cycle (`d = 1`, `forwardSteps k = 2`, `forwardK k = k > 0`). -/
theorem no_h1_cycle_M2 {k : Nat} (hk : k > 0) (hs : forwardSteps k = 2) (hcyc : forwardK k = k) :
    False := by
  rcases (Ln_reverse_complete (n := 2) (by omega) k k).mp ⟨hs, hcyc⟩ with ⟨t, d1, hd1, hlin⟩
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have hd01 : d1 = 0 ∨ d1 = 1 := by omega
  rcases hd01 with rfl | rfl
  · by_cases ht : t = 0
    · subst ht; simp at hlin; omega
    · have h4t4 : 4 ^ t ≥ 4 := by
        calc 4 = 4 ^ 1 := by rfl
          _    ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
      have hmul : 8 * (4 ^ t * k) ≥ 32 * k := by
        have h : 4 ^ t * k ≥ 4 * k := Nat.mul_le_mul_right k h4t4
        omega
      have e1 : ((2 ^ (2 + 1 + 0) * 4 ^ t : Nat) : Int) * (k : Int) = 8 * ((4 ^ t * k : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; exact Int.mul_assoc _ _ _
      have e2 : ((2 ^ (2 - 1 + 0) * 4 ^ t : Nat) : Int) = 2 * ((4 ^ t : Nat) : Int) := by
        rw [Int.natCast_mul]; rfl
      have e3 : ((3 ^ (2 - 2) * (4 ^ t + 2) : Nat) : Int) = ((4 ^ t : Nat) : Int) + 2 := by
        rw [show 2 - 2 = 0 from rfl, Nat.pow_zero, Nat.one_mul, Int.natCast_add]; rfl
      rw [e1, e2, e3] at hlin
      omega
  · have hmul : 16 * (4 ^ t * k) ≥ 16 * k := by
      have h : 4 ^ t * k ≥ k := by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ h4t
      omega
    have e1 : ((2 ^ (2 + 1 + 1) * 4 ^ t : Nat) : Int) * (k : Int) = 16 * ((4 ^ t * k : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]; exact Int.mul_assoc _ _ _
    have e2 : ((2 ^ (2 - 1 + 1) * 4 ^ t : Nat) : Int) = 4 * ((4 ^ t : Nat) : Int) := by
      rw [Int.natCast_mul]; rfl
    have e3 : ((3 ^ (2 - 2) * (4 ^ t + 2) : Nat) : Int) = ((4 ^ t : Nat) : Int) + 2 := by
      rw [show 2 - 2 = 0 from rfl, Nat.pow_zero, Nat.one_mul, Int.natCast_add]; rfl
    rw [e1, e2, e3] at hlin
    omega

/-- No 2-floor `(L₂, L₁)` cycle (`d = 2`, `forwardSteps k = 2`, `forwardSteps (forwardK k) = 1`). -/
theorem no_h1_cycle_M3 {k : Nat} (hk : k > 0)
    (hs0 : forwardSteps k = 2) (hs1 : forwardSteps (forwardK k) = 1)
    (hcyc : forwardK (forwardK k) = k) : False := by
  let k1 := forwardK k
  rcases (Ln_reverse_complete (n := 2) (by omega) k1 k).mp ⟨hs0, rfl⟩ with ⟨t, d1, hd1, hlin⟩
  rcases (L1_reverse_complete k k1).mp ⟨hs1, hcyc⟩ with ⟨j, hj⟩
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h2j : 2 ^ (j + 2) ≥ 4 := by
    calc 4 = 2 ^ 2 := by rfl
      _    ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  by_cases hbase : t = 0 ∧ d1 = 0 ∧ j = 0
  · rcases hbase with ⟨rfl, rfl, rfl⟩
    simp [aL1] at hlin hj
    omega
  · have hcoeff : 2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) ≥ 64 * 4 ^ t ∨
        (t ≥ 1 ∧ 2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) ≥ 32 * 4 ^ t) := by
      by_cases ht : t ≥ 1
      · right
        refine ⟨ht, ?_⟩
        have h1 : 2 ^ (3 + d1) ≥ 8 := by
          calc 8 = 2 ^ 3 := rfl
            _    ≤ 2 ^ (3 + d1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h2 : 2 ^ (3 + d1) * 2 ^ (j + 2) ≥ 32 := Nat.mul_le_mul h1 h2j
        have e : 2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) = (2 ^ (3 + d1) * 2 ^ (j + 2)) * 4 ^ t := by ac_rfl
        rw [e]; exact Nat.mul_le_mul_right _ h2
      · left
        have h1 : 2 ^ (3 + d1) * 2 ^ (j + 2) ≥ 64 := by
          have : 3 + d1 + (j + 2) ≥ 6 := by omega
          rw [← Nat.pow_add]
          calc 64 = 2 ^ 6 := rfl
            _     ≤ 2 ^ (3 + d1 + (j + 2)) := Nat.pow_le_pow_right (by decide : 0 < 2) this
        have e : 2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) = (2 ^ (3 + d1) * 2 ^ (j + 2)) * 4 ^ t := by ac_rfl
        rw [e]; exact Nat.mul_le_mul_right _ h1
    have h27 : ((27 * k : Nat) : Int) ≥
        ((2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) * k : Nat) : Int) +
        3 * ((2 ^ (1 + d1) * 4 ^ t : Nat) : Int) - 3 * ((4 ^ t + 2 : Nat) : Int) := by
      have h3k1 : ((3 * k1 : Nat) : Int) ≥ ((2 ^ (j + 2) * k : Nat) : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left h3k1 (Int.natCast_nonneg (2 ^ (3 + d1) * 4 ^ t))
      have hlin3 : 3 * (((3 ^ 2 : Nat) : Int) * (k : Int)) =
          ((2 ^ (3 + d1) * 4 ^ t : Nat) : Int) * ((3 * k1 : Nat) : Int) +
          3 * (((2 ^ (1 + d1) * 4 ^ t : Nat) : Int) - ((4 ^ t + 2 : Nat) : Int)) := by
        have e1 : 3 * (((2 ^ (3 + d1) * 4 ^ t : Nat) : Int) * (k1 : Int)) =
            ((2 ^ (3 + d1) * 4 ^ t : Nat) : Int) * ((3 * k1 : Nat) : Int) := by
          rw [Int.natCast_mul]; exact Int.mul_left_comm _ _ _
        have e3 : ((3 ^ (2 - 2) * (4 ^ t + 2) : Nat) : Int) = ((4 ^ t + 2 : Nat) : Int) := by
          rw [show 2 - 2 = 0 from rfl, Nat.pow_zero, Nat.one_mul]
        have hlin' := hlin
        rw [e3] at hlin'
        rw [hlin', Int.mul_add, e1]
      have eL : ((27 * k : Nat) : Int) = 3 * (((3 ^ 2 : Nat) : Int) * (k : Int)) := by
        rw [Int.natCast_mul]; omega
      have eR : ((2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) * k : Nat) : Int) =
          ((2 ^ (3 + d1) * 4 ^ t : Nat) : Int) * ((2 ^ (j + 2) * k : Nat) : Int) := by
        have : 2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) * k = (2 ^ (3 + d1) * 4 ^ t) * (2 ^ (j + 2) * k) := by ac_rfl
        rw [this, Int.natCast_mul]
      rw [eL, eR]; omega
    have h21d : 2 ^ (1 + d1) * 4 ^ t ≥ 2 * 4 ^ t := by
      have : 2 ^ (1 + d1) ≥ 2 := by
        calc 2 = 2 ^ 1 := rfl
          _    ≤ 2 ^ (1 + d1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.mul_le_mul_right _ this
    rcases hcoeff with hc | ⟨ht1, hc⟩
    · have hkm : 2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) * k ≥ 64 * (4 ^ t * k) := by
        have h := Nat.mul_le_mul_right k hc
        have e : 64 * 4 ^ t * k = 64 * (4 ^ t * k) := by ac_rfl
        omega
      have h4tk : 4 ^ t * k ≥ k := by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ h4t
      have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
      omega
    · have h4t4 : 4 ^ t ≥ 4 := by
        calc 4 = 4 ^ 1 := rfl
          _    ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) ht1
      have hkm : 2 ^ (3 + d1) * 4 ^ t * 2 ^ (j + 2) * k ≥ 32 * (4 ^ t * k) := by
        have h := Nat.mul_le_mul_right k hc
        have e : 32 * 4 ^ t * k = 32 * (4 ^ t * k) := by ac_rfl
        omega
      have h4tk : 4 ^ t * k ≥ 4 * k := Nat.mul_le_mul_right k h4t4
      have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
      omega

/-- No 3-floor `(L₃, L₁, L₁)` cycle (`d = 3`, `forwardSteps k = 3`, two `L₁` steps). -/
theorem no_h1_cycle_M5 {k : Nat} (hk : k > 0)
    (hs0 : forwardSteps k = 3)
    (hs1 : forwardSteps (forwardK k) = 1)
    (hs2 : forwardSteps (forwardK (forwardK k)) = 1)
    (hcyc : forwardK (forwardK (forwardK k)) = k) : False := by
  let k1 := forwardK k
  let k2 := forwardK k1
  rcases (Ln_reverse_complete (n := 3) (by omega) k1 k).mp ⟨hs0, rfl⟩ with ⟨t, d1, hd1, hlin⟩
  rcases (L1_reverse_complete k2 k1).mp ⟨hs1, rfl⟩ with ⟨j1, hj1⟩
  rcases (L1_reverse_complete k k2).mp ⟨hs2, hcyc⟩ with ⟨j2, hj2⟩
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h2j1 : 2 ^ (j1 + 2) ≥ 4 := by
    calc 4 = 2 ^ 2 := rfl
      _    ≤ 2 ^ (j1 + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2j2 : 2 ^ (j2 + 2) ≥ 4 := by
    calc 4 = 2 ^ 2 := rfl
      _    ≤ 2 ^ (j2 + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  by_cases hbase : t = 0 ∧ d1 = 0 ∧ j1 = 0 ∧ j2 = 0
  · rcases hbase with ⟨rfl, rfl, rfl, rfl⟩
    simp [aL1] at hlin hj1 hj2
    omega
  · have hcoeff : 2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) ≥ 512 * 4 ^ t ∨
        (t ≥ 1 ∧ 2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) ≥ 256 * 4 ^ t) := by
      by_cases ht : t ≥ 1
      · right
        refine ⟨ht, ?_⟩
        have h1 : 2 ^ (4 + d1) ≥ 16 := by
          calc 16 = 2 ^ 4 := rfl
            _     ≤ 2 ^ (4 + d1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h2 : 2 ^ (j1 + 2) * 2 ^ (j2 + 2) ≥ 16 := Nat.mul_le_mul h2j1 h2j2
        have h3 : 2 ^ (4 + d1) * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) ≥ 256 := Nat.mul_le_mul h1 h2
        have e : 2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) =
            (2 ^ (4 + d1) * (2 ^ (j1 + 2) * 2 ^ (j2 + 2))) * 4 ^ t := by ac_rfl
        rw [e]; exact Nat.mul_le_mul_right _ h3
      · left
        have h1 : 2 ^ (4 + d1) * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) ≥ 512 := by
          have : 4 + d1 + (j1 + 2 + (j2 + 2)) ≥ 9 := by omega
          rw [← Nat.pow_add, ← Nat.pow_add]
          calc 512 = 2 ^ 9 := rfl
            _      ≤ 2 ^ (4 + d1 + (j1 + 2 + (j2 + 2))) :=
              Nat.pow_le_pow_right (by decide : 0 < 2) this
        have e : 2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) =
            (2 ^ (4 + d1) * (2 ^ (j1 + 2) * 2 ^ (j2 + 2))) * 4 ^ t := by ac_rfl
        rw [e]; exact Nat.mul_le_mul_right _ h1
    have h9k1 : 9 * k1 ≥ 2 ^ (j1 + 2) * 2 ^ (j2 + 2) * k := by
      have h1 : 3 * k1 ≥ 2 ^ (j1 + 2) * k2 := by omega
      have h2 : 3 * k2 ≥ 2 ^ (j2 + 2) * k := by omega
      have h3 : 3 * (3 * k1) ≥ 3 * (2 ^ (j1 + 2) * k2) := Nat.mul_le_mul_left 3 h1
      have h4 : 2 ^ (j1 + 2) * (3 * k2) ≥ 2 ^ (j1 + 2) * (2 ^ (j2 + 2) * k) :=
        Nat.mul_le_mul_left _ h2
      have e1 : 3 * (2 ^ (j1 + 2) * k2) = 2 ^ (j1 + 2) * (3 * k2) := by ac_rfl
      have e2 : 2 ^ (j1 + 2) * (2 ^ (j2 + 2) * k) = 2 ^ (j1 + 2) * 2 ^ (j2 + 2) * k := by ac_rfl
      omega
    have h243 : ((243 * k : Nat) : Int) ≥
        ((2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) * k : Nat) : Int) +
        9 * ((2 ^ (2 + d1) * 4 ^ t : Nat) : Int) - 27 * ((4 ^ t + 2 : Nat) : Int) := by
      have h9k1I : ((9 * k1 : Nat) : Int) ≥ ((2 ^ (j1 + 2) * 2 ^ (j2 + 2) * k : Nat) : Int) :=
        Int.ofNat_le.mpr h9k1
      have hmul := Int.mul_le_mul_of_nonneg_left h9k1I (Int.natCast_nonneg (2 ^ (4 + d1) * 4 ^ t))
      have hlin9 : 9 * (((3 ^ 3 : Nat) : Int) * (k : Int)) =
          ((2 ^ (4 + d1) * 4 ^ t : Nat) : Int) * ((9 * k1 : Nat) : Int) +
          9 * (((2 ^ (2 + d1) * 4 ^ t : Nat) : Int) - 3 * ((4 ^ t + 2 : Nat) : Int)) := by
        have e1 : 9 * (((2 ^ (4 + d1) * 4 ^ t : Nat) : Int) * (k1 : Int)) =
            ((2 ^ (4 + d1) * 4 ^ t : Nat) : Int) * ((9 * k1 : Nat) : Int) := by
          rw [Int.natCast_mul]; exact Int.mul_left_comm _ _ _
        have e3 : ((3 ^ (3 - 2) * (4 ^ t + 2) : Nat) : Int) = 3 * ((4 ^ t + 2 : Nat) : Int) := by
          rw [show 3 - 2 = 1 from rfl, Nat.pow_one, Int.natCast_mul]; rfl
        have hlin' := hlin
        rw [e3] at hlin'
        rw [hlin', Int.mul_add, e1]
      have eL : ((243 * k : Nat) : Int) = 9 * (((3 ^ 3 : Nat) : Int) * (k : Int)) := by
        rw [Int.natCast_mul]; omega
      have eR : ((2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) * k : Nat) : Int) =
          ((2 ^ (4 + d1) * 4 ^ t : Nat) : Int) * ((2 ^ (j1 + 2) * 2 ^ (j2 + 2) * k : Nat) : Int) := by
        have : 2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) * k =
            (2 ^ (4 + d1) * 4 ^ t) * (2 ^ (j1 + 2) * 2 ^ (j2 + 2) * k) := by ac_rfl
        rw [this, Int.natCast_mul]
      rw [eL, eR]
      omega
    have h22d : 2 ^ (2 + d1) * 4 ^ t ≥ 4 * 4 ^ t := by
      have : 2 ^ (2 + d1) ≥ 4 := by
        calc 4 = 2 ^ 2 := rfl
          _    ≤ 2 ^ (2 + d1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.mul_le_mul_right _ this
    rcases hcoeff with hc | ⟨ht1, hc⟩
    · have hkm : 2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) * k ≥ 512 * (4 ^ t * k) := by
        have h := Nat.mul_le_mul_right k hc
        have e : 512 * 4 ^ t * k = 512 * (4 ^ t * k) := by ac_rfl
        omega
      have h4tk : 4 ^ t * k ≥ k := by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ h4t
      have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
      omega
    · have h4t4 : 4 ^ t ≥ 4 := by
        calc 4 = 4 ^ 1 := rfl
          _    ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) ht1
      have hkm : 2 ^ (4 + d1) * 4 ^ t * (2 ^ (j1 + 2) * 2 ^ (j2 + 2)) * k ≥ 256 * (4 ^ t * k) := by
        have h := Nat.mul_le_mul_right k hc
        have e : 256 * 4 ^ t * k = 256 * (4 ^ t * k) := by ac_rfl
        omega
      have h4tk : 4 ^ t * k ≥ 4 * k := Nat.mul_le_mul_right k h4t4
      have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
      omega

/-- No 1-floor `L₃` cycle (`d = 1`, `forwardSteps k = 3`, `forwardK k = k > 0`). -/
theorem no_h1_cycle_M3_n3 {k : Nat} (hk : k > 0) (hs : forwardSteps k = 3) (hcyc : forwardK k = k) :
    False := by
  rcases (Ln_reverse_complete (n := 3) (by omega) k k).mp ⟨hs, hcyc⟩ with ⟨t, d1, hd1, hlin⟩
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have hd01 : d1 = 0 ∨ d1 = 1 := by omega
  rcases hd01 with rfl | rfl
  · by_cases ht : t = 0
    · subst ht; simp at hlin; omega
    · have h4t4 : 4 ^ t ≥ 4 := by
        calc 4 = 4 ^ 1 := rfl
          _    ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
      have h4tk : 4 ^ t * k ≥ 4 * k := Nat.mul_le_mul_right k h4t4
      have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
      have e1 : ((2 ^ (3 + 1 + 0) * 4 ^ t : Nat) : Int) * (k : Int) = 16 * ((4 ^ t * k : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; exact Int.mul_assoc _ _ _
      have e2 : ((2 ^ (3 - 1 + 0) * 4 ^ t : Nat) : Int) = 4 * ((4 ^ t : Nat) : Int) := by
        rw [Int.natCast_mul]; rfl
      have e3 : ((3 ^ (3 - 2) * (4 ^ t + 2) : Nat) : Int) = 3 * ((4 ^ t : Nat) : Int) + 6 := by
        rw [show 3 - 2 = 1 from rfl, Nat.pow_one, Int.natCast_mul, Int.natCast_add]; omega
      rw [e1, e2, e3] at hlin
      omega
  · by_cases ht : t = 0
    · subst ht; simp at hlin; omega
    · have h4t4 : 4 ^ t ≥ 4 := by
        calc 4 = 4 ^ 1 := rfl
          _    ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
      have h4tk : 4 ^ t * k ≥ 4 * k := Nat.mul_le_mul_right k h4t4
      have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
      have e1 : ((2 ^ (3 + 1 + 1) * 4 ^ t : Nat) : Int) * (k : Int) = 32 * ((4 ^ t * k : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; exact Int.mul_assoc _ _ _
      have e2 : ((2 ^ (3 - 1 + 1) * 4 ^ t : Nat) : Int) = 8 * ((4 ^ t : Nat) : Int) := by
        rw [Int.natCast_mul]; rfl
      have e3 : ((3 ^ (3 - 2) * (4 ^ t + 2) : Nat) : Int) = 3 * ((4 ^ t : Nat) : Int) + 6 := by
        rw [show 3 - 2 = 1 from rfl, Nat.pow_one, Int.natCast_mul, Int.natCast_add]; omega
      rw [e1, e2, e3] at hlin
      omega

/-- No 2-floor `(L₄, L₁)` cycle (`d = 2`, `forwardSteps k = 4`, `forwardSteps (forwardK k) = 1`). -/
theorem no_h1_cycle_M5_n4 {k : Nat} (hk : k > 0)
    (hs0 : forwardSteps k = 4) (hs1 : forwardSteps (forwardK k) = 1)
    (hcyc : forwardK (forwardK k) = k) : False := by
  let k1 := forwardK k
  rcases (Ln_reverse_complete (n := 4) (by omega) k1 k).mp ⟨hs0, rfl⟩ with ⟨t, d1, hd1, hlin⟩
  rcases (L1_reverse_complete k k1).mp ⟨hs1, hcyc⟩ with ⟨j, hj⟩
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h2j : 2 ^ (j + 2) ≥ 4 := by
    calc 4 = 2 ^ 2 := rfl
      _    ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  by_cases h000 : t = 0 ∧ d1 = 0 ∧ j = 0
  · rcases h000 with ⟨rfl, rfl, rfl⟩; simp [aL1] at hlin hj; omega
  by_cases h010 : t = 0 ∧ d1 = 1 ∧ j = 0
  · rcases h010 with ⟨rfl, rfl, rfl⟩; simp [aL1] at hlin hj; omega
  by_cases h001 : t = 0 ∧ d1 = 0 ∧ j = 1
  · rcases h001 with ⟨rfl, rfl, rfl⟩; simp [aL1] at hlin hj; omega
  have hcoeff : 2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) ≥ 512 * 4 ^ t ∨
      (t ≥ 1 ∧ 2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) ≥ 128 * 4 ^ t) := by
    by_cases ht : t ≥ 1
    · right
      refine ⟨ht, ?_⟩
      have h1 : 2 ^ (5 + d1) ≥ 32 := by
        calc 32 = 2 ^ 5 := rfl
          _     ≤ 2 ^ (5 + d1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2 : 2 ^ (5 + d1) * 2 ^ (j + 2) ≥ 128 := Nat.mul_le_mul h1 h2j
      have e : 2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) = (2 ^ (5 + d1) * 2 ^ (j + 2)) * 4 ^ t := by ac_rfl
      rw [e]; exact Nat.mul_le_mul_right _ h2
    · left
      have h1 : 2 ^ (5 + d1) * 2 ^ (j + 2) ≥ 512 := by
        have : 5 + d1 + (j + 2) ≥ 9 := by omega
        rw [← Nat.pow_add]
        calc 512 = 2 ^ 9 := rfl
          _      ≤ 2 ^ (5 + d1 + (j + 2)) := Nat.pow_le_pow_right (by decide : 0 < 2) this
      have e : 2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) = (2 ^ (5 + d1) * 2 ^ (j + 2)) * 4 ^ t := by ac_rfl
      rw [e]; exact Nat.mul_le_mul_right _ h1
  have h243 : ((243 * k : Nat) : Int) ≥
      ((2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) * k : Nat) : Int) +
      3 * ((2 ^ (3 + d1) * 4 ^ t : Nat) : Int) - 27 * ((4 ^ t + 2 : Nat) : Int) := by
    have h3k1 : ((3 * k1 : Nat) : Int) ≥ ((2 ^ (j + 2) * k : Nat) : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left h3k1 (Int.natCast_nonneg (2 ^ (5 + d1) * 4 ^ t))
    have hlin3 : 3 * (((3 ^ 4 : Nat) : Int) * (k : Int)) =
        ((2 ^ (5 + d1) * 4 ^ t : Nat) : Int) * ((3 * k1 : Nat) : Int) +
        3 * (((2 ^ (3 + d1) * 4 ^ t : Nat) : Int) - 9 * ((4 ^ t + 2 : Nat) : Int)) := by
      have e1 : 3 * (((2 ^ (5 + d1) * 4 ^ t : Nat) : Int) * (k1 : Int)) =
          ((2 ^ (5 + d1) * 4 ^ t : Nat) : Int) * ((3 * k1 : Nat) : Int) := by
        rw [Int.natCast_mul]; exact Int.mul_left_comm _ _ _
      have e3 : ((3 ^ (4 - 2) * (4 ^ t + 2) : Nat) : Int) = 9 * ((4 ^ t + 2 : Nat) : Int) := by
        rw [show 4 - 2 = 2 from rfl, Int.natCast_mul]; rfl
      have hlin' := hlin
      rw [e3] at hlin'
      rw [hlin', Int.mul_add, e1]
    have eL : ((243 * k : Nat) : Int) = 3 * (((3 ^ 4 : Nat) : Int) * (k : Int)) := by
      rw [Int.natCast_mul]; omega
    have eR : ((2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) * k : Nat) : Int) =
        ((2 ^ (5 + d1) * 4 ^ t : Nat) : Int) * ((2 ^ (j + 2) * k : Nat) : Int) := by
      have : 2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) * k = (2 ^ (5 + d1) * 4 ^ t) * (2 ^ (j + 2) * k) := by ac_rfl
      rw [this, Int.natCast_mul]
    rw [eL, eR]; omega
  have h23d : 2 ^ (3 + d1) * 4 ^ t ≥ 8 * 4 ^ t := by
    have : 2 ^ (3 + d1) ≥ 8 := by
      calc 8 = 2 ^ 3 := rfl
        _    ≤ 2 ^ (3 + d1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact Nat.mul_le_mul_right _ this
  rcases hcoeff with hc | ⟨ht1, hc⟩
  · have hkm : 2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) * k ≥ 512 * (4 ^ t * k) := by
      have h := Nat.mul_le_mul_right k hc
      have e : 512 * 4 ^ t * k = 512 * (4 ^ t * k) := by ac_rfl
      omega
    have h4tk : 4 ^ t * k ≥ k := by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ h4t
    have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
    omega
  · have h4t4 : 4 ^ t ≥ 4 := by
      calc 4 = 4 ^ 1 := rfl
        _    ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) ht1
    have hkm : 2 ^ (5 + d1) * 4 ^ t * 2 ^ (j + 2) * k ≥ 128 * (4 ^ t * k) := by
      have h := Nat.mul_le_mul_right k hc
      have e : 128 * 4 ^ t * k = 128 * (4 ^ t * k) := by ac_rfl
      omega
    have h4tk : 4 ^ t * k ≥ 4 * k := Nat.mul_le_mul_right k h4t4
    have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
    omega

/-- No 1-floor `L₅` cycle (`d = 1`, `forwardSteps k = 5`, `forwardK k = k > 0`). -/
theorem no_h1_cycle_M5_n5 {k : Nat} (hk : k > 0) (hs : forwardSteps k = 5) (hcyc : forwardK k = k) :
    False := by
  rcases (Ln_reverse_complete (n := 5) (by omega) k k).mp ⟨hs, hcyc⟩ with ⟨t, d1, hd1, hlin⟩
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  by_cases h00 : t = 0 ∧ d1 = 0
  · rcases h00 with ⟨rfl, rfl⟩; simp at hlin; omega
  by_cases h01 : t = 0 ∧ d1 = 1
  · rcases h01 with ⟨rfl, rfl⟩; simp at hlin; omega
  by_cases h10 : t = 1 ∧ d1 = 0
  · rcases h10 with ⟨rfl, rfl⟩; simp at hlin; omega
  by_cases h11 : t = 1 ∧ d1 = 1
  · rcases h11 with ⟨rfl, rfl⟩; simp at hlin; omega
  · have ht2 : t ≥ 2 := by omega
    have h4t16 : 4 ^ t ≥ 16 := by
      calc 16 = 4 ^ 2 := rfl
        _     ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) ht2
    have h24d : 2 ^ (4 + d1) * 4 ^ t ≥ 16 * 4 ^ t := by
      have : 2 ^ (4 + d1) ≥ 16 := by
        calc 16 = 2 ^ 4 := rfl
          _     ≤ 2 ^ (4 + d1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.mul_le_mul_right _ this
    have h6d : 2 ^ (6 + d1) ≥ 64 := by
      calc 64 = 2 ^ 6 := rfl
        _     ≤ 2 ^ (6 + d1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hkm : 2 ^ (6 + d1) * 4 ^ t * k ≥ 64 * (4 ^ t * k) := by
      have h := Nat.mul_le_mul_right k (Nat.mul_le_mul_right (4 ^ t) h6d)
      have e : 64 * 4 ^ t * k = 64 * (4 ^ t * k) := by ac_rfl
      omega
    have h4tk : 4 ^ t * k ≥ 16 * k := Nat.mul_le_mul_right k h4t16
    have h4tk2 : 4 ^ t * k ≥ 4 ^ t := Nat.le_mul_of_pos_right _ hk
    have e3 : ((3 ^ (5 - 2) * (4 ^ t + 2) : Nat) : Int) = 27 * ((4 ^ t : Nat) : Int) + 54 := by
      rw [show 5 - 2 = 3 from rfl, Int.natCast_mul, Int.natCast_add]; omega
    have e1 : ((2 ^ (5 + 1 + d1) * 4 ^ t : Nat) : Int) * (k : Int) =
        ((2 ^ (6 + d1) * 4 ^ t * k : Nat) : Int) := by
      rw [show 5 + 1 + d1 = 6 + d1 from rfl, ← Int.natCast_mul]
    rw [e1, e3] at hlin
    omega

/-! #### Decidable Finite Verification for `2 ≤ M ≤ 283` -/

/-- Decidable check that for a given `M`, the smallest `A` with `2^A > 3^M` and
    smallest `n ≥ 2` with `2^(2*M - n - 1) < 3^(M - 1)` violate
    `2^(n - 1) * (2^A - 3^M) < 2^A` (unless `M ∈ {2, 3, 5}`). -/
def checkH1One (M : Nat) : Bool :=
  if M < 2 || M == 2 || M == 3 || M == 5 then true
  else
    let p3m1 := 3 ^ (M - 1)
    let p3m := p3m1 * 3
    let A := p3m.log2 + 1
    let minN := max 2 (2 * M - (p3m1.log2 + 1))
    let p2A := 2 ^ A
    decide (2 ^ (minN - 1) * (p2A - p3m) ≥ p2A)

def checkH1UpTo : Nat → Bool
  | 0 => true
  | M + 1 => checkH1One (M + 1) && checkH1UpTo M

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4000 in
theorem checkH1UpTo_283 : checkH1UpTo 283 = true := by decide

theorem checkH1UpTo_sound {B M : Nat} (hB : checkH1UpTo B = true) (hM : M ≤ B) :
    checkH1One M = true := by
  induction B with
  | zero =>
    have : M = 0 := by omega
    subst this; rfl
  | succ B ih =>
    unfold checkH1UpTo at hB
    rw [Bool.and_eq_true] at hB
    by_cases hEq : M = B + 1
    · subst hEq; exact hB.1
    · exact ih hB.2 (by omega)

/-- For `M ∈ [2, 283]`, any `(M, A, n)` satisfying the `h = 1` Diophantine system
    must have `M ∈ {2, 3, 5}` (with `2 ≤ n ≤ M`, and `n ≥ 3` when `M = 5`). -/
theorem h1_small_M_classification {M A n : Nat}
    (hM2 : M ≥ 2) (hMle : M ≤ 283) (hn2 : n ≥ 2) (hnM : n ≤ M)
    (hexp : 3 ^ M < 2 ^ A)
    (hL1 : 2 ^ (2 * M - n - 1) < 3 ^ (M - 1))
    (hbaker : 2 ^ (n - 1) * (2 ^ A - 3 ^ M) < 2 ^ A) :
    (M = 2 ∧ n = 2) ∨ (M = 3 ∧ (n = 2 ∨ n = 3)) ∨ (M = 5 ∧ (n = 3 ∨ n = 4 ∨ n = 5)) := by
  have hchk := checkH1UpTo_sound checkH1UpTo_283 hMle
  have hp3m1_ne : 3 ^ (M - 1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))
  have hp3m_ne : 3 ^ M ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))
  have hlog_m1_lt : 3 ^ (M - 1) < 2 ^ ((3 ^ (M - 1)).log2 + 1) :=
    (Nat.log2_lt hp3m1_ne).mp (Nat.lt_succ_self _)
  have hlog_m_le : 2 ^ (3 ^ M).log2 ≤ 3 ^ M :=
    (Nat.le_log2 hp3m_ne).mp (Nat.le_refl _)
  have hA_ge : A ≥ (3 ^ M).log2 + 1 := by
    rcases Nat.lt_or_ge A ((3 ^ M).log2 + 1) with hlt | hge
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show A ≤ (3 ^ M).log2 by omega)
      omega
    · exact hge
  have hn_ge : n ≥ max 2 (2 * M - ((3 ^ (M - 1)).log2 + 1)) := by
    have hlt_exp : 2 * M - n - 1 < (3 ^ (M - 1)).log2 + 1 := by
      rcases Nat.lt_or_ge (2 * M - n - 1) ((3 ^ (M - 1)).log2 + 1) with hlt | hge
      · exact hlt
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
    omega
  by_cases hM235 : M = 2 ∨ M = 3 ∨ M = 5
  · rcases hM235 with rfl | rfl | rfl
    · left; exact ⟨rfl, by omega⟩
    · right; left; exact ⟨rfl, by omega⟩
    · right; right
      have hn3 : n ≥ 3 := by
        rcases Nat.lt_or_ge n 3 with hlt | hge
        · have : n = 2 := by omega
          subst this
          exact absurd hL1 (by decide)
        · exact hge
      exact ⟨rfl, by omega⟩
  · exfalso
    unfold checkH1One at hchk
    have hcond : (M < 2 || M == 2 || M == 3 || M == 5) = false := by
      have h1 : ¬ (M < 2) := by omega
      have h2 : M ≠ 2 := by omega
      have h3 : M ≠ 3 := by omega
      have h4 : M ≠ 5 := by omega
      simp [h1, h2, h3, h4]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have h3eq : 3 ^ (M - 1) * 3 = 3 ^ M := by
      have : M = (M - 1) + 1 := by omega
      conv => rhs; rw [this, Nat.pow_succ]
    rw [h3eq] at hchk
    let A0 := (3 ^ M).log2 + 1
    let minN := max 2 (2 * M - ((3 ^ (M - 1)).log2 + 1))
    have h2n_ge : 2 ^ (n - 1) ≥ 2 ^ (minN - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h2A_ge : 2 ^ A ≥ 2 ^ A0 := Nat.pow_le_pow_right (by decide : 0 < 2) hA_ge
    have h2A0_gt : 3 ^ M < 2 ^ A0 := (Nat.log2_lt hp3m_ne).mp (Nat.lt_succ_self _)
    have hcross : 2 ^ A * (2 ^ A0 - 3 ^ M) ≤ 2 ^ A0 * (2 ^ A - 3 ^ M) := by
      have hle1 : 2 ^ A0 * 3 ^ M ≤ 2 ^ A * 3 ^ M := Nat.mul_le_mul_right _ h2A_ge
      have h1 : 2 ^ A * (2 ^ A0 - 3 ^ M) + 2 ^ A * 3 ^ M = 2 ^ A * 2 ^ A0 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt h2A0_gt)]
      have h2 : 2 ^ A0 * (2 ^ A - 3 ^ M) + 2 ^ A0 * 3 ^ M = 2 ^ A0 * 2 ^ A := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hexp)]
      have hcomm : 2 ^ A * 2 ^ A0 = 2 ^ A0 * 2 ^ A := Nat.mul_comm _ _
      omega
    have h1 : 2 ^ A * 2 ^ A0 ≤ 2 ^ A * (2 ^ (minN - 1) * (2 ^ A0 - 3 ^ M)) :=
      Nat.mul_le_mul_left _ hchk
    have h2 : 2 ^ A * (2 ^ (minN - 1) * (2 ^ A0 - 3 ^ M)) =
        2 ^ (minN - 1) * (2 ^ A * (2 ^ A0 - 3 ^ M)) := by ac_rfl
    have h3 : 2 ^ (minN - 1) * (2 ^ A * (2 ^ A0 - 3 ^ M)) ≤
        2 ^ (n - 1) * (2 ^ A0 * (2 ^ A - 3 ^ M)) :=
      Nat.mul_le_mul h2n_ge hcross
    have h4 : 2 ^ (n - 1) * (2 ^ A0 * (2 ^ A - 3 ^ M)) =
        2 ^ A0 * (2 ^ (n - 1) * (2 ^ A - 3 ^ M)) := by ac_rfl
    have h5 : 2 ^ A0 * (2 ^ (n - 1) * (2 ^ A - 3 ^ M)) < 2 ^ A0 * 2 ^ A :=
      Nat.mul_lt_mul_of_pos_left hbaker (Nat.pow_pos (by decide : 0 < 2))
    have hcomm : 2 ^ A * 2 ^ A0 = 2 ^ A0 * 2 ^ A := Nat.mul_comm _ _
    omega

/-- **Theorem 38 (Generalized Steiner Theorem: No $h = 1$ Cycles in $k$-CC)**:
    Given the Rhin (1987) / Baker 2-logarithm bound (for any `M ≥ 2, n ≥ 2, A` with
    `3^M < 2^A`, `2^(2*M - n - 1) < 3^(M - 1)`, and `2^(n - 1) * (2^A - 3^M) < 2^A`,
    one has `M ≤ 283`), **no non-trivial `d`-floor cycle has `cycleHigherCount d k = 1`**,
    for ANY number `d - 1 ≥ 0` of `L₁` steps (strictly generalizing Steiner's 1977
    1-cycle theorem to arbitrarily large Simons–de Weger peak count `m_SdW ≥ d`). -/
theorem no_h1_cycle_of_baker_bound
    (hRhin : ∀ M A n : Nat, M ≥ 2 → n ≥ 2 → n ≤ M →
      3 ^ M < 2 ^ A →
      2 ^ (2 * M - n - 1) < 3 ^ (M - 1) →
      2 ^ (n - 1) * (2 ^ A - 3 ^ M) < 2 ^ A →
      M ≤ 283)
    {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k)
    (hh1 : cycleHigherCount d k = 1) : False := by
  have hhigher : hasHigherStep d k := (hasHigherStep_iff_higherCount_pos d k).mpr (by omega)
  rcases exists_higher_index d k hhigher with ⟨i, _, hstep_i⟩
  rcases cycle_rotate_i hd hk hcyc i with ⟨hk0, hcyc0, _, hh1_0, _, _, _⟩
  rw [hh1] at hh1_0
  let k0 := iter forwardK i k
  change k0 > 0 at hk0
  change iter forwardK d k0 = k0 at hcyc0
  change forwardSteps k0 ≥ 2 at hstep_i
  change cycleHigherCount d k0 = 1 at hh1_0
  -- Split d = d' + 1; since forwardSteps k0 ≥ 2 and cycleHigherCount d k0 = 1,
  -- all remaining d' steps are L₁!
  cases d with
  | zero => omega
  | succ d' =>
    have hrest0 : cycleHigherCount d' (forwardK k0) = 0 := by
      simp only [cycleHigherCount, hstep_i, ↓reduceIte] at hh1_0
      omega
    rcases zero_higher_step_stats d' (forwardK k0) hrest0 with ⟨hM_rest, hN_rest, hNum_rest, hDen_rest⟩
    let n := forwardSteps k0
    let M := cycleM (d' + 1) k0
    have hM_eq : M = n + d' := by
      change forwardSteps k0 + cycleM d' (forwardK k0) = n + d'
      rw [hM_rest]
    have hN_eq : cycleHigherDepthSum (d' + 1) k0 = n := by
      simp only [cycleHigherDepthSum, hstep_i, ↓reduceIte, hN_rest, Nat.add_zero]; rfl
    have hne1 : forwardSteps k0 ≠ 1 := by omega
    have hNum_eq : cycleNum (d' + 1) k0 = 2 ^ (n - 1) := by
      simp only [cycleNum, stepNum, hne1, ↓reduceIte, hNum_rest, Nat.mul_one]; rfl
    have hDen_eq : cycleDen (d' + 1) k0 = 2 ^ (n - 1) - 1 := by
      simp only [cycleDen, stepDen, hne1, ↓reduceIte, hDen_rest, Nat.mul_one]; rfl
    -- Apply Theorem 35 (single_Ln_cycle_baker_bound) and Theorem 38a (L1 contraction)
    rcases dfloor_cycle_product_bound (d := d' + 1) (by omega) hk0 hcyc0 with
      ⟨_, F, _, hFm, _, _, hexp, _, hprod⟩
    change F.m = M at hFm
    rw [hNum_eq, hDen_eq] at hprod
    have hL1 := dfloor_cycle_L1_contraction (d := d' + 1) (by omega) hk0 hcyc0
    rw [hN_eq, hh1_0] at hL1
    have hbaker : 2 ^ (n - 1) * (2 ^ F.a - 3 ^ M) < 2 ^ F.a := by
      rw [← hFm]
      have h2ge : 2 ^ (n - 1) ≥ 2 := by
        have : n - 1 = 1 + (n - 2) := by omega
        rw [this, Nat.pow_add]
        have hp : 2 ^ (n - 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
        omega
      have h1 : 2 ^ F.a * (2 ^ (n - 1) - 1) + 2 ^ F.a = 2 ^ (n - 1) * 2 ^ F.a := by
        have : 2 ^ (n - 1) - 1 + 1 = 2 ^ (n - 1) := by omega
        calc 2 ^ F.a * (2 ^ (n - 1) - 1) + 2 ^ F.a
            = 2 ^ F.a * (2 ^ (n - 1) - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = 2 ^ (n - 1) * 2 ^ F.a := by rw [this, Nat.mul_comm]
      have h2 : 2 ^ (n - 1) * (2 ^ F.a - 3 ^ F.m) + 3 ^ F.m * 2 ^ (n - 1) = 2 ^ (n - 1) * 2 ^ F.a := by
        rw [Nat.mul_comm (3 ^ F.m) (2 ^ (n - 1)), ← Nat.mul_add]
        congr 1; omega
      omega
    have hexpM : 3 ^ M < 2 ^ F.a := by rw [← hFm]; exact hexp
    have hMle : M ≤ 283 := hRhin M F.a n (by omega) hstep_i (by omega) hexpM hL1 hbaker
    have hclass := h1_small_M_classification (by omega) hMle hstep_i (by omega) hexpM hL1 hbaker
    rcases hclass with ⟨hM2, hn2⟩ | ⟨hM3, hn2 | hn3⟩ | ⟨hM5, hn3 | hn4 | hn5⟩
    · have hd0 : d' = 0 := by omega
      subst hd0
      exact no_h1_cycle_M2 hk0 hn2 (by simpa [iter] using hcyc0)
    · have hd1 : d' = 1 := by omega
      subst hd1
      have hs1 : forwardSteps (forwardK k0) = 1 := by
        simp only [cycleHigherCount] at hrest0
        have hpos := forwardSteps_pos (forwardK k0)
        by_cases hge : forwardSteps (forwardK k0) ≥ 2
        · simp only [hge, ↓reduceIte] at hrest0; omega
        · omega
      exact no_h1_cycle_M3 hk0 hn2 hs1 (by simpa [iter] using hcyc0)
    · have hd0 : d' = 0 := by omega
      subst hd0
      exact no_h1_cycle_M3_n3 hk0 hn3 (by simpa [iter] using hcyc0)
    · have hd2 : d' = 2 := by omega
      subst hd2
      have hs1 : forwardSteps (forwardK k0) = 1 := by
        simp only [cycleHigherCount] at hrest0
        have hpos := forwardSteps_pos (forwardK k0)
        by_cases hge : forwardSteps (forwardK k0) ≥ 2
        · simp only [hge, ↓reduceIte] at hrest0; omega
        · omega
      have hs2 : forwardSteps (forwardK (forwardK k0)) = 1 := by
        simp only [cycleHigherCount] at hrest0
        have hpos := forwardSteps_pos (forwardK (forwardK k0))
        by_cases hge : forwardSteps (forwardK (forwardK k0)) ≥ 2
        · simp only [hge, ↓reduceIte] at hrest0; omega
        · omega
      exact no_h1_cycle_M5 hk0 hn3 hs1 hs2 (by simpa [iter] using hcyc0)
    · have hd1 : d' = 1 := by omega
      subst hd1
      have hs1 : forwardSteps (forwardK k0) = 1 := by
        simp only [cycleHigherCount] at hrest0
        have hpos := forwardSteps_pos (forwardK k0)
        by_cases hge : forwardSteps (forwardK k0) ≥ 2
        · simp only [hge, ↓reduceIte] at hrest0; omega
        · omega
      exact no_h1_cycle_M5_n4 hk0 hn4 hs1 (by simpa [iter] using hcyc0)
    · have hd0 : d' = 0 := by omega
      subst hd0
      exact no_h1_cycle_M5_n5 hk0 hn5 (by simpa [iter] using hcyc0)

end CollatzLean
