/-!
# CollatzLean.Barrier

Formalization of **Conjecture 29 (The `-1/3` Barrier / Shrinking Sign Theorem)**:

Every achievable `k`-CC reverse map `F(k) = (2^a * k + h) / 3^m` satisfies
$$F\!\left(-\frac{1}{3}\right) < -\frac{1}{3} \quad \Longleftrightarrow \quad 3 h < 2^a - 3^m.$$

From this single invariant we prove:
1. **Composition invariance (`compose_barrier`)**: if `f₁` and `f₂` satisfy the barrier,
   so does `f₂ ∘ f₁`.
2. **Primitive bound (`primitive_barrier`)**: every primitive reverse map arising from
   `C^m(8k' + 1) = 2^s k + u ∈ L₁(k)` satisfies the barrier.
3. **Shrinking sign theorem (`shrinking_neg_const`, `shrinking_strictly_decreases`)**:
   every shrinking composition (`2^a < 3^m`) has `h < 0` and satisfies `F(k) < k` for all `k ≥ 0`.
4. **Cycle constraint (`cycle_must_be_expanding`)**: any non-trivial `k`-CC cycle (`k > 0`)
   must come from an expanding composition (`2^a > 3^m`) with `h < 0`.
-/

namespace CollatzLean

/-- An affine `k`-CC reverse map `F(k) = (2^a * k + h) / 3^m`. -/
structure ReverseMap where
  a : Nat
  h : Int
  m : Nat
  deriving Repr, DecidableEq

namespace ReverseMap

/-- Composition `(f₂ ∘ f₁)(k) = (2^(a₁+a₂) * k + (2^a₂ * h₁ + 3^m₁ * h₂)) / 3^(m₁+m₂)`. -/
def compose (f2 f1 : ReverseMap) : ReverseMap where
  a := f1.a + f2.a
  h := ((2 ^ f2.a : Nat) : Int) * f1.h + ((3 ^ f1.m : Nat) : Int) * f2.h
  m := f1.m + f2.m

/-- The `-1/3` Barrier condition: `F(-1/3) < -1/3`, cleared of denominators as
    `3 * h < 2^a - 3^m`. -/
def SatisfiesBarrier (f : ReverseMap) : Prop :=
  3 * f.h < ((2 ^ f.a : Nat) : Int) - ((3 ^ f.m : Nat) : Int)

/-- Helper: `2^n` is strictly positive as an integer. -/
private theorem two_pow_pos (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  have h : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  omega

/-- Helper: `3^n` is strictly positive as an integer. -/
private theorem three_pow_pos (n : Nat) : (0 : Int) < ((3 ^ n : Nat) : Int) := by
  have h : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)
  omega

/-- **Composition Invariance**: If `f₁` and `f₂` both satisfy the `-1/3` barrier,
    then their composition `f₂ ∘ f₁` also satisfies the `-1/3` barrier. -/
theorem compose_barrier {f1 f2 : ReverseMap}
    (hb1 : f1.SatisfiesBarrier) (hb2 : f2.SatisfiesBarrier) :
    (f2.compose f1).SatisfiesBarrier := by
  unfold SatisfiesBarrier compose at *
  dsimp only
  let g1 : Int := ((2 ^ f1.a : Nat) : Int)
  let g2 : Int := ((2 ^ f2.a : Nat) : Int)
  let j1 : Int := ((3 ^ f1.m : Nat) : Int)
  let j2 : Int := ((3 ^ f2.m : Nat) : Int)
  have hg2 : 0 < g2 := two_pow_pos f2.a
  have hj1 : 0 < j1 := three_pow_pos f1.m
  -- Multiply `hb1` by `g2 > 0` and `hb2` by `j1 > 0`.
  have h1 : g2 * (3 * f1.h) < g2 * (g1 - j1) := Int.mul_lt_mul_of_pos_left hb1 hg2
  have h2 : j1 * (3 * f2.h) < j1 * (g2 - j2) := Int.mul_lt_mul_of_pos_left hb2 hj1
  -- Rewrite powers of 2 and 3 in the goal as products `g1 * g2` and `j1 * j2`.
  have hpow2 : ((2 ^ (f1.a + f2.a) : Nat) : Int) = g1 * g2 := by
    rw [Nat.pow_add, Int.natCast_mul]
  have hpow3 : ((3 ^ (f1.m + f2.m) : Nat) : Int) = j1 * j2 := by
    rw [Nat.pow_add, Int.natCast_mul]
  rw [hpow2, hpow3]
  -- Adding `h1` and `h2` cancels the cross term `g2 * j1` identically!
  have hsum : g2 * (3 * f1.h) + j1 * (3 * f2.h) < g2 * (g1 - j1) + j1 * (g2 - j2) :=
    Int.add_lt_add h1 h2
  have hlhs : 3 * (g2 * f1.h + j1 * f2.h) = g2 * (3 * f1.h) + j1 * (3 * f2.h) := by
    rw [Int.mul_add]
    have e1 : 3 * (g2 * f1.h) = g2 * (3 * f1.h) := by
      rw [← Int.mul_assoc, Int.mul_comm 3 g2, Int.mul_assoc]
    have e2 : 3 * (j1 * f2.h) = j1 * (3 * f2.h) := by
      rw [← Int.mul_assoc, Int.mul_comm 3 j1, Int.mul_assoc]
    rw [e1, e2]
  have hrhs : g2 * (g1 - j1) + j1 * (g2 - j2) = g1 * g2 - j1 * j2 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_comm g2 g1, Int.mul_comm j1 g2]
    omega
  change 3 * (g2 * f1.h + j1 * f2.h) < g1 * g2 - j1 * j2
  rw [hlhs, ← hrhs]
  exact hsum

/-- **Inductive Collatz Constant Lower Bound**:
    For an `m`-step odd Collatz trajectory with 2-adic valuations `v₁, ..., vₘ`
    (`v₁ ≥ 2` and `vᵢ ≥ 1` for `i ≥ 2`), let `A = v₁ + ... + vₘ` and let `cₘ` be the
    exact affine constant in `C^m(x) = (3^m x + cₘ) / 2^A`.
    We model the trajectory step-by-step by starting at `m = 1` (`c₁ = 1, A₁ = v₁ ≥ 2`)
    and extending by one step with `v ≥ 1`: `c' = 3 * c + 2^A`, `A' = A + v`. -/
inductive TrajectoryBound : Nat → Nat → Nat → Prop where
  | base (v1 : Nat) (hv1 : v1 ≥ 2) :
      TrajectoryBound 1 v1 1
  | step {m A c : Nat} (v : Nat) (hv : v ≥ 1) (ht : TrajectoryBound m A c) :
      TrajectoryBound (m + 1) (A + v) (3 * c + 2 ^ A)

/-- Every trajectory starting with `v₁ ≥ 2` and `vᵢ ≥ 1` satisfies
    `A ≥ m + 1` and `c + 4 * 2^(m - 1) ≥ 5 * 3^(m - 1)` (i.e. `c ≥ 5 * 3^(m-1) - 4 * 2^(m-1)`). -/
theorem trajectory_lower_bound {m A c : Nat} (ht : TrajectoryBound m A c) :
    m ≥ 1 ∧ A ≥ m + 1 ∧ c + 4 * 2 ^ (m - 1) ≥ 5 * 3 ^ (m - 1) := by
  induction ht with
  | base v1 hv1 =>
    -- At `m = 1`: `A = v1 ≥ 2 = 1 + 1`, and `1 + 4 * 1 = 5 ≥ 5 * 1`.
    refine ⟨by omega, by omega, ?_⟩
    simp
  | @step m A c v hv _ ih =>
    rcases ih with ⟨hm, hA, hc⟩
    refine ⟨by omega, by omega, ?_⟩
    -- Need: `(3 * c + 2^A) + 4 * 2^m ≥ 5 * 3^m`.
    -- From `ih`: `3 * c + 12 * 2^(m-1) ≥ 15 * 3^(m-1) = 5 * 3^m`, and `2^A ≥ 2^(m+1) = 2 * 2^m`.
    have hpow2_le : 2 ^ (m + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by decide : 0 < 2) hA
    have hm_sub : m - 1 + 1 = m := by omega
    have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
      calc 3 ^ m = 3 ^ (m - 1 + 1) := by rw [hm_sub]
        _        = 3 ^ (m - 1) * 3 := Nat.pow_succ 3 (m - 1)
        _        = 3 * 3 ^ (m - 1) := Nat.mul_comm _ _
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      calc 2 ^ m = 2 ^ (m - 1 + 1) := by rw [hm_sub]
        _        = 2 ^ (m - 1) * 2 := Nat.pow_succ 2 (m - 1)
        _        = 2 * 2 ^ (m - 1) := Nat.mul_comm _ _
    have h2mp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    -- Simplify `m + 1 - 1 = m` and let `omega` close the linear combination.
    simp only [Nat.add_sub_cancel]
    omega

/-- **Primitive Barrier Theorem**:
    Any primitive `k`-CC reverse map `f = (2^a k + h) / 3^m` arising from an `m`-step
    trajectory `C^m(8k' + 1) = 2^s k + u ∈ L₁(k)` (with `s ≥ 3`, `24 * u < 5 * 2^s`,
    `a = A + s - 3`, and `8 * h = 2^A * u - c - 3^m`) satisfies the `-1/3` barrier. -/
theorem primitive_barrier {m A c s u : Nat} {h : Int}
    (ht : TrajectoryBound m A c)
    (hs : s ≥ 3)
    (hu : 24 * u < 5 * 2 ^ s)
    (hh : 8 * h = ((2 ^ A * u : Nat) : Int) - ((c : Nat) : Int) - ((3 ^ m : Nat) : Int)) :
    SatisfiesBarrier ⟨A + s - 3, h, m⟩ := by
  unfold SatisfiesBarrier
  dsimp only
  rcases trajectory_lower_bound ht with ⟨hm, hA, hc⟩
  -- Key integer inequalities:
  -- 1. `2^(A + s - 3) * 8 = 2^A * 2^s` (since `s ≥ 3`).
  have hg_mul8 : 2 ^ (A + s - 3) * 8 = 2 ^ A * 2 ^ s := by
    have hexp : A + s - 3 + 3 = A + s := by omega
    calc 2 ^ (A + s - 3) * 8
        = 2 ^ (A + s - 3) * 2 ^ 3 := by rfl
      _ = 2 ^ (A + s - 3 + 3)     := (Nat.pow_add 2 _ 3).symm
      _ = 2 ^ (A + s)             := by rw [hexp]
      _ = 2 ^ A * 2 ^ s           := Nat.pow_add 2 A s
  -- 2. `3 * (2^A * u) < 5 * 2^(A + s - 3)` (from `24 * u < 5 * 2^s`).
  have hu_scaled : 2 ^ A * (24 * u) < 2 ^ A * (5 * 2 ^ s) :=
    Nat.mul_lt_mul_of_pos_left hu (Nat.pow_pos (by decide : 0 < 2))
  have h3u : 3 * (2 ^ A * u) < 5 * 2 ^ (A + s - 3) := by
    -- Multiply by 8: `24 * (2^A * u) < 5 * (2^A * 2^s) = 40 * 2^(A + s - 3)`.
    have h1 : 2 ^ A * (24 * u) = 8 * (3 * (2 ^ A * u)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ A) 24, Nat.mul_assoc]
      have : 24 * (2 ^ A * u) = 8 * (3 * (2 ^ A * u)) := by omega
      exact this
    have h2 : 2 ^ A * (5 * 2 ^ s) = 8 * (5 * 2 ^ (A + s - 3)) := by
      have : 2 ^ A * (5 * 2 ^ s) = 5 * (2 ^ A * 2 ^ s) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ A) 5, Nat.mul_assoc]
      rw [this, ← hg_mul8]
      omega
    omega
  -- 3. `2^(m + 1) ≤ 2^(A + s - 3)` (since `A ≥ m + 1` and `s ≥ 3`).
  have hg_lower : 2 ^ (m + 1) ≤ 2 ^ (A + s - 3) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  -- 4. Exact cancellation: `3 * c + 3 * 2^(A + s - 3) ≥ 5 * 3^m`.
  have hm_sub : m - 1 + 1 = m := by omega
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    calc 3 ^ m = 3 ^ (m - 1 + 1) := by rw [hm_sub]
      _        = 3 ^ (m - 1) * 3 := Nat.pow_succ 3 (m - 1)
      _        = 3 * 3 ^ (m - 1) := Nat.mul_comm _ _
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ (m - 1 + 1) := by rw [hm_sub]
      _        = 2 ^ (m - 1) * 2 := Nat.pow_succ 2 (m - 1)
      _        = 2 * 2 ^ (m - 1) := Nat.mul_comm _ _
  have h2mp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  -- Now `omega` combines `hh`, `h3u`, `hc`, `hg_lower`, `h3m`, `h2m`, `h2mp1` directly!
  omega

/-- **Corollary 1 (Shrinking Sign Theorem)**:
    Every shrinking map (`2^a < 3^m`) satisfying the `-1/3` barrier has `h < 0`. -/
theorem shrinking_neg_const {f : ReverseMap}
    (hb : f.SatisfiesBarrier) (hshrink : 2 ^ f.a < 3 ^ f.m) :
    f.h < 0 := by
  unfold SatisfiesBarrier at hb
  omega

/-- **Corollary 2 (Zero-Threshold Shrinking)**:
    Every shrinking map (`2^a < 3^m`) satisfying the `-1/3` barrier maps every `k ≥ 0`
    strictly downward: `2^a * k + h < 3^m * k` (i.e. `F(k) < k` for all `k ≥ 0`). -/
theorem shrinking_strictly_decreases {f : ReverseMap}
    (hb : f.SatisfiesBarrier) (hshrink : 2 ^ f.a < 3 ^ f.m) (k : Int) (hk : 0 ≤ k) :
    ((2 ^ f.a : Nat) : Int) * k + f.h < ((3 ^ f.m : Nat) : Int) * k := by
  have hh : f.h < 0 := shrinking_neg_const hb hshrink
  have hdiff : ((2 ^ f.a : Nat) : Int) ≤ ((3 ^ f.m : Nat) : Int) := by omega
  have hmul : ((2 ^ f.a : Nat) : Int) * k ≤ ((3 ^ f.m : Nat) : Int) * k :=
    Int.mul_le_mul_of_nonneg_right hdiff hk
  omega

/-- **Corollary 3 (Cycle Slope Constraint)**:
    If a map satisfying the `-1/3` barrier has a fixed point at an integer `k ≥ 0`
    (`2^a * k + h = 3^m * k`), then it must be expanding (`2^a > 3^m`).
    Moreover, if `k > 0`, then `h < 0`. -/
theorem cycle_must_be_expanding {f : ReverseMap}
    (hb : f.SatisfiesBarrier) {k : Int} (hk : 0 ≤ k)
    (hfix : ((2 ^ f.a : Nat) : Int) * k + f.h = ((3 ^ f.m : Nat) : Int) * k) :
    3 ^ f.m < 2 ^ f.a ∧ (0 < k → f.h < 0) := by
  have hexp : 3 ^ f.m < 2 ^ f.a := by
    cases Nat.lt_or_ge (3 ^ f.m) (2 ^ f.a) with
    | inl hlt => exact hlt
    | inr hle' =>
      -- If `2^a ≤ 3^m`, then `SatisfiesBarrier` gives `3 * h < 2^a - 3^m ≤ 0`, so `h < 0`.
      unfold SatisfiesBarrier at hb
      have hh : f.h < 0 := by omega
      have hmul : ((2 ^ f.a : Nat) : Int) * k ≤ ((3 ^ f.m : Nat) : Int) * k :=
        Int.mul_le_mul_of_nonneg_right (by omega) hk
      omega
  refine ⟨hexp, fun hkpos => ?_⟩
  have hlt : ((3 ^ f.m : Nat) : Int) * k < ((2 ^ f.a : Nat) : Int) * k :=
    Int.mul_lt_mul_of_pos_right (by omega) hkpos
  omega

end ReverseMap

end CollatzLean
