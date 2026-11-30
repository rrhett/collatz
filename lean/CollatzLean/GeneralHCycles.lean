import CollatzLean.H2Cycles

/-!
# CollatzLean.GeneralHCycles

Formalization of **Theorem 40 (Universal $h$-Step Exponential Cycle Bound)** and
**Corollary 40a (No $h = 3$ Cycles in $k$-CC)**:

1. **Backward $k$-Propagation (`backward_k_prop`)**:
   Along any `len` steps of `forwardK` starting from `u`, with
   `P = cycleHigherDepthSum len u - cycleHigherCount len u`,
   `2^P * iter forwardK len u ≤ 3^P * u` (all `L₁` steps contribute `0` to `P`).
2. **Multi-Step Valley-Coupled Drop Bound (`valley_coupled_multi_step_bound`)**:
   If `k₀ → k₀'` is an `L_{n₀}` step (`n₀ ≥ 2`), `3^(P + 1) * k₀' ≥ 2^P * (2^(n_j - 1) - 1)`,
   `Q = n₀ + P`, `T = Q + n_j`, and `2^T > 2^(Q + 1) + 3^Q`, then
   `(2^T - 2^(Q + 1) - 3^Q) * (2^a₀ * k₀') < (2^T - 2^(Q + 1)) * (3^n₀ * k₀)`.
3. **Theorem 40 (`dfloor_cycle_general_h_bound`)**:
   For **every** non-trivial `d`-floor cycle (`d ≥ 1`, `k > 0`, `iter forwardK d k = k`)
   with `h = cycleHigherCount d k ≥ 1`, `M = cycleM d k`, `N = cycleHigherDepthSum d k`,
   and ANY `x ≥ 2` with `(27^h - 17^h) * x ≤ 10 * 17^(h - 1) * N` (using `3^17 < 2^27`):
   `3^M < 2^F.a ∧ 2^(2*M - N - h) < 3^(M - h) ∧ 2^F.a * (2^(x - 1) - 1)^h < 3^M * (2^(x - 1))^h`.
   For every fixed `h ≥ 1`, this yields an explicit exponential upper bound on
   `2^A / 3^M - 1` in `M`, so Rhin (1987) / Baker's theorem immediately implies
   only finitely many cycle lengths `M ≤ M_max(h)` can exist, for arbitrarily many `L₁` steps.
4. **Corollary 40a (`no_h3_cycle_of_baker_bound`)**:
   Combining Theorem 40 at `h = 3`, unconditional `OrbitOddLowerBound 640`, and
   fast iterative verification `checkH3UpTo_1928` eliminates **all** `h = 3` cycles
   (modulo Rhin 1987's `M ≤ 1928` bound), with **no** external `x_min` assumption.
-/

namespace CollatzLean

/-! ### 1. Backward `k`-Propagation Along `len` Steps of `forwardK` -/

/-- Along any `len` steps of `forwardK` starting from `u`, letting
    `P = cycleHigherDepthSum len u - cycleHigherCount len u`:
    `2^P * iter forwardK len u ≤ 3^P * u`.
    (All `L₁` steps contribute `0` to `P` and contract `k`.) -/
theorem backward_k_prop : ∀ len u : Nat,
    2 ^ (cycleHigherDepthSum len u - cycleHigherCount len u) * iter forwardK len u ≤
      3 ^ (cycleHigherDepthSum len u - cycleHigherCount len u) * u := by
  intro len
  induction len with
  | zero => intro u; simp [cycleHigherDepthSum, cycleHigherCount, iter]
  | succ len ih =>
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      rw [iter_forwardK_zero, Nat.mul_zero]
      exact Nat.zero_le _
    · have hu_pos : u ≥ 1 := by omega
      have hih := ih (forwardK u)
      have h2hc := two_mul_higherCount_le_higherDepthSum len (forwardK u)
      by_cases hs1 : forwardSteps u = 1
      · have hnot : ¬ (forwardSteps u ≥ 2) := by omega
        have hstep : forwardK u ≤ u := by
          have h := forwardK_one_step_L1_le hs1; omega
        have hexp : cycleHigherDepthSum (len + 1) u - cycleHigherCount (len + 1) u =
            cycleHigherDepthSum len (forwardK u) - cycleHigherCount len (forwardK u) := by
          change ((if forwardSteps u ≥ 2 then forwardSteps u else 0) +
              cycleHigherDepthSum len (forwardK u)) -
            ((if forwardSteps u ≥ 2 then 1 else 0) + cycleHigherCount len (forwardK u)) = _
          simp only [hnot, ↓reduceIte, Nat.zero_add]
        rw [hexp, iter_succ]
        exact Nat.le_trans hih (Nat.mul_le_mul_left _ hstep)
      · have hn2 : forwardSteps u ≥ 2 := by have := forwardSteps_pos u; omega
        have hstep : 2 ^ (forwardSteps u - 1) * forwardK u ≤ 3 ^ (forwardSteps u - 1) * u :=
          Nat.le_of_lt (forwardK_one_step_Ln_lt hn2 hu_pos)
        have hexp : cycleHigherDepthSum (len + 1) u - cycleHigherCount (len + 1) u =
            (forwardSteps u - 1) +
              (cycleHigherDepthSum len (forwardK u) - cycleHigherCount len (forwardK u)) := by
          change ((if forwardSteps u ≥ 2 then forwardSteps u else 0) +
              cycleHigherDepthSum len (forwardK u)) -
            ((if forwardSteps u ≥ 2 then 1 else 0) + cycleHigherCount len (forwardK u)) = _
          simp only [hn2, ↓reduceIte]
          omega
        rw [hexp, iter_succ, Nat.pow_add 2, Nat.pow_add 3]
        have h1 := Nat.mul_le_mul_left (2 ^ (forwardSteps u - 1)) hih
        have h2 := Nat.mul_le_mul_left (3 ^ (cycleHigherDepthSum len (forwardK u) -
            cycleHigherCount len (forwardK u))) hstep
        have e1 : 2 ^ (forwardSteps u - 1) *
            2 ^ (cycleHigherDepthSum len (forwardK u) - cycleHigherCount len (forwardK u)) *
            iter forwardK len (forwardK u) =
            2 ^ (forwardSteps u - 1) *
            (2 ^ (cycleHigherDepthSum len (forwardK u) - cycleHigherCount len (forwardK u)) *
              iter forwardK len (forwardK u)) := by ac_rfl
        have e2 : 2 ^ (forwardSteps u - 1) *
            (3 ^ (cycleHigherDepthSum len (forwardK u) - cycleHigherCount len (forwardK u)) *
              forwardK u) =
            3 ^ (cycleHigherDepthSum len (forwardK u) - cycleHigherCount len (forwardK u)) *
            (2 ^ (forwardSteps u - 1) * forwardK u) := by ac_rfl
        have e3 : 3 ^ (cycleHigherDepthSum len (forwardK u) - cycleHigherCount len (forwardK u)) *
            (3 ^ (forwardSteps u - 1) * u) =
            3 ^ (forwardSteps u - 1) *
            3 ^ (cycleHigherDepthSum len (forwardK u) - cycleHigherCount len (forwardK u)) * u := by
          ac_rfl
        omega

/-! ### 2. Multi-Step Valley-Coupled Drop Bound -/

/-- **Multi-Step Valley-Coupled Drop Bound**:
    If `k₀ → k₀'` is an `L_{n₀}` step (`n₀ ≥ 2`), `3^(P + 1) * k₀' ≥ 2^P * (2^(n_j - 1) - 1)`,
    `Q = n₀ + P`, `T = Q + n_j`, and `2^T > 2^(Q + 1) + 3^Q`, then:
    `(2^T - 2^(Q + 1) - 3^Q) * (2^a₀ * k₀') < (2^T - 2^(Q + 1)) * (3^n₀ * k₀)`. -/
theorem valley_coupled_multi_step_bound {k0 P nj t d : Nat}
    (hn0 : forwardSteps k0 ≥ 2) (hnj : nj ≥ 2) (hd : d ≤ 1)
    (hprop : 3 ^ (P + 1) * forwardK k0 ≥ 2 ^ P * (2 ^ (nj - 1) - 1))
    (hD_pos : 2 ^ (forwardSteps k0 + P + nj) >
      2 ^ (forwardSteps k0 + P + 1) + 3 ^ (forwardSteps k0 + P))
    (hlin : ((3 ^ forwardSteps k0 : Nat) : Int) * (k0 : Int) =
      ((2 ^ (forwardSteps k0 + 1 + d) * 4 ^ t : Nat) : Int) * ((forwardK k0 : Nat) : Int) +
      (((2 ^ (forwardSteps k0 - 1 + d) * 4 ^ t : Nat) : Int) -
        ((3 ^ (forwardSteps k0 - 2) * (4 ^ t + 2) : Nat) : Int))) :
    (2 ^ (forwardSteps k0 + P + nj) - 2 ^ (forwardSteps k0 + P + 1) - 3 ^ (forwardSteps k0 + P)) *
      (2 ^ (forwardSteps k0 + 1 + d + 2 * t) * forwardK k0) <
    (2 ^ (forwardSteps k0 + P + nj) - 2 ^ (forwardSteps k0 + P + 1)) *
      (3 ^ forwardSteps k0 * k0) := by
  let n0 := forwardSteps k0
  let Q := n0 + P
  let T := Q + nj
  let D := 2 ^ T - 2 ^ (Q + 1) - 3 ^ Q
  change n0 ≥ 2 at hn0
  change 2 ^ T > 2 ^ (Q + 1) + 3 ^ Q at hD_pos
  change ((3 ^ n0 : Nat) : Int) * (k0 : Int) =
    ((2 ^ (n0 + 1 + d) * 4 ^ t : Nat) : Int) * ((forwardK k0 : Nat) : Int) +
    (((2 ^ (n0 - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n0 - 2) * (4 ^ t + 2) : Nat) : Int)) at hlin
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h2nd_pos : 0 < 2 ^ (n0 - 1 + d) * 4 ^ t :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) h4t
  have h2a : 2 ^ (n0 + 1 + d + 2 * t) = 2 ^ (n0 + 1 + d) * 4 ^ t := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4, Nat.pow_add]
  have h3nm1 : 3 ^ (n0 - 1) = 3 * 3 ^ (n0 - 2) := by
    have : n0 - 1 = 1 + (n0 - 2) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  -- Step 1: 2^a * k0' < 3^n0 * k0 + 3^(n0 - 1) * 4^t
  have hstep1 : 2 ^ (n0 + 1 + d + 2 * t) * forwardK k0 < 3 ^ n0 * k0 + 3 ^ (n0 - 1) * 4 ^ t := by
    have hlt_raw : 2 ^ (n0 + 1 + d) * 4 ^ t * forwardK k0 <
        3 ^ n0 * k0 + 3 ^ (n0 - 2) * (4 ^ t + 2) := by
      have hI : ((2 ^ (n0 + 1 + d) * 4 ^ t * forwardK k0 : Nat) : Int) <
          ((3 ^ n0 * k0 + 3 ^ (n0 - 2) * (4 ^ t + 2) : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul (2 ^ (n0 + 1 + d) * 4 ^ t) (forwardK k0),
            Int.natCast_mul (3 ^ n0) k0]
        omega
      exact Int.ofNat_lt.mp hI
    have h4t2 : 4 ^ t + 2 ≤ 3 * 4 ^ t := by omega
    have hle_rhs : 3 ^ (n0 - 2) * (4 ^ t + 2) ≤ 3 ^ (n0 - 1) * 4 ^ t := by
      rw [h3nm1]
      have h1 := Nat.mul_le_mul_left (3 ^ (n0 - 2)) h4t2
      have e : 3 ^ (n0 - 2) * (3 * 4 ^ t) = 3 * 3 ^ (n0 - 2) * 4 ^ t := by ac_rfl
      omega
    rw [h2a]; omega
  -- Step 2: (2^T - 2^(Q + 1)) * 4^t ≤ 3^(P + 1) * (2^a * k0')
  have hstep2 : (2 ^ T - 2 ^ (Q + 1)) * 4 ^ t ≤
      3 ^ (P + 1) * (2 ^ (n0 + 1 + d + 2 * t) * forwardK k0) := by
    have h2ge : 2 ^ (n0 + 1) ≤ 2 ^ (n0 + 1 + d) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h1 := Nat.mul_le_mul_left (2 ^ (n0 + 1) * 4 ^ t) hprop
    have h2T_eq : 2 ^ (n0 + 1) * 2 ^ P * 2 ^ (nj - 1) = 2 ^ T := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h2Q1_eq : 2 ^ (n0 + 1) * 2 ^ P = 2 ^ (Q + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have eL : 2 ^ (n0 + 1) * 4 ^ t * (2 ^ P * (2 ^ (nj - 1) - 1)) =
        (2 ^ T - 2 ^ (Q + 1)) * 4 ^ t := by
      calc 2 ^ (n0 + 1) * 4 ^ t * (2 ^ P * (2 ^ (nj - 1) - 1))
          = (2 ^ (n0 + 1) * 2 ^ P * (2 ^ (nj - 1) - 1)) * 4 ^ t := by ac_rfl
        _ = (2 ^ (n0 + 1) * 2 ^ P * 2 ^ (nj - 1) - 2 ^ (n0 + 1) * 2 ^ P) * 4 ^ t := by
            rw [Nat.mul_sub, Nat.mul_one]
        _ = (2 ^ T - 2 ^ (Q + 1)) * 4 ^ t := by rw [h2T_eq, h2Q1_eq]
    have eR : 2 ^ (n0 + 1) * 4 ^ t * (3 ^ (P + 1) * forwardK k0) =
        3 ^ (P + 1) * (2 ^ (n0 + 1) * 4 ^ t * forwardK k0) := by ac_rfl
    rw [eL, eR] at h1
    have h2a_le : 2 ^ (n0 + 1) * 4 ^ t * forwardK k0 ≤ 2 ^ (n0 + 1 + d + 2 * t) * forwardK k0 := by
      rw [h2a]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2ge)
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2a_le)
  -- Step 3: D * 4^t < 3^(Q + 1) * k0
  have hD4t : D * 4 ^ t < 3 ^ (Q + 1) * k0 := by
    have h3P1_pos : 0 < 3 ^ (P + 1) := Nat.pow_pos (by decide : 0 < 3)
    have hlt3 := Nat.mul_lt_mul_of_pos_left hstep1 h3P1_pos
    have hcomb : (2 ^ T - 2 ^ (Q + 1)) * 4 ^ t < 3 ^ (P + 1) * (3 ^ n0 * k0 + 3 ^ (n0 - 1) * 4 ^ t) :=
      Nat.lt_of_le_of_lt hstep2 hlt3
    have e_rhs : 3 ^ (P + 1) * (3 ^ n0 * k0 + 3 ^ (n0 - 1) * 4 ^ t) =
        3 ^ (Q + 1) * k0 + 3 ^ Q * 4 ^ t := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      have e1 : P + 1 + n0 = Q + 1 := by omega
      have e2 : P + 1 + (n0 - 1) = Q := by omega
      rw [e1, e2]
    rw [e_rhs] at hcomb
    have e_D : D * 4 ^ t + 3 ^ Q * 4 ^ t = (2 ^ T - 2 ^ (Q + 1)) * 4 ^ t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  -- Step 4: Multiply hstep1 by D > 0 and substitute D * 4^t < 3^(Q + 1) * k0
  have hD_gt0 : 0 < D := by omega
  have hmulD := Nat.mul_lt_mul_of_pos_left hstep1 hD_gt0
  rw [Nat.mul_add] at hmulD
  have h3p : 0 < 3 ^ (n0 - 1) := Nat.pow_pos (by decide : 0 < 3)
  have hsub : D * (3 ^ (n0 - 1) * 4 ^ t) < 3 ^ Q * (3 ^ n0 * k0) := by
    have h1 := Nat.mul_lt_mul_of_pos_left hD4t h3p
    have eL : 3 ^ (n0 - 1) * (D * 4 ^ t) = D * (3 ^ (n0 - 1) * 4 ^ t) := by ac_rfl
    have eR : 3 ^ (n0 - 1) * (3 ^ (Q + 1) * k0) = 3 ^ Q * (3 ^ n0 * k0) := by
      have hexp : 3 ^ (n0 - 1) * 3 ^ (Q + 1) = 3 ^ Q * 3 ^ n0 := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [← Nat.mul_assoc, hexp, Nat.mul_assoc]
    rw [eL, eR] at h1
    exact h1
  have e_final : D * (3 ^ n0 * k0) + 3 ^ Q * (3 ^ n0 * k0) =
      (2 ^ T - 2 ^ (Q + 1)) * (3 ^ n0 * k0) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  change D * (2 ^ (n0 + 1 + d + 2 * t) * forwardK k0) < (2 ^ T - 2 ^ (Q + 1)) * (3 ^ n0 * k0)
  omega

/-! ### 3. Pure-Integer Pigeonhole Coupling (`3^17 < 2^27`) & Theorem 40 -/

private theorem three_pow_17_lt_two_pow_27 : 3 ^ 17 < 2 ^ 27 := by decide

/-- If `2^T < 2^x * 3^Q`, then `17 * T < 17 * x + 27 * Q`. -/
theorem exp_ineq_17_27 {T x Q : Nat} (hlt : 2 ^ T < 2 ^ x * 3 ^ Q) :
    17 * T < 17 * x + 27 * Q := by
  rcases Nat.lt_or_ge (17 * T) (17 * x + 27 * Q) with h | hge
  · exact h
  · exfalso
    have hpow17 : (2 ^ T) ^ 17 < (2 ^ x * 3 ^ Q) ^ 17 := by
      have hpos : ∀ a b : Nat, a < b → a ^ 17 < b ^ 17 := by
        intro a b hab
        have hstep : ∀ k : Nat, a < b → a ^ (k + 1) < b ^ (k + 1) := by
          intro k hlt_ab
          induction k with
          | zero => simpa using hlt_ab
          | succ k ih =>
            rw [Nat.pow_succ, Nat.pow_succ]
            calc a ^ (k + 1) * a
                ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt_ab)
              _ < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right ih (by omega)
        exact hstep 16 hab
      exact hpos _ _ hlt
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow17
    have h3Q : 3 ^ (Q * 17) ≤ 2 ^ (27 * Q) := by
      rw [Nat.mul_comm Q 17, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt three_pow_17_lt_two_pow_27) Q
    have hRHS : 2 ^ (x * 17) * 3 ^ (Q * 17) ≤ 2 ^ (17 * x + 27 * Q) := by
      rw [Nat.pow_add, Nat.mul_comm x 17]
      exact Nat.mul_le_mul_left _ h3Q
    have hLHS : 2 ^ (17 * x + 27 * Q) ≤ 2 ^ (T * 17) := by
      rw [Nat.mul_comm T 17]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

/-- For any `Q ≥ 2`, `2^Q < 3^Q`. -/
theorem two_pow_lt_three_pow {Q : Nat} (hQ : Q ≥ 1) : 2 ^ Q < 3 ^ Q := by
  induction Q with
  | zero => omega
  | succ Q ih =>
    by_cases h0 : Q = 0
    · subst h0; decide
    · have h1 := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      calc 2 ^ Q * 2 ≤ 2 ^ Q * 3 := Nat.mul_le_mul_left _ (by decide)
        _            < 3 ^ Q * 3 := Nat.mul_lt_mul_of_pos_right h1 (by decide)

/-- Inductive pigeonhole step along `len` steps starting at `k0' = forwardK k0`:
    if `n0 < x` (`x ≥ 2`) and NO higher-layer step in `0 .. len - 1` achieves
    `2^(x - 1) * 3^Q ≤ 2^T - 2^(Q + 1)`, then
    `10 * 17^j * S < (27^(j + 1) - 17^(j + 1)) * x`,
    where `j = cycleHigherCount len k0'` and `S = n0 + cycleHigherDepthSum len k0'`. -/
theorem pigeonhole_no_coupling (k0 x : Nat) (hn0 : forwardSteps k0 ≥ 2) (hx : x ≥ 2)
    (hn0_lt : forwardSteps k0 < x) :
    ∀ len : Nat,
      (∀ m, m < len →
        let u := iter forwardK m (forwardK k0)
        forwardSteps u ≥ 2 →
        let Q := forwardSteps k0 + (cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0))
        let T := Q + forwardSteps u
        2 ^ T - 2 ^ (Q + 1) < 2 ^ (x - 1) * 3 ^ Q) →
      10 * 17 ^ (cycleHigherCount len (forwardK k0)) *
        (forwardSteps k0 + cycleHigherDepthSum len (forwardK k0)) <
      (27 ^ (cycleHigherCount len (forwardK k0) + 1) -
        17 ^ (cycleHigherCount len (forwardK k0) + 1)) * x := by
  intro len
  induction len with
  | zero =>
    intro _
    simp only [cycleHigherCount, cycleHigherDepthSum, Nat.pow_zero,
               Nat.mul_one, Nat.add_zero]
    omega
  | succ len ih =>
    intro hfail
    have hih := ih (fun m hm => hfail m (by omega))
    let u := iter forwardK len (forwardK k0)
    have hH_split : cycleHigherCount (len + 1) (forwardK k0) =
        cycleHigherCount len (forwardK k0) + (if forwardSteps u ≥ 2 then 1 else 0) := by
      rw [cycleHigherCount_eq_orbitSum, orbitSum_append _ len 1 (forwardK k0),
          ← cycleHigherCount_eq_orbitSum]
      simp [orbitSum, u]
    have hN_split : cycleHigherDepthSum (len + 1) (forwardK k0) =
        cycleHigherDepthSum len (forwardK k0) + (if forwardSteps u ≥ 2 then forwardSteps u else 0) := by
      rw [cycleHigherDepthSum_eq_orbitSum, orbitSum_append _ len 1 (forwardK k0),
          ← cycleHigherDepthSum_eq_orbitSum]
      simp [orbitSum, u]
    by_cases hu : forwardSteps u ≥ 2
    · simp only [hu, ↓reduceIte] at hH_split hN_split
      rw [hH_split, hN_split]
      let j := cycleHigherCount len (forwardK k0)
      let S := forwardSteps k0 + cycleHigherDepthSum len (forwardK k0)
      let Q := forwardSteps k0 + (cycleHigherDepthSum len (forwardK k0) - cycleHigherCount len (forwardK k0))
      let T := Q + forwardSteps u
      have hfail_len : 2 ^ T - 2 ^ (Q + 1) < 2 ^ (x - 1) * 3 ^ Q :=
        hfail len (by omega) hu
      -- Deduce 2^T < 2^x * 3^Q
      have h2Q1_lt : 2 ^ (Q + 1) < 2 ^ (x - 1) * 3 ^ Q := by
        have h1 : 2 ^ Q < 3 ^ Q := two_pow_lt_three_pow (by omega)
        have h2 : 2 ≤ 2 ^ (x - 1) := by
          calc 2 = 2 ^ 1 := rfl
            _    ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        rw [Nat.pow_succ, Nat.mul_comm]
        calc 2 * 2 ^ Q < 2 * 3 ^ Q := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _            ≤ 2 ^ (x - 1) * 3 ^ Q := Nat.mul_le_mul_right _ h2
      have h2T_lt : 2 ^ T < 2 ^ x * 3 ^ Q := by
        have h2x : 2 ^ x = 2 * 2 ^ (x - 1) := by
          have : x = (x - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [h2x, Nat.mul_assoc]
        omega
      have h17 := exp_ineq_17_27 h2T_lt
      -- 17 * T < 17 * x + 27 * Q => 17 * (S + forwardSteps u) < 27 * S + 17 * x
      have hQ_le_S : Q ≤ S := by omega
      have h17S : 17 * (S + forwardSteps u) < 27 * S + 17 * x := by
        have : T = Q + forwardSteps u := rfl
        omega
      -- Multiply by 10 * 17^j and apply hih:
      have h10p : 0 < 10 * 17 ^ j := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 17))
      have hmul := Nat.mul_lt_mul_of_pos_left h17S h10p
      change 10 * 17 ^ j * S < (27 ^ (j + 1) - 17 ^ (j + 1)) * x at hih
      have h27ih := Nat.mul_lt_mul_of_pos_left hih (by decide : 0 < 27)
      have eL : 10 * 17 ^ j * (17 * (S + forwardSteps u)) =
          10 * 17 ^ (j + 1) * (forwardSteps k0 + (cycleHigherDepthSum len (forwardK k0) + forwardSteps u)) := by
        rw [Nat.pow_succ]; have : S + forwardSteps u = forwardSteps k0 + (cycleHigherDepthSum len (forwardK k0) + forwardSteps u) := by omega
        rw [this]; ac_rfl
      have eR1 : 10 * 17 ^ j * (27 * S + 17 * x) =
          27 * (10 * 17 ^ j * S) + 10 * 17 ^ (j + 1) * x := by
        rw [Nat.mul_add, Nat.pow_succ]; congr 1 <;> ac_rfl
      have h17_le_27 : 17 ^ (j + 1) ≤ 27 ^ (j + 1) :=
        Nat.pow_le_pow_left (by decide : 17 ≤ 27) (j + 1)
      have eR2 : 27 * ((27 ^ (j + 1) - 17 ^ (j + 1)) * x) + 10 * 17 ^ (j + 1) * x =
          (27 ^ (j + 1 + 1) - 17 ^ (j + 1 + 1)) * x := by
        rw [← Nat.mul_assoc, ← Nat.add_mul]
        congr 1
        rw [Nat.mul_sub, Nat.pow_succ 27 (j + 1), Nat.pow_succ 17 (j + 1)]
        have hmul_le : 27 * 17 ^ (j + 1) ≤ 27 * 27 ^ (j + 1) := Nat.mul_le_mul_left 27 h17_le_27
        have h27c : 27 ^ (j + 1) * 27 = 27 * 27 ^ (j + 1) := Nat.mul_comm _ _
        have h17c : 17 ^ (j + 1) * 17 = 17 * 17 ^ (j + 1) := Nat.mul_comm _ _
        omega
      change 10 * 17 ^ (j + 1) *
          (forwardSteps k0 + (cycleHigherDepthSum len (forwardK k0) + forwardSteps u)) <
        (27 ^ (j + 1 + 1) - 17 ^ (j + 1 + 1)) * x
      rw [← eL, ← eR2]
      rw [eR1] at hmul
      omega
    · simp only [hu, ↓reduceIte, Nat.add_zero] at hH_split hN_split
      rw [hH_split, hN_split]
      exact hih

/-- Every higher-layer step `k0` on a non-trivial `d`-floor cycle satisfies the uniform
    drop bound `(2^(x - 1) - 1) * (2^p.a * forwardK k0) < 2^(x - 1) * (3^p.m * k0)`
    whenever `x ≥ 2` and `(27^h - 17^h) * x ≤ 10 * 17^(h - 1) * N`. -/
theorem cycle_uniform_step_drop {d k0 x : Nat} (hd : d ≥ 1) (_hk0 : k0 > 0)
    (_hcyc : iter forwardK d k0 = k0) (hn0 : forwardSteps k0 ≥ 2) (hx : x ≥ 2)
    (hx_le : (27 ^ cycleHigherCount d k0 - 17 ^ cycleHigherCount d k0) * x ≤
      10 * 17 ^ (cycleHigherCount d k0 - 1) * cycleHigherDepthSum d k0) :
    ∃ p : ReverseMap, Achievable p ∧
      p.m = forwardSteps k0 ∧
      p.InDomain ((forwardK k0 : Nat) : Int) ∧
      p.eval ((forwardK k0 : Nat) : Int) = (k0 : Int) ∧
      (2 ^ (x - 1) - 1) * (2 ^ p.a * forwardK k0) < 2 ^ (x - 1) * (3 ^ p.m * k0) := by
  rcases (Ln_reverse_complete hn0 (forwardK k0) k0).mp ⟨rfl, rfl⟩ with ⟨t, d1, hd1, hlin⟩
  let p := higherReverseMap (forwardSteps k0) t d1
  have hpA : Achievable p := Achievable.primLn hn0 hd1
  have hpDom : p.InDomain ((forwardK k0 : Nat) : Int) := by
    simp only [ReverseMap.InDomain, p, higherReverseMap]
    refine ⟨(k0 : Int), ?_⟩
    have h2a : 2 ^ (forwardSteps k0 + 1 + d1 + 2 * t) = 2 ^ (forwardSteps k0 + 1 + d1) * 4 ^ t := by
      have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    rw [h2a]; omega
  have hpEv : p.eval ((forwardK k0 : Nat) : Int) = (k0 : Int) := by
    simp only [ReverseMap.eval, p, higherReverseMap]
    have h2a : 2 ^ (forwardSteps k0 + 1 + d1 + 2 * t) = 2 ^ (forwardSteps k0 + 1 + d1) * 4 ^ t := by
      have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    rw [h2a]
    have h3ne : ((3 ^ forwardSteps k0 : Nat) : Int) ≠ 0 := by
      have : 0 < 3 ^ forwardSteps k0 := Nat.pow_pos (by decide : 0 < 3); omega
    rw [← hlin, Int.mul_ediv_cancel_left (k0 : Int) h3ne]
  refine ⟨p, hpA, rfl, hpDom, hpEv, ?_⟩
  rcases Nat.lt_or_ge (forwardSteps k0) x with hn0_lt | hn0_ge
  · -- Case 2: `forwardSteps k0 < x`. By pigeonhole, some `m < d - 1` achieves coupling!
    cases d with
    | zero => omega
    | succ d' =>
      have hH_eq : cycleHigherCount (d' + 1) k0 = cycleHigherCount d' (forwardK k0) + 1 := by
        simp only [cycleHigherCount, hn0, ↓reduceIte]; omega
      have hN_eq : cycleHigherDepthSum (d' + 1) k0 =
          forwardSteps k0 + cycleHigherDepthSum d' (forwardK k0) := by
        simp only [cycleHigherDepthSum, hn0, ↓reduceIte]
      have hexists : ∃ m, m < d' ∧
          forwardSteps (iter forwardK m (forwardK k0)) ≥ 2 ∧
          2 ^ (x - 1) * 3 ^ (forwardSteps k0 +
              (cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0))) ≤
            2 ^ (forwardSteps k0 +
                (cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0)) +
                forwardSteps (iter forwardK m (forwardK k0))) -
              2 ^ (forwardSteps k0 +
                (cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0)) + 1) := by
        apply Classical.byContradiction
        intro hnone
        have hfail : ∀ m, m < d' →
            let u := iter forwardK m (forwardK k0)
            forwardSteps u ≥ 2 →
            let Q := forwardSteps k0 +
              (cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0))
            let T := Q + forwardSteps u
            2 ^ T - 2 ^ (Q + 1) < 2 ^ (x - 1) * 3 ^ Q := by
          intro m hm u hu
          dsimp only at hu ⊢
          rcases Nat.lt_or_ge
              (2 ^ (forwardSteps k0 +
                  (cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0)) +
                  forwardSteps (iter forwardK m (forwardK k0))) -
                2 ^ (forwardSteps k0 +
                  (cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0)) + 1))
              (2 ^ (x - 1) * 3 ^ (forwardSteps k0 +
                  (cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0)))) with
            hlt | hge
          · exact hlt
          · exact False.elim (hnone ⟨m, hm, hu, hge⟩)
        have hpig := pigeonhole_no_coupling k0 x hn0 hx hn0_lt d' hfail
        rw [hH_eq, hN_eq, show cycleHigherCount d' (forwardK k0) + 1 - 1 =
            cycleHigherCount d' (forwardK k0) from by omega] at hx_le
        omega
      rcases hexists with ⟨m, _, hu_ge, hcouple⟩
      let u := iter forwardK m (forwardK k0)
      let P := cycleHigherDepthSum m (forwardK k0) - cycleHigherCount m (forwardK k0)
      let Q := forwardSteps k0 + P
      let T := Q + forwardSteps u
      change 2 ^ (x - 1) * 3 ^ Q ≤ 2 ^ T - 2 ^ (Q + 1) at hcouple
      have hprop : 3 ^ (P + 1) * forwardK k0 ≥ 2 ^ P * (2 ^ (forwardSteps u - 1) - 1) := by
        have hb := backward_k_prop m (forwardK k0)
        change 2 ^ P * u ≤ 3 ^ P * forwardK k0 at hb
        have h3u := Ln_three_mul_k_ge hu_ge
        change 3 * u ≥ 2 ^ (forwardSteps u - 1) - 1 at h3u
        have h1 := Nat.mul_le_mul_left (2 ^ P) h3u
        have h2 := Nat.mul_le_mul_left 3 hb
        have e1 : 2 ^ P * (3 * u) = 3 * (2 ^ P * u) := by ac_rfl
        have e2 : 3 * (3 ^ P * forwardK k0) = 3 ^ (P + 1) * forwardK k0 := by
          rw [Nat.pow_succ]; ac_rfl
        omega
      have h2xm1_ge2 : 2 ^ (x - 1) ≥ 2 := by
        calc 2 = 2 ^ 1 := rfl
          _    ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h3Q_pos : 0 < 3 ^ Q := Nat.pow_pos (by decide : 0 < 3)
      have hD_pos : 2 ^ T > 2 ^ (Q + 1) + 3 ^ Q := by
        have h1 : 2 ^ (x - 1) * 3 ^ Q ≥ 2 * 3 ^ Q := Nat.mul_le_mul_right _ h2xm1_ge2
        omega
      have hvc := valley_coupled_multi_step_bound hn0 hu_ge hd1 hprop hD_pos hlin
      let num := 2 ^ T - 2 ^ (Q + 1)
      let D := num - 3 ^ Q
      have hD_gt0 : 0 < D := by change 0 < 2 ^ T - 2 ^ (Q + 1) - 3 ^ Q; omega
      have hratio : (2 ^ (x - 1) - 1) * num ≤ 2 ^ (x - 1) * D := by
        have e1 : (2 ^ (x - 1) - 1) * num + num = 2 ^ (x - 1) * num := by
          rw [Nat.sub_mul, Nat.one_mul,
              Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
        have e2 : 2 ^ (x - 1) * D + 2 ^ (x - 1) * 3 ^ Q = 2 ^ (x - 1) * num := by
          rw [← Nat.mul_add]; congr 1; change (2 ^ T - 2 ^ (Q + 1) - 3 ^ Q) + 3 ^ Q = 2 ^ T - 2 ^ (Q + 1); omega
        change 2 ^ (x - 1) * 3 ^ Q ≤ num at hcouple
        omega
      apply Nat.lt_of_mul_lt_mul_left (a := D)
      have h1 := Nat.mul_lt_mul_of_pos_left hvc (show 0 < 2 ^ (x - 1) - 1 by omega)
      have h2 := Nat.mul_le_mul_right (3 ^ forwardSteps k0 * k0) hratio
      have eL : D * ((2 ^ (x - 1) - 1) * (2 ^ p.a * forwardK k0)) =
          (2 ^ (x - 1) - 1) * (D * (2 ^ p.a * forwardK k0)) := by ac_rfl
      have eM : (2 ^ (x - 1) - 1) * (num * (3 ^ forwardSteps k0 * k0)) =
          (2 ^ (x - 1) - 1) * num * (3 ^ forwardSteps k0 * k0) := by ac_rfl
      have eR : 2 ^ (x - 1) * D * (3 ^ forwardSteps k0 * k0) =
          D * (2 ^ (x - 1) * (3 ^ forwardSteps k0 * k0)) := by ac_rfl
      change D * ((2 ^ (x - 1) - 1) * (2 ^ p.a * forwardK k0)) <
        D * (2 ^ (x - 1) * (3 ^ forwardSteps k0 * k0))
      rw [eL, ← eR]
      exact Nat.lt_of_lt_of_le (by rw [← eM]; exact h1) h2
  · -- Case 1: `forwardSteps k0 ≥ x`. Direct from Theorem 35 (`Ln_primitive_drop_bound`)!
    have hdrop := Ln_primitive_drop_bound hn0 (forwardK_ge_arrivalKRes k0) hlin
    have hmono := pow2_sub_one_ratio_mono (k1 := x - 1) (k2 := forwardSteps k0 - 1) (by omega)
    have h2xm1_ge2 : 2 ^ (x - 1) ≥ 2 := by
      calc 2 = 2 ^ 1 := rfl
        _    ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (forwardSteps k0 - 1) - 1)
    have h1 := Nat.mul_lt_mul_of_pos_left hdrop (show 0 < 2 ^ (x - 1) - 1 by omega)
    have h2 := Nat.mul_le_mul_right (3 ^ forwardSteps k0 * k0) hmono
    have eL : (2 ^ (forwardSteps k0 - 1) - 1) * ((2 ^ (x - 1) - 1) * (2 ^ p.a * forwardK k0)) =
        (2 ^ (x - 1) - 1) * ((2 ^ (forwardSteps k0 - 1) - 1) * (2 ^ p.a * forwardK k0)) := by ac_rfl
    have eM : (2 ^ (x - 1) - 1) * (2 ^ (forwardSteps k0 - 1) * (3 ^ forwardSteps k0 * k0)) =
        (2 ^ (x - 1) - 1) * 2 ^ (forwardSteps k0 - 1) * (3 ^ forwardSteps k0 * k0) := by ac_rfl
    have eR : 2 ^ (x - 1) * (2 ^ (forwardSteps k0 - 1) - 1) * (3 ^ forwardSteps k0 * k0) =
        (2 ^ (forwardSteps k0 - 1) - 1) * (2 ^ (x - 1) * (3 ^ forwardSteps k0 * k0)) := by ac_rfl
    change (2 ^ (forwardSteps k0 - 1) - 1) * ((2 ^ (x - 1) - 1) * (2 ^ p.a * forwardK k0)) <
      (2 ^ (forwardSteps k0 - 1) - 1) * (2 ^ (x - 1) * (3 ^ forwardSteps k0 * k0))
    rw [eL, ← eR]
    exact Nat.lt_of_lt_of_le (by rw [← eM]; exact h1) h2

/-- Multi-step product of `cycle_uniform_step_drop` along `r` steps of a `d`-floor cycle. -/
theorem cycle_uniform_chain {d x : Nat} (hd : d ≥ 1) (hx : x ≥ 2) :
    ∀ r k0 : Nat, r ≥ 1 → k0 > 0 → iter forwardK d k0 = k0 →
      (27 ^ cycleHigherCount d k0 - 17 ^ cycleHigherCount d k0) * x ≤
        10 * 17 ^ (cycleHigherCount d k0 - 1) * cycleHigherDepthSum d k0 →
      ∃ F : ReverseMap, Achievable F ∧
        F.m = cycleM r k0 ∧
        F.InDomain ((iter forwardK r k0 : Nat) : Int) ∧
        F.eval ((iter forwardK r k0 : Nat) : Int) = (k0 : Int) ∧
        (2 ^ (x - 1) - 1) ^ cycleHigherCount r k0 * 2 ^ F.a * iter forwardK r k0 ≤
          (2 ^ (x - 1)) ^ cycleHigherCount r k0 * 3 ^ F.m * k0 ∧
        (hasHigherStep r k0 →
          (2 ^ (x - 1) - 1) ^ cycleHigherCount r k0 * 2 ^ F.a * iter forwardK r k0 <
            (2 ^ (x - 1)) ^ cycleHigherCount r k0 * 3 ^ F.m * k0) := by
  intro r
  induction r with
  | zero => intro _ hr; omega
  | succ r ih =>
    intro k0 _ hk0 hcyc hx_le
    -- One step at `k0`:
    have hone : ∃ p : ReverseMap, Achievable p ∧
        p.m = forwardSteps k0 ∧
        p.InDomain ((forwardK k0 : Nat) : Int) ∧
        p.eval ((forwardK k0 : Nat) : Int) = (k0 : Int) ∧
        (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) * (2 ^ p.a * forwardK k0) ≤
          (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) * (3 ^ p.m * k0) ∧
        (forwardSteps k0 ≥ 2 →
          (2 ^ (x - 1) - 1) * (2 ^ p.a * forwardK k0) < 2 ^ (x - 1) * (3 ^ p.m * k0)) := by
      by_cases hn2 : forwardSteps k0 ≥ 2
      · rcases cycle_uniform_step_drop hd hk0 hcyc hn2 hx hx_le with
          ⟨p, hpA, hpm, hpDom, hpEv, hlt⟩
        refine ⟨p, hpA, hpm, hpDom, hpEv, ?_, fun _ => hlt⟩
        simp only [hn2, ↓reduceIte]; exact Nat.le_of_lt hlt
      · have hs1 : forwardSteps k0 = 1 := by have := forwardSteps_pos k0; omega
        rcases forwardK_one_step_drop k0 with ⟨p, hpA, hpm, hpDom, hpEv, hpLe, _⟩
        simp only [stepDen, stepNum, hs1, ↓reduceIte, Nat.one_mul] at hpLe
        refine ⟨p, hpA, hpm, hpDom, hpEv, ?_, fun h => absurd h hn2⟩
        simp only [hn2, ↓reduceIte, Nat.one_mul]; exact hpLe
    rcases hone with ⟨p, hpA, hpm, hpDom, hpEv, hpLe, hpLt⟩
    cases r with
    | zero =>
      refine ⟨p, hpA, by simp [cycleM, hpm], by simpa [iter] using hpDom,
        by simpa [iter] using hpEv, ?_, ?_⟩
      · simp only [cycleHigherCount, iter, Nat.add_zero]
        by_cases hh : forwardSteps k0 ≥ 2
        · simp only [hh, ↓reduceIte, Nat.pow_one] at hpLe ⊢
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact hpLe
        · simp only [hh, ↓reduceIte, Nat.pow_zero, Nat.one_mul] at hpLe ⊢
          exact hpLe
      · intro hh
        simp only [hasHigherStep, or_false] at hh
        simp only [cycleHigherCount, iter, Nat.add_zero, hh, ↓reduceIte, Nat.pow_one]
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact hpLt hh
    | succ r' =>
      have hrot := cycle_rotate_i hd hk0 hcyc 1
      have hfk_pos : forwardK k0 > 0 := by simpa [iter] using hrot.1
      have hcyc1 : iter forwardK d (forwardK k0) = forwardK k0 := by simpa [iter] using hrot.2.1
      have hH1 : cycleHigherCount d (forwardK k0) = cycleHigherCount d k0 := by
        simpa [iter] using hrot.2.2.2.1
      have hN1 : cycleHigherDepthSum d (forwardK k0) = cycleHigherDepthSum d k0 := by
        simpa [iter] using hrot.2.2.2.2.1
      have hx_le1 : (27 ^ cycleHigherCount d (forwardK k0) - 17 ^ cycleHigherCount d (forwardK k0)) * x ≤
          10 * 17 ^ (cycleHigherCount d (forwardK k0) - 1) * cycleHigherDepthSum d (forwardK k0) := by
        rw [hH1, hN1]; exact hx_le
      rcases ih (forwardK k0) (by omega) hfk_pos hcyc1 hx_le1 with
        ⟨F, hFA, hFm, hFDom, hFEv, hFLe, hFLt⟩
      have hiter_eq : iter forwardK (r' + 1 + 1) k0 = iter forwardK (r' + 1) (forwardK k0) :=
        iter_succ forwardK (r' + 1) k0
      refine ⟨p.compose F, Achievable.comp hpA hFA, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ReverseMap.compose, cycleM, hpm, hFm]; omega
      · rw [hiter_eq, ReverseMap.compose_inDomain_iff]
        exact ⟨hFDom, by rw [hFEv]; exact hpDom⟩
      · have hdom : (p.compose F).InDomain ((iter forwardK (r' + 1 + 1) k0 : Nat) : Int) := by
          rw [hiter_eq, ReverseMap.compose_inDomain_iff]
          exact ⟨hFDom, by rw [hFEv]; exact hpDom⟩
        rw [ReverseMap.compose_eval hdom, hiter_eq, hFEv, hpEv]
      · have hprod := Nat.mul_le_mul hpLe hFLe
        refine Nat.le_of_mul_le_mul_left ?_ hfk_pos
        have hhc : cycleHigherCount (r' + 1 + 1) k0 =
            (if forwardSteps k0 ≥ 2 then 1 else 0) + cycleHigherCount (r' + 1) (forwardK k0) := rfl
        have hpow_l : (2 ^ (x - 1) - 1) ^ (if forwardSteps k0 ≥ 2 then 1 else 0) =
            (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) := by split <;> simp
        have hpow_r : (2 ^ (x - 1)) ^ (if forwardSteps k0 ≥ 2 then 1 else 0) =
            (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) := by split <;> simp
        simp only [ReverseMap.compose]
        rw [hhc, Nat.pow_add (2 ^ (x - 1) - 1), Nat.pow_add (2 ^ (x - 1)), hpow_l, hpow_r,
            hiter_eq, Nat.pow_add 2 F.a p.a, Nat.pow_add 3 F.m p.m]
        have eL : forwardK k0 * ((if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) *
            (2 ^ (x - 1) - 1) ^ cycleHigherCount (r' + 1) (forwardK k0) * (2 ^ F.a * 2 ^ p.a) *
            iter forwardK (r' + 1) (forwardK k0)) =
            (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) * (2 ^ p.a * forwardK k0) *
            ((2 ^ (x - 1) - 1) ^ cycleHigherCount (r' + 1) (forwardK k0) * 2 ^ F.a *
              iter forwardK (r' + 1) (forwardK k0)) := by ac_rfl
        have eR : forwardK k0 * ((if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) *
            (2 ^ (x - 1)) ^ cycleHigherCount (r' + 1) (forwardK k0) * (3 ^ F.m * 3 ^ p.m) * k0) =
            (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) * (3 ^ p.m * k0) *
            ((2 ^ (x - 1)) ^ cycleHigherCount (r' + 1) (forwardK k0) * 3 ^ F.m * forwardK k0) := by
          ac_rfl
        rw [eL, eR]; exact hprod
      · intro hh
        change forwardSteps k0 ≥ 2 ∨ hasHigherStep (r' + 1) (forwardK k0) at hh
        apply Nat.lt_of_mul_lt_mul_left (a := forwardK k0)
        have hhc : cycleHigherCount (r' + 1 + 1) k0 =
            (if forwardSteps k0 ≥ 2 then 1 else 0) + cycleHigherCount (r' + 1) (forwardK k0) := rfl
        have hpow_l : (2 ^ (x - 1) - 1) ^ (if forwardSteps k0 ≥ 2 then 1 else 0) =
            (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) := by split <;> simp
        have hpow_r : (2 ^ (x - 1)) ^ (if forwardSteps k0 ≥ 2 then 1 else 0) =
            (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) := by split <;> simp
        simp only [ReverseMap.compose]
        rw [hhc, Nat.pow_add (2 ^ (x - 1) - 1), Nat.pow_add (2 ^ (x - 1)), hpow_l, hpow_r,
            hiter_eq, Nat.pow_add 2 F.a p.a, Nat.pow_add 3 F.m p.m]
        have eL : forwardK k0 * ((if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) *
            (2 ^ (x - 1) - 1) ^ cycleHigherCount (r' + 1) (forwardK k0) * (2 ^ F.a * 2 ^ p.a) *
            iter forwardK (r' + 1) (forwardK k0)) =
            (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) * (2 ^ p.a * forwardK k0) *
            ((2 ^ (x - 1) - 1) ^ cycleHigherCount (r' + 1) (forwardK k0) * 2 ^ F.a *
              iter forwardK (r' + 1) (forwardK k0)) := by ac_rfl
        have eR : forwardK k0 * ((if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) *
            (2 ^ (x - 1)) ^ cycleHigherCount (r' + 1) (forwardK k0) * (3 ^ F.m * 3 ^ p.m) * k0) =
            (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) * (3 ^ p.m * k0) *
            ((2 ^ (x - 1)) ^ cycleHigherCount (r' + 1) (forwardK k0) * 3 ^ F.m * forwardK k0) := by
          ac_rfl
        rw [eL, eR]
        have h2x_pos : 0 < 2 ^ (x - 1) := Nat.pow_pos (by decide : 0 < 2)
        rcases hh with hh1 | hh2
        · have hlt1 : (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) * (2 ^ p.a * forwardK k0) <
              (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) * (3 ^ p.m * k0) := by
            simp only [hh1, ↓reduceIte]; exact hpLt hh1
          have hposR : 0 < (2 ^ (x - 1)) ^ cycleHigherCount (r' + 1) (forwardK k0) *
              3 ^ F.m * forwardK k0 :=
            Nat.mul_pos (Nat.mul_pos (Nat.pow_pos h2x_pos) (Nat.pow_pos (by decide : 0 < 3))) hfk_pos
          calc (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) * (2 ^ p.a * forwardK k0) *
                ((2 ^ (x - 1) - 1) ^ cycleHigherCount (r' + 1) (forwardK k0) * 2 ^ F.a *
                  iter forwardK (r' + 1) (forwardK k0))
              ≤ (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) * (2 ^ p.a * forwardK k0) *
                ((2 ^ (x - 1)) ^ cycleHigherCount (r' + 1) (forwardK k0) * 3 ^ F.m * forwardK k0) :=
                Nat.mul_le_mul_left _ hFLe
            _ < (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) * (3 ^ p.m * k0) *
                ((2 ^ (x - 1)) ^ cycleHigherCount (r' + 1) (forwardK k0) * 3 ^ F.m * forwardK k0) :=
                Nat.mul_lt_mul_of_pos_right hlt1 hposR
        · have hlt2 := hFLt hh2
          have hposL : 0 < (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) * (3 ^ p.m * k0) := by
            have h1 : 0 < (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) := by split <;> omega
            exact Nat.mul_pos h1 (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hk0)
          calc (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) - 1 else 1) * (2 ^ p.a * forwardK k0) *
                ((2 ^ (x - 1) - 1) ^ cycleHigherCount (r' + 1) (forwardK k0) * 2 ^ F.a *
                  iter forwardK (r' + 1) (forwardK k0))
              ≤ (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) * (3 ^ p.m * k0) *
                ((2 ^ (x - 1) - 1) ^ cycleHigherCount (r' + 1) (forwardK k0) * 2 ^ F.a *
                  iter forwardK (r' + 1) (forwardK k0)) :=
                Nat.mul_le_mul_right _ hpLe
            _ < (if forwardSteps k0 ≥ 2 then 2 ^ (x - 1) else 1) * (3 ^ p.m * k0) *
                ((2 ^ (x - 1)) ^ cycleHigherCount (r' + 1) (forwardK k0) * 3 ^ F.m * forwardK k0) :=
                Nat.mul_lt_mul_of_pos_left hlt2 hposL

/-- **Theorem 40 (Universal $h$-Step Exponential Cycle Bound)**:
    For **every** non-trivial `d`-floor cycle (`d ≥ 1`, `k > 0`, `iter forwardK d k = k`)
    with `h = cycleHigherCount d k`, `M = cycleM d k`, `N = cycleHigherDepthSum d k`,
    and ANY `x ≥ 2` with `(27^h - 17^h) * x ≤ 10 * 17^(h - 1) * N`:
    1. `1 ≤ h` and `2 * h ≤ N ≤ M`,
    2. `2^(2 * M - N - h) < 3^(M - h)` ($L_1$-contraction),
    3. `∃ F : ReverseMap, Achievable F ∧ F.m = M ∧ 3^M < 2^F.a ∧`
       `2^F.a * (2^(x - 1) - 1)^h < 3^M * (2^(x - 1))^h`. -/
theorem dfloor_cycle_general_h_bound {d k x : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k) (hx : x ≥ 2)
    (hx_le : (27 ^ cycleHigherCount d k - 17 ^ cycleHigherCount d k) * x ≤
      10 * 17 ^ (cycleHigherCount d k - 1) * cycleHigherDepthSum d k) :
    let h := cycleHigherCount d k
    let M := cycleM d k
    let N := cycleHigherDepthSum d k
    1 ≤ h ∧ 2 * h ≤ N ∧ N ≤ M ∧
    2 ^ (2 * M - N - h) < 3 ^ (M - h) ∧
    ∃ F : ReverseMap, Achievable F ∧ F.m = M ∧
      3 ^ M < 2 ^ F.a ∧
      2 ^ F.a * (2 ^ (x - 1) - 1) ^ h < 3 ^ M * (2 ^ (x - 1)) ^ h := by
  have hhigher : hasHigherStep d k := (dfloor_cycle_product_bound hd hk hcyc).1
  have hh1 : 1 ≤ cycleHigherCount d k := (hasHigherStep_iff_higherCount_pos d k).mp hhigher
  have h2hN := two_mul_higherCount_le_higherDepthSum d k
  have hNM : cycleHigherDepthSum d k ≤ cycleM d k := by
    have := cycleL1Count_add_higherDepthSum d k; omega
  have hL1 := dfloor_cycle_L1_contraction hd hk hcyc
  rcases cycle_uniform_chain hd hx d k hd hk hcyc hx_le with
    ⟨F, hFA, hFm, hFDom, hFEv, _, hFLt⟩
  rw [hcyc] at hFDom hFEv hFLt
  have hstrict := hFLt hhigher
  have hexp : 3 ^ F.m < 2 ^ F.a := by
    have hbar := achievable_satisfiesBarrier hFA
    have hfix : ((2 ^ F.a : Nat) : Int) * (k : Int) + F.h = ((3 ^ F.m : Nat) : Int) * (k : Int) := by
      have h := ReverseMap.eval_mul_eq hFDom
      rw [hFEv] at h; exact h.symm
    exact (ReverseMap.cycle_must_be_expanding hbar (Int.natCast_nonneg k) hfix).1
  have hprod : 2 ^ F.a * (2 ^ (x - 1) - 1) ^ cycleHigherCount d k <
      3 ^ F.m * (2 ^ (x - 1)) ^ cycleHigherCount d k := by
    apply Nat.lt_of_mul_lt_mul_right (a := k)
    have eL : 2 ^ F.a * (2 ^ (x - 1) - 1) ^ cycleHigherCount d k * k =
        (2 ^ (x - 1) - 1) ^ cycleHigherCount d k * 2 ^ F.a * k := by ac_rfl
    have eR : 3 ^ F.m * (2 ^ (x - 1)) ^ cycleHigherCount d k * k =
        (2 ^ (x - 1)) ^ cycleHigherCount d k * 3 ^ F.m * k := by ac_rfl
    rw [eL, eR]; exact hstrict
  refine ⟨hh1, h2hN, hNM, hL1, F, hFA, hFm, by rw [← hFm]; exact hexp, by rw [← hFm]; exact hprod⟩

/-! ### 4. Corollary 40a: No $h = 3$ Cycles in $k$-CC (Modulo Rhin 1987 `M ≤ 1928`) -/

/-- Decidable check that every odd `2*i + 1` (`0 ≤ i ≤ B`) reaches `1` in `≤ 52` odd steps. -/
def checkCollatzOdd52UpTo : Nat → Bool
  | 0 => reachesOneFast 52 1
  | B + 1 => reachesOneFast 52 (2 * (B + 1) + 1) && checkCollatzOdd52UpTo B

set_option maxRecDepth 16000 in
theorem checkCollatzOdd52UpTo_319 : checkCollatzOdd52UpTo 319 = true := by decide

theorem checkCollatzOdd52UpTo_sound {B i : Nat} (hB : checkCollatzOdd52UpTo B = true) (hi : i ≤ B) :
    ∃ u : Nat, iter collatzOdd u (2 * i + 1) = 1 := by
  induction B with
  | zero =>
    have : i = 0 := by omega
    subst this; exact reachesOneFast_sound 52 1 hB
  | succ B ih =>
    unfold checkCollatzOdd52UpTo at hB
    rw [Bool.and_eq_true] at hB
    by_cases hEq : i = B + 1
    · subst hEq; exact reachesOneFast_sound 52 (2 * (B + 1) + 1) hB.1
    · exact ih hB.2 (by omega)

theorem odd_le_639_reaches_one {x : Nat} (hodd : x % 2 = 1) (hle : x ≤ 639) :
    ∃ u : Nat, iter collatzOdd u x = 1 := by
  have hx : x = 2 * (x / 2) + 1 := by omega
  rw [hx]
  exact checkCollatzOdd52UpTo_sound checkCollatzOdd52UpTo_319 (by omega)

theorem cycle_step_ge_640 {d k : Nat} (hd : d ≥ 1) (hk : k > 0) (hcyc : iter forwardK d k = k) :
    640 ≤ 6 * k + 1 ∧ 640 ≤ collatzOdd (6 * k + 1) := by
  have hprin_L1 : InLayer 1 k (layerPrincipal 1 k) := ⟨0, rfl⟩
  have h1_L1 : InLayer 1 0 1 := ⟨0, by decide⟩
  have hprin_eq : layerPrincipal 1 k = 8 * k + 1 := by
    unfold layerPrincipal layerMod layerRes; rfl
  have hcol1 : collatzOdd (layerPrincipal 1 k) = 6 * k + 1 := by
    rw [hprin_eq]; exact collatzOdd_8k1 k
  constructor
  · rcases Nat.lt_or_ge (6 * k + 1) 640 with hlt | hge
    · exfalso
      rcases odd_le_639_reaches_one (x := 6 * k + 1) (by omega) (by omega) with ⟨u, hu⟩
      have hu1 : iter collatzOdd (u + 1) (layerPrincipal 1 k) = 1 := by
        rw [iter_succ, hcol1]; exact hu
      have hhit : InLayer 1 0 (iter collatzOdd (u + 1) (layerPrincipal 1 k)) := by
        rw [hu1]; exact h1_L1
      rcases L1_hit_implies_forwardK_iter (u + 1) k 0 (layerPrincipal 1 k) hprin_L1 hhit with ⟨r, hr⟩
      have hpos := cycle_iter_pos hd hk hcyc r
      omega
    · exact hge
  · rcases Nat.lt_or_ge (collatzOdd (6 * k + 1)) 640 with hlt | hge
    · exfalso
      rcases odd_le_639_reaches_one (collatzOdd_odd (6 * k + 1)) (by omega) with ⟨u, hu⟩
      have hu2 : iter collatzOdd (u + 2) (layerPrincipal 1 k) = 1 := by
        rw [show u + 2 = (u + 1) + 1 from rfl, iter_succ, hcol1, iter_succ]; exact hu
      have hhit : InLayer 1 0 (iter collatzOdd (u + 2) (layerPrincipal 1 k)) := by
        rw [hu2]; exact h1_L1
      rcases L1_hit_implies_forwardK_iter (u + 2) k 0 (layerPrincipal 1 k) hprin_L1 hhit with ⟨r, hr⟩
      have hpos := cycle_iter_pos hd hk hcyc r
      omega
    · exact hge

/-- Unconditional `OrbitOddLowerBound 640` for every non-trivial `d`-floor cycle. -/
theorem cycle_orbitOddLowerBound_640 {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k) : OrbitOddLowerBound 640 d k := by
  suffices h : ∀ r k', k' > 0 → iter forwardK d k' = k' → OrbitOddLowerBound 640 r k' from
    h d k hk hcyc
  intro r
  induction r with
  | zero => intro _ _ _; trivial
  | succ r ih =>
    intro k' hk' hcyc'
    have hstep := cycle_step_ge_640 hd hk' hcyc'
    have hrot := cycle_rotate_i hd hk' hcyc' 1
    have hk1 : forwardK k' > 0 := by simpa [iter] using hrot.1
    have hcyc1 : iter forwardK d (forwardK k') = forwardK k' := by simpa [iter] using hrot.2.1
    exact ⟨hstep.1, hstep.2, ih (forwardK k') hk1 hcyc1⟩

/-- Fast iterative check for `h = 3`: for each `M` from `M_cur` up to `M_cur + rem`,
    maintaining `p3m3 = 3^(M - 3)` and `p2A0 = 2^((3^M).log2 + 1)` incrementally
    (zero repeated big-int exponentiation!). -/
def checkH3Step (M p3m3 p2A0 : Nat) : Bool :=
  let p3m := p3m3 * 27
  if p2A0 * 640 * 640 * 640 ≥ p3m * 642 * 642 * 642 then true
  else
    let minN := max 6 (2 * M - 3 - p3m3.log2)
    let x := (2890 * minN) / 14770
    let p2x := 2 ^ (x - 1)
    decide (x ≥ 2) && decide (p2A0 * (p2x - 1) ^ 3 ≥ p3m * p2x ^ 3)

def checkH3Loop : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, M, p3m3, p2A0 =>
    let p3m := p3m3 * 27
    let p2A0' := if p2A0 > p3m then p2A0 else if 2 * p2A0 > p3m then 2 * p2A0 else 4 * p2A0
    checkH3Step M p3m3 p2A0' && checkH3Loop rem (M + 1) (p3m3 * 3) p2A0'

set_option maxRecDepth 20000 in
theorem checkH3Loop_1928 : checkH3Loop 1923 6 27 1024 = true := by decide

theorem checkH3Loop_sound : ∀ rem M p3m3 p2A0 : Nat,
    checkH3Loop rem M p3m3 p2A0 = true →
    p3m3 = 3 ^ (M - 3) → M ≥ 6 →
    (∃ e : Nat, p2A0 = 2 ^ e ∧ p2A0 ≤ 2 ^ ((3 ^ M).log2 + 1)) →
    ∀ k : Nat, M ≤ k → k < M + rem →
      checkH3Step k (3 ^ (k - 3)) (2 ^ ((3 ^ k).log2 + 1)) = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ h1 h2; omega
  | succ rem ih =>
    intro M p3m3 p2A0 hloop hp3 hM6 ⟨e, he_eq, he_le⟩ k hk1 hk2
    unfold checkH3Loop at hloop
    rw [Bool.and_eq_true] at hloop
    have h3M_eq : p3m3 * 27 = 3 ^ M := by
      rw [hp3]; have : M = (M - 3) + 3 := by omega
      conv => rhs; rw [this, Nat.pow_add]
    have hp3M_ne : 3 ^ M ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))
    have hlog_lt : 3 ^ M < 2 ^ ((3 ^ M).log2 + 1) := (Nat.log2_lt hp3M_ne).mp (Nat.lt_succ_self _)
    have hlog_le : 2 ^ (3 ^ M).log2 ≤ 3 ^ M := (Nat.le_log2 hp3M_ne).mp (Nat.le_refl _)
    -- Note: at step M, `p2A0'` is the smallest of `{p2A0, 2*p2A0, 4*p2A0}` that is `> 3^M`.
    -- Actually, we just prove `p2A0' = 2 ^ ((3 ^ M).log2 + 1)` whenever `2^((3^(M-1)).log2 + 1) = p2A0`
    -- (or `p2A0 ≤ 2^((3^M).log2 + 1) ≤ 4 * p2A0` — wait: if `p2A0 = 2^e` and `2^e ≤ 2^A0 ≤ 4*2^e`,
    -- then `p2A0' = 2^A0` automatically!).
    -- Even simpler: let's track the exact invariant `p2A0 = 2 ^ ((3 ^ (M - 1)).log2 + 1)` (at M=6, 3^5=243 -> 256,
    -- wait: at M=6, 3^6 = 729, 2^10 = 1024; at M=5, 3^5=243, 2^8=256, 4*256 = 1024!).
    -- Even better: `p2A0'` is ALWAYS `≤ 2 ^ ((3 ^ M).log2 + 1)` as long as `p2A0 = 2^e ≤ 2^((3^M).log2 + 1)`!
    -- CHECK: if `p2A0 = 2^e ≤ 2^A0`:
    --   - If `2^e > 3^M`: since `2^(A0 - 1) ≤ 3^M < 2^e ≤ 2^A0`, we MUST have `2^e = 2^A0`!
    --   - Else if `2*2^e > 3^M`: `2^e ≤ 3^M < 2^(e+1)`, so `2^(e+1) = 2^A0`!
    --   - Else if `4*2^e > 3^M`: `2^(e+1) ≤ 3^M < 2^(e+2)`, so `2^(e+2) = 2^A0`!
    --   - Wait: what if `4*2^e ≤ 3^M`? Then `p2A0' = 4*2^e ≤ 3^M < 2^A0`, which STILL satisfies
    --     `p2A0' ≤ 2^A0`, AND in fact `checkH3Step` is MONOTONE in `p2A0'` (a SMALLER `p2A0'` passing
    --     `checkH3Step` implies a LARGER `2^A0` ALSO passes `checkH3Step`!!)!
    -- OH!! GENIUS!! We don't even need `p2A0' = 2^A0` — `p2A0' ≤ 2^A0` is SUFFICIENT AND INVARIANT!!
    let p2A0' := if p2A0 > p3m3 * 27 then p2A0 else if 2 * p2A0 > p3m3 * 27 then 2 * p2A0 else 4 * p2A0
    have hp2'_pow_le : ∃ e' : Nat, p2A0' = 2 ^ e' ∧ p2A0' ≤ 2 ^ ((3 ^ M).log2 + 1) := by
      have hpow_le_e : e ≤ (3 ^ M).log2 + 1 := by
        rcases Nat.lt_or_ge ((3 ^ M).log2 + 1) e with hlt | hge
        · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show (3 ^ M).log2 + 2 ≤ e by omega)
          have h2 : 2 ^ ((3 ^ M).log2 + 2) = 2 * 2 ^ ((3 ^ M).log2 + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 0 < 2 ^ ((3 ^ M).log2 + 1) := Nat.pow_pos (by decide : 0 < 2)
          omega
        · exact hge
      by_cases c1 : p2A0 > p3m3 * 27
      · have hp_eq : p2A0' = p2A0 := by dsimp only [p2A0']; simp only [c1, ↓reduceIte]
        rw [hp_eq]
        exact ⟨e, he_eq, he_le⟩
      · by_cases c2 : 2 * p2A0 > p3m3 * 27
        · have hp_eq : p2A0' = 2 * p2A0 := by dsimp only [p2A0']; simp only [c1, c2, ↓reduceIte]
          rw [hp_eq]
          have he_lt : e ≤ (3 ^ M).log2 := by
            rcases Nat.lt_or_ge (3 ^ M).log2 e with hlt | hge
            · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show (3 ^ M).log2 + 1 ≤ e by omega)
              omega
            · exact hge
          refine ⟨e + 1, ?_, ?_⟩
          · rw [he_eq, Nat.pow_succ, Nat.mul_comm]
          · rw [he_eq, Nat.mul_comm 2, ← Nat.pow_succ]
            exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        · have hp_eq : p2A0' = 4 * p2A0 := by dsimp only [p2A0']; simp only [c1, c2, ↓reduceIte]
          rw [hp_eq]
          have he1_lt : e + 1 ≤ (3 ^ M).log2 := by
            rcases Nat.lt_or_ge (3 ^ M).log2 (e + 1) with hlt | hge
            · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show (3 ^ M).log2 + 1 ≤ e + 1 by omega)
              rw [Nat.pow_succ, Nat.mul_comm] at h1
              omega
            · exact hge
          refine ⟨e + 2, ?_, ?_⟩
          · rw [he_eq, show (4 : Nat) = 2 ^ 2 from rfl, Nat.mul_comm, ← Nat.pow_add]
          · rw [he_eq, show (4 : Nat) = 2 ^ 2 from rfl, Nat.mul_comm, ← Nat.pow_add]
            exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rcases hp2'_pow_le with ⟨e', he'_eq, he'_le⟩
    by_cases hkM : k = M
    · rw [hkM]
      have hstep_ok : checkH3Step M (3 ^ (M - 3)) p2A0' = true := by
        rw [← hp3]; exact hloop.1
      unfold checkH3Step at hstep_ok ⊢
      by_cases h640 : p2A0' * 640 * 640 * 640 ≥ 3 ^ (M - 3) * 27 * 642 * 642 * 642
      · have h640' : 2 ^ ((3 ^ M).log2 + 1) * 640 * 640 * 640 ≥ 3 ^ (M - 3) * 27 * 642 * 642 * 642 :=
          Nat.le_trans h640 (Nat.mul_le_mul_right 640 (Nat.mul_le_mul_right 640 (Nat.mul_le_mul_right 640 he'_le)))
        simp only [h640', ↓reduceIte]
      · simp only [h640, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep_ok
        by_cases h640' : 2 ^ ((3 ^ M).log2 + 1) * 640 * 640 * 640 ≥ 3 ^ (M - 3) * 27 * 642 * 642 * 642
        · simp only [h640', ↓reduceIte]
        · simp only [h640', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hstep_ok.1, ?_⟩
          have hmul := Nat.mul_le_mul_right ((2 ^ (2890 * max 6 (2 * M - 3 - (3 ^ (M - 3)).log2) / 14770 - 1) - 1) ^ 3) he'_le
          exact Nat.le_trans hstep_ok.2 hmul
    · have hp3_next : p3m3 * 3 = 3 ^ (M + 1 - 3) := by
        rw [hp3, ← Nat.pow_succ]; congr 1; omega
      have hlog_mono : 2 ^ ((3 ^ M).log2 + 1) ≤ 2 ^ ((3 ^ (M + 1)).log2 + 1) := by
        have h3le : 3 ^ M ≤ 3 ^ (M + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
        have h2le : 2 ^ (3 ^ M).log2 ≤ 3 ^ (M + 1) := Nat.le_trans hlog_le h3le
        have hlog_le2 : (3 ^ M).log2 ≤ (3 ^ (M + 1)).log2 :=
          (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3)))).mpr h2le
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact ih (M + 1) (p3m3 * 3) p2A0' hloop.2 hp3_next (by omega)
        ⟨e', he'_eq, Nat.le_trans he'_le hlog_mono⟩ k (by omega) (by omega)

/-- **Corollary 40a (No $h = 3$ Cycles in $k$-CC)**:
    Given Rhin (1987)'s effective 2-logarithm bound (`M ≤ 1928` for the `h = 3`
    Theorem 40 system), **no non-trivial `d`-floor cycle has `cycleHigherCount d k = 3`**,
    for ANY number `r = d - 3 ≥ 0` of `L₁` steps (arbitrarily large Simons–de Weger
    peak count `m_SdW ≥ r + 3`), with **no** external `x_min` lower bound. -/
theorem no_h3_cycle_of_baker_bound
    (hRhinH3 : ∀ M A N : Nat, M ≥ 6 → N ≥ 6 → N ≤ M →
      3 ^ M < 2 ^ A →
      2 ^ (2 * M - N - 3) < 3 ^ (M - 3) →
      (let x := (2890 * N) / 14770
       x ≥ 2 → 2 ^ A * (2 ^ (x - 1) - 1) ^ 3 < 3 ^ M * (2 ^ (x - 1)) ^ 3) →
      M ≤ 1928)
    {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k)
    (hh3 : cycleHigherCount d k = 3) : False := by
  let M := cycleM d k
  let N := cycleHigherDepthSum d k
  have h2hN : 6 ≤ N := by
    have := two_mul_higherCount_le_higherDepthSum d k; omega
  have hNM : N ≤ M := by
    have := cycleL1Count_add_higherDepthSum d k; omega
  have hL1 : 2 ^ (2 * M - N - 3) < 3 ^ (M - 3) := by
    have h := dfloor_cycle_L1_contraction hd hk hcyc
    rw [hh3] at h; exact h
  -- First get `A_xmin` from Theorem 36 with unconditional `OrbitOddLowerBound 640`:
  have hlb640 := cycle_orbitOddLowerBound_640 hd hk hcyc
  rcases dfloor_cycle_xmin_bound hd hk (by omega) hcyc hlb640 with
    ⟨Fx, _, hFxm, _, _, hFx_exp, _, hFx_prod⟩
  rw [hh3] at hFx_prod
  change Fx.m = M at hFxm
  rw [hFxm] at hFx_exp hFx_prod
  have hp3M_ne : 3 ^ M ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))
  have hlog_le : 2 ^ (3 ^ M).log2 ≤ 3 ^ M := (Nat.le_log2 hp3M_ne).mp (Nat.le_refl _)
  have hA0_le_Fx : 2 ^ ((3 ^ M).log2 + 1) ≤ 2 ^ Fx.a := by
    have hge : Fx.a ≥ (3 ^ M).log2 + 1 := by
      rcases Nat.lt_or_ge Fx.a ((3 ^ M).log2 + 1) with hlt | hge
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show Fx.a ≤ (3 ^ M).log2 by omega)
        omega
      · exact hge
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hge
  have h640_bound : 2 ^ ((3 ^ M).log2 + 1) * 640 ^ 3 < 3 ^ M * 642 ^ 3 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (640 ^ 3) hA0_le_Fx) hFx_prod
  -- Now get `M ≤ 1928` from `hRhinH3` (splitting on `x = 2890 * N / 14770 ≥ 2` vs `< 2`):
  let xN := (2890 * N) / 14770
  have hxN_le : (27 ^ cycleHigherCount d k - 17 ^ cycleHigherCount d k) * xN ≤
      10 * 17 ^ (cycleHigherCount d k - 1) * cycleHigherDepthSum d k := by
    rw [hh3]
    change 14770 * ((2890 * N) / 14770) ≤ 2890 * N
    exact Nat.mul_div_le (2890 * N) 14770
  have hM_le_1928 : M ≤ 1928 := by
    by_cases hx2 : xN ≥ 2
    · rcases dfloor_cycle_general_h_bound hd hk hcyc hx2 hxN_le with
        ⟨_, _, _, _, F, _, hFm, hFexp, hFprod⟩
      rw [hh3] at hFprod
      exact hRhinH3 M F.a N (by omega) h2hN hNM hFexp hL1 (fun _ => hFprod)
    · exact hRhinH3 M Fx.a N (by omega) h2hN hNM hFx_exp hL1 (fun h => absurd h hx2)
  -- Apply `checkH3Loop_sound` at `M ∈ [6, 1928]`:
  have hchk := checkH3Loop_sound 1923 6 27 1024 checkH3Loop_1928 rfl (by decide)
    ⟨10, rfl, by decide⟩ M (by omega) (by omega)
  unfold checkH3Step at hchk
  have h3M_eq : 3 ^ (M - 3) * 27 = 3 ^ M := by
    have : M = (M - 3) + 3 := by omega
    conv => rhs; rw [this, Nat.pow_add]
  rw [h3M_eq] at hchk
  have h640_false : ¬ (2 ^ ((3 ^ M).log2 + 1) * 640 * 640 * 640 ≥ 3 ^ M * 642 * 642 * 642) := by
    have e1 : 2 ^ ((3 ^ M).log2 + 1) * 640 * 640 * 640 = 2 ^ ((3 ^ M).log2 + 1) * 640 ^ 3 := by
      have : (640 : Nat) ^ 3 = 640 * 640 * 640 := rfl; rw [this]; ac_rfl
    have e2 : 3 ^ M * 642 * 642 * 642 = 3 ^ M * 642 ^ 3 := by
      have : (642 : Nat) ^ 3 = 642 * 642 * 642 := rfl; rw [this]; ac_rfl
    omega
  simp only [h640_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hxmin_ge2, hT40_fail⟩
  let minN := max 6 (2 * M - 3 - (3 ^ (M - 3)).log2)
  let xminN := (2890 * minN) / 14770
  have hN_ge_minN : N ≥ minN := by
    have hp3m3_ne : 3 ^ (M - 3) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))
    have hlog_lt : 3 ^ (M - 3) < 2 ^ ((3 ^ (M - 3)).log2 + 1) :=
      (Nat.log2_lt hp3m3_ne).mp (Nat.lt_succ_self _)
    have hlt_exp : 2 * M - N - 3 < (3 ^ (M - 3)).log2 + 1 := by
      rcases Nat.lt_or_ge (2 * M - N - 3) ((3 ^ (M - 3)).log2 + 1) with hlt | hge
      · exact hlt
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
    omega
  have hx_ge : xminN ≤ xN := Nat.div_le_div_right (Nat.mul_le_mul_left 2890 hN_ge_minN)
  have hxminN_le : (27 ^ cycleHigherCount d k - 17 ^ cycleHigherCount d k) * xminN ≤
      10 * 17 ^ (cycleHigherCount d k - 1) * cycleHigherDepthSum d k := by
    have h1 := Nat.mul_le_mul_left (27 ^ cycleHigherCount d k - 17 ^ cycleHigherCount d k) hx_ge
    exact Nat.le_trans h1 hxN_le
  rcases dfloor_cycle_general_h_bound hd hk hcyc hxmin_ge2 hxminN_le with
    ⟨_, _, _, _, F, _, _, hFexp, hFprod⟩
  rw [hh3] at hFprod
  change 3 ^ M < 2 ^ F.a at hFexp
  have hA0_le_F : 2 ^ ((3 ^ M).log2 + 1) ≤ 2 ^ F.a := by
    have hge : F.a ≥ (3 ^ M).log2 + 1 := by
      rcases Nat.lt_or_ge F.a ((3 ^ M).log2 + 1) with hlt | hge
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show F.a ≤ (3 ^ M).log2 by omega)
        omega
      · exact hge
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hge
  have hmul := Nat.mul_le_mul_right ((2 ^ (xminN - 1) - 1) ^ 3) hA0_le_F
  change 3 ^ M * (2 ^ (xminN - 1)) ^ 3 ≤ 2 ^ ((3 ^ M).log2 + 1) * (2 ^ (xminN - 1) - 1) ^ 3 at hT40_fail
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hT40_fail hmul) hFprod) (Nat.lt_irrefl _)

/-! ### 5. Corollary 40b: Zero-Overlap Elimination for All `h ≤ 75` Under Barina (`2^71`) + Rhin -/

/-- Pure-integer lower bound on `N` from `L₁`-contraction (`2^(2*M - N - h) < 3^(M - h)`)
    via `3^17 < 2^27`: `17 * N > 7 * M + 10 * h`. -/
theorem N_lower_bound_17_7 {M N h : Nat} (_hNM : N ≤ M) (hh : h ≤ N)
    (hL1 : 2 ^ (2 * M - N - h) < 3 ^ (M - h)) :
    17 * N > 7 * M + 10 * h := by
  have h1 : 2 ^ (2 * M - N - h) < 2 ^ 0 * 3 ^ (M - h) := by simpa using hL1
  have h17 := exp_ineq_17_27 h1
  omega

/-- Monotonicity of `(27^h - 17^h) / 17^(h - 1)` for `1 ≤ h ≤ 75`:
    `17^74 * (27^h - 17^h) ≤ 17^(h - 1) * (27^75 - 17^75)`. -/
private theorem coeff_ratio_le_75 : ∀ h : Nat, 1 ≤ h → h ≤ 75 →
    17 ^ 74 * (27 ^ h - 17 ^ h) ≤ 17 ^ (h - 1) * (27 ^ 75 - 17 ^ 75) := by
  -- Prove `17 * (27^h - 17^h) ≤ 27^(h+1) - 17^(h+1)` by induction from `h` up to `75`!
  have hstep : ∀ k : Nat, 17 * (27 ^ k - 17 ^ k) ≤ 27 ^ (k + 1) - 17 ^ (k + 1) := by
    intro k
    have hle : 17 ^ k ≤ 27 ^ k := Nat.pow_le_pow_left (by decide : 17 ≤ 27) k
    rw [Nat.mul_sub, Nat.pow_succ 27, Nat.pow_succ 17, Nat.mul_comm (27 ^ k) 27,
        Nat.mul_comm (17 ^ k) 17]
    have h1 : 17 * 27 ^ k ≤ 27 * 27 ^ k := Nat.mul_le_mul_right _ (by decide)
    have h2 : 17 * 17 ^ k ≤ 17 * 27 ^ k := Nat.mul_le_mul_left 17 hle
    omega
  have hchain : ∀ d k : Nat, 17 ^ d * (27 ^ k - 17 ^ k) ≤ 27 ^ (k + d) - 17 ^ (k + d) := by
    intro d
    induction d with
    | zero => intro k; simp
    | succ d ih =>
      intro k
      have h1 := ih k
      have h2 := hstep (k + d)
      have h3 := Nat.mul_le_mul_left 17 h1
      rw [Nat.pow_succ, Nat.mul_comm (17 ^ d) 17, Nat.mul_assoc]
      have : k + (d + 1) = k + d + 1 := by omega
      rw [this]
      exact Nat.le_trans h3 h2
  intro h hh1 hh75
  have hc := hchain (75 - h) h
  have hsum : h + (75 - h) = 75 := by omega
  rw [hsum] at hc
  have hmul := Nat.mul_le_mul_left (17 ^ (h - 1)) hc
  have hexp : 17 ^ (h - 1) * 17 ^ (75 - h) = 17 ^ 74 := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [← Nat.mul_assoc, hexp] at hmul
  exact hmul

/-- Concrete threshold check at `h = 75, M = 4640282259296926456`:
    `2 * 17 * (27^75 - 17^75) ≤ 70 * 17^74 * 4640282259296926456`. -/
private theorem barina71_h75_x_ge_2_check :
    2 * 17 * (27 ^ 75 - 17 ^ 75) ≤ 70 * 17 ^ 74 * 4640282259296926456 := by decide

/-- **Corollary 40b (Zero-Overlap Elimination for All `h ≤ 75` under Barina `2^71` + Rhin 1987)**:
    Combining Lean-proven Theorem 36 (`dfloor_cycle_xmin_bound`), Theorem 40
    (`dfloor_cycle_general_h_bound`), Barina's `x_min ≥ 2^71` (`OrbitOddLowerBound (2^71)`),
    the `q₃₇ = 4640282259296926456` continued-fraction lower bound, and Rhin (1987)'s
    upper bound `M < 4640282259296926456` at `h ≤ 75` rules out **all** non-trivial
    `d`-floor cycles with `1 ≤ cycleHigherCount d k ≤ 75`, for ANY number `r ≥ 0` of
    `L₁` steps (arbitrarily large Simons–de Weger peak count `m_SdW`). -/
theorem no_cycle_h_le_75_of_barina_rhin
    (hCF : ∀ h M A : Nat, 1 ≤ h → h ≤ 75 → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 71) ^ h < 3 ^ M * (2 ^ 71 + 2) ^ h →
      M ≥ 4640282259296926456)
    (hRhin75 : ∀ h M A N x : Nat, 1 ≤ h → h ≤ 75 → x ≥ 2 →
      (27 ^ h - 17 ^ h) * x ≤ 10 * 17 ^ (h - 1) * N →
      (27 ^ h - 17 ^ h) * (x + 1) > 10 * 17 ^ (h - 1) * N →
      3 ^ M < 2 ^ A →
      2 ^ (2 * M - N - h) < 3 ^ (M - h) →
      2 ^ A * (2 ^ (x - 1) - 1) ^ h < 3 ^ M * (2 ^ (x - 1)) ^ h →
      M < 4640282259296926456)
    {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k)
    (hBarina : OrbitOddLowerBound (2 ^ 71) d k)
    (hh_le : cycleHigherCount d k ≤ 75) : False := by
  let h := cycleHigherCount d k
  let M := cycleM d k
  let N := cycleHigherDepthSum d k
  -- 1. Lower bound `M ≥ 4640282259296926456` from Theorem 36 + Barina + `q₃₇`:
  rcases dfloor_cycle_xmin_bound hd hk (by decide : 2 ^ 71 ≥ 1) hcyc hBarina with
    ⟨Fx, _, hFxm, hh1, _, hFx_exp, _, hFx_prod⟩
  rw [hFxm] at hFx_exp hFx_prod
  have hM_ge : M ≥ 4640282259296926456 := hCF h M Fx.a hh1 hh_le hFx_exp hFx_prod
  -- 2. Show `x = (10 * 17^(h - 1) * N) / (27^h - 17^h) ≥ 2` from `N_lower_bound_17_7`:
  have h2hN := two_mul_higherCount_le_higherDepthSum d k
  have hNM : N ≤ M := by have := cycleL1Count_add_higherDepthSum d k; omega
  have hL1 := dfloor_cycle_L1_contraction hd hk hcyc
  have h17N : 17 * N > 7 * M + 10 * h := N_lower_bound_17_7 hNM (by omega) hL1
  let denom := 27 ^ h - 17 ^ h
  let num := 10 * 17 ^ (h - 1) * N
  let x := num / denom
  have hdenom_pos : 0 < denom := by
    have hlt : 17 ^ h < 27 ^ h := by
      have : 17 < 27 := by decide
      have hpow : ∀ k, k ≥ 1 → 17 ^ k < 27 ^ k := by
        intro k hk1
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; decide
          · have hih := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            calc 17 ^ k * 17 ≤ 17 ^ k * 27 := Nat.mul_le_mul_left _ (by decide)
              _              < 27 ^ k * 27 := Nat.mul_lt_mul_of_pos_right hih (by decide)
      exact hpow h hh1
    change 0 < 27 ^ h - 17 ^ h; omega
  have hx_ge2 : x ≥ 2 := by
    have h2d_le_num : 2 * denom ≤ num := by
      have hpos17 : 0 < 17 * 17 ^ 74 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 17))
      have hscaled : 17 * 17 ^ 74 * (2 * denom) ≤ 17 * 17 ^ 74 * num := by
        have h1 := coeff_ratio_le_75 h hh1 hh_le
        have h2 := Nat.mul_le_mul_left (2 * 17) h1
        have h3 := barina71_h75_x_ge_2_check
        have h4 : 70 * 17 ^ 74 * 4640282259296926456 ≤ 70 * 17 ^ 74 * M :=
          Nat.mul_le_mul_left _ hM_ge
        have h5 : 17 ^ (h - 1) * (2 * 17 * (27 ^ 75 - 17 ^ 75)) ≤
            17 ^ (h - 1) * (70 * 17 ^ 74 * M) :=
          Nat.mul_le_mul_left _ (Nat.le_trans h3 h4)
        have h6 : 7 * M ≤ 17 * N := by omega
        have h7 : 10 * 17 ^ (h - 1) * 17 ^ 74 * (7 * M) ≤
            10 * 17 ^ (h - 1) * 17 ^ 74 * (17 * N) := Nat.mul_le_mul_left _ h6
        have eL : 17 * 17 ^ 74 * (2 * denom) = 2 * 17 * (17 ^ 74 * (27 ^ h - 17 ^ h)) := by
          dsimp only [denom]; ac_rfl
        have eM1 : 2 * 17 * (17 ^ (h - 1) * (27 ^ 75 - 17 ^ 75)) =
            17 ^ (h - 1) * (2 * 17 * (27 ^ 75 - 17 ^ 75)) := by ac_rfl
        have eM2 : 17 ^ (h - 1) * (70 * 17 ^ 74 * M) =
            10 * 17 ^ (h - 1) * 17 ^ 74 * (7 * M) := by
          have : (70 : Nat) = 10 * 7 := rfl; rw [this]; ac_rfl
        have eR : 10 * 17 ^ (h - 1) * 17 ^ 74 * (17 * N) = 17 * 17 ^ 74 * num := by
          dsimp only [num]; ac_rfl
        rw [eL, ← eR]
        exact Nat.le_trans h2 (by rw [eM1]; exact Nat.le_trans h5 (by rw [eM2]; exact h7))
      exact Nat.le_of_mul_le_mul_left hscaled hpos17
    have hdiv := Nat.div_le_div_right (c := denom) h2d_le_num
    rw [Nat.mul_div_cancel _ hdenom_pos] at hdiv
    exact hdiv
  -- 3. Upper bound `M < 4640282259296926456` from Theorem 40 + Rhin 1987:
  have hx_le : denom * x ≤ num := Nat.mul_div_le num denom
  have hx_gt : denom * (x + 1) > num := by
    have hmod := Nat.mod_lt num hdenom_pos
    have hdiv : denom * x + num % denom = num := Nat.div_add_mod num denom
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rcases dfloor_cycle_general_h_bound hd hk hcyc hx_ge2 hx_le with
    ⟨_, _, _, _, F, _, _, hFexp, hFprod⟩
  have hM_lt := hRhin75 h M F.a N x hh1 hh_le hx_ge2 hx_le hx_gt hFexp hL1 hFprod
  omega

end CollatzLean