import CollatzLean.CycleBounds

/-!
# CollatzLean.H2Cycles

Formalization of **Theorem 39 (No $h = 2$ Cycles in $k$-CC)**:
No non-trivial `d`-floor cycle has `cycleHigherCount d k = 2`, for ANY number
`r = d - 2 ≥ 0` of `L₁` steps (arbitrarily large Simons–de Weger peak count
`m_SdW ≥ r + 2`), using **no** external `x_min` lower bound (only Rhin 1987's
2-logarithm bound `M ≤ 859` for the coupled `h = 2` Diophantine system).

## Proof Architecture
1. **Unconditional `OrbitOddLowerBound 159` (`cycle_orbitOddLowerBound_159`)**:
   Every odd `x ≤ 158` reaches `1` in `≤ 44` odd Collatz steps (`by decide`),
   so no non-trivial `k`-CC cycle can visit any odd number `≤ 158`.
2. **Valley-Coupled Drop Bound (`valley_coupled_Ln_step_bound`)**:
   If `k₀ → k₀'` is an `L_{n₁}` step followed by `r₁` `L₁` steps to an `L_{n₂}`
   step `k₁` (`n₁ + n₂ = N`, `2^N > 2^(n₁+1) + 3^n₁`), then `3 * k₁ ≥ 2^(n₂-1) - 1`
   couples back to force
   `(2^N - 2^(n₁+1) - 3^n₁) * (2^a₁ * k₀') < (2^N - 2^(n₁+1)) * (3^n₁ * k₀)`.
3. **Zero-Loop Decidable Verification (`checkH2UpTo_859`)**:
   For all `4 ≤ M ≤ 859`, either `2^A₀ * 159^2 ≥ 3^M * 161^2` (contradicting
   Theorem 36 with `x_min = 159`, killing 826 of 856 values of `M` instantly),
   or splitting `n₁` at `c = 387 * minN / 1000 + 1` kills both `n₁ ≥ c`
   (via Theorem 35) and `n₁ < c` (via the Valley-Coupled Drop Bound).
-/

namespace CollatzLean

/-! ### 1. Unconditional `OrbitOddLowerBound 159` for Every Non-Trivial Cycle -/

/-- Structurally-recursive `2`-adic stripping (reduces cleanly in the kernel for `decide`). -/
def strip2 : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n => if n % 2 = 0 then strip2 f (n / 2) else n

theorem strip2_eq_oddPart : ∀ f n, n > 0 → strip2 f n % 2 = 1 → strip2 f n = oddPart n := by
  intro f
  induction f with
  | zero =>
    intro n _ hodd
    simp only [strip2] at hodd ⊢
    rw [oddPart]
    split
    · omega
    · rfl
  | succ f ih =>
    intro n hn hodd
    simp only [strip2] at hodd ⊢
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte] at hodd ⊢
      rw [oddPart]
      have hcond : n > 0 ∧ n % 2 = 0 := ⟨hn, hev⟩
      simp only [hcond]
      exact ih (n / 2) (by omega) hodd
    · simp only [hev, ↓reduceIte] at hodd ⊢
      rw [oddPart]
      have hcond : ¬ (n > 0 ∧ n % 2 = 0) := by omega
      simp only [hcond]
      rfl

/-- Structurally-recursive check that `x` reaches `1` in `≤ s` odd Collatz steps. -/
def reachesOneFast : Nat → Nat → Bool
  | _, 1 => true
  | 0, _ => false
  | s + 1, x =>
    let y := strip2 20 (3 * x + 1)
    (y % 2 == 1) && reachesOneFast s y

theorem reachesOneFast_sound : ∀ s x, reachesOneFast s x = true →
    ∃ u : Nat, iter collatzOdd u x = 1 := by
  intro s
  induction s with
  | zero =>
    intro x h
    cases x with
    | zero => simp [reachesOneFast] at h
    | succ x' =>
      cases x' with
      | zero => exact ⟨0, rfl⟩
      | succ _ => simp [reachesOneFast] at h
  | succ s ih =>
    intro x h
    by_cases hx1 : x = 1
    · subst hx1; exact ⟨0, rfl⟩
    · have hstep : ((strip2 20 (3 * x + 1) % 2 == 1) && reachesOneFast s (strip2 20 (3 * x + 1))) = true := by
        cases x with
        | zero => simpa [reachesOneFast] using h
        | succ x' =>
          cases x' with
          | zero => omega
          | succ _ => simpa [reachesOneFast] using h
      rw [Bool.and_eq_true] at hstep
      have hodd : strip2 20 (3 * x + 1) % 2 = 1 := by simpa using hstep.1
      have heq : strip2 20 (3 * x + 1) = collatzOdd x := by
        unfold collatzOdd
        exact strip2_eq_oddPart 20 (3 * x + 1) (by omega) hodd
      rcases ih (strip2 20 (3 * x + 1)) hstep.2 with ⟨u, hu⟩
      rw [heq] at hu
      refine ⟨u + 1, ?_⟩
      rw [iter_succ]; exact hu

/-- Decidable check that every odd `2*i + 1` (`0 ≤ i ≤ B`) reaches `1` in `≤ 44` odd steps. -/
def checkCollatzOddUpTo : Nat → Bool
  | 0 => reachesOneFast 44 1
  | B + 1 => reachesOneFast 44 (2 * (B + 1) + 1) && checkCollatzOddUpTo B

set_option maxRecDepth 8000 in
theorem checkCollatzOddUpTo_79 : checkCollatzOddUpTo 79 = true := by decide

theorem checkCollatzOddUpTo_sound {B i : Nat} (hB : checkCollatzOddUpTo B = true) (hi : i ≤ B) :
    ∃ u : Nat, iter collatzOdd u (2 * i + 1) = 1 := by
  induction B with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact reachesOneFast_sound 44 1 hB
  | succ B ih =>
    unfold checkCollatzOddUpTo at hB
    rw [Bool.and_eq_true] at hB
    by_cases hEq : i = B + 1
    · subst hEq
      exact reachesOneFast_sound 44 (2 * (B + 1) + 1) hB.1
    · exact ih hB.2 (by omega)

theorem odd_le_158_reaches_one {x : Nat} (hodd : x % 2 = 1) (hle : x ≤ 158) :
    ∃ u : Nat, iter collatzOdd u x = 1 := by
  have hx : x = 2 * (x / 2) + 1 := by omega
  rw [hx]
  exact checkCollatzOddUpTo_sound checkCollatzOddUpTo_79 (by omega)

/-- If `z ∈ L₁(k₁)` reaches `L₁(k₂)` in `s` odd Collatz steps, then `iter forwardK r k₁ = k₂`
    for some `r`. -/
theorem L1_hit_implies_forwardK_iter :
    ∀ s : Nat, ∀ k1 k2 z : Nat,
      InLayer 1 k1 z → InLayer 1 k2 (iter collatzOdd s z) →
      ∃ r : Nat, iter forwardK r k1 = k2 := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro k1 k2 z hz1 hhit
    by_cases hs0 : s = 0
    · subst hs0
      simp only [iter] at hhit
      have hk := (inLayer_unique (by omega) (by omega) hz1 hhit).2
      exact ⟨0, hk⟩
    · have hnext := forwardK_hits_L1 hz1
      have hpos := forwardSteps_pos k1
      rcases Nat.lt_or_ge s (forwardSteps k1) with hlt | hge
      · exact absurd hhit (forwardK_first_L1 hz1 (by omega) hlt k2)
      · have hrem : iter collatzOdd (s - forwardSteps k1)
            (iter collatzOdd (forwardSteps k1) z) = iter collatzOdd s z := by
          rw [← iter_add, Nat.add_comm, Nat.sub_add_cancel hge]
        have hhit' : InLayer 1 k2 (iter collatzOdd (s - forwardSteps k1)
            (iter collatzOdd (forwardSteps k1) z)) := by
          rw [hrem]; exact hhit
        rcases ih (s - forwardSteps k1) (by omega) (forwardK k1) k2
            (iter collatzOdd (forwardSteps k1) z) hnext hhit' with ⟨r, hr⟩
        refine ⟨r + 1, ?_⟩
        rw [iter_succ]; exact hr

/-- On any non-trivial `d`-floor cycle, every `forwardK` iterate is positive. -/
theorem cycle_iter_pos {d k : Nat} (hd : d ≥ 1) (hk : k > 0) (hcyc : iter forwardK d k = k) :
    ∀ r : Nat, iter forwardK r k > 0 := by
  intro r
  exact (cycle_rotate_i hd hk hcyc r).1

/-- No `k` on a non-trivial `d`-floor cycle can have `6*k + 1` or `collatzOdd (6*k + 1)`
    reach `1` under `collatzOdd`. -/
theorem cycle_step_ge_159 {d k : Nat} (hd : d ≥ 1) (hk : k > 0) (hcyc : iter forwardK d k = k) :
    159 ≤ 6 * k + 1 ∧ 159 ≤ collatzOdd (6 * k + 1) := by
  have hprin_L1 : InLayer 1 k (layerPrincipal 1 k) := ⟨0, rfl⟩
  have h1_L1 : InLayer 1 0 1 := ⟨0, by decide⟩
  have hprin_eq : layerPrincipal 1 k = 8 * k + 1 := by
    unfold layerPrincipal layerMod layerRes; rfl
  have hcol1 : collatzOdd (layerPrincipal 1 k) = 6 * k + 1 := by
    rw [hprin_eq]; exact collatzOdd_8k1 k
  constructor
  · rcases Nat.lt_or_ge (6 * k + 1) 159 with hlt | hge
    · exfalso
      rcases odd_le_158_reaches_one (x := 6 * k + 1) (by omega) (by omega) with ⟨u, hu⟩
      have hu1 : iter collatzOdd (u + 1) (layerPrincipal 1 k) = 1 := by
        rw [iter_succ, hcol1]; exact hu
      have hhit : InLayer 1 0 (iter collatzOdd (u + 1) (layerPrincipal 1 k)) := by
        rw [hu1]; exact h1_L1
      rcases L1_hit_implies_forwardK_iter (u + 1) k 0 (layerPrincipal 1 k) hprin_L1 hhit with ⟨r, hr⟩
      have hpos := cycle_iter_pos hd hk hcyc r
      omega
    · exact hge
  · rcases Nat.lt_or_ge (collatzOdd (6 * k + 1)) 159 with hlt | hge
    · exfalso
      rcases odd_le_158_reaches_one (collatzOdd_odd (6 * k + 1)) (by omega) with ⟨u, hu⟩
      have hu2 : iter collatzOdd (u + 2) (layerPrincipal 1 k) = 1 := by
        rw [show u + 2 = (u + 1) + 1 from rfl, iter_succ, hcol1, iter_succ]
        exact hu
      have hhit : InLayer 1 0 (iter collatzOdd (u + 2) (layerPrincipal 1 k)) := by
        rw [hu2]; exact h1_L1
      rcases L1_hit_implies_forwardK_iter (u + 2) k 0 (layerPrincipal 1 k) hprin_L1 hhit with ⟨r, hr⟩
      have hpos := cycle_iter_pos hd hk hcyc r
      omega
    · exact hge

/-- **Unconditional `OrbitOddLowerBound 159`** for every non-trivial `d`-floor cycle. -/
theorem cycle_orbitOddLowerBound_159 {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k) : OrbitOddLowerBound 159 d k := by
  suffices h : ∀ r k', k' > 0 → iter forwardK d k' = k' → OrbitOddLowerBound 159 r k' from
    h d k hk hcyc
  intro r
  induction r with
  | zero => intro _ _ _; trivial
  | succ r ih =>
    intro k' hk' hcyc'
    have hstep := cycle_step_ge_159 hd hk' hcyc'
    have hrot := cycle_rotate_i hd hk' hcyc' 1
    have hk1 : forwardK k' > 0 := by simpa [iter] using hrot.1
    have hcyc1 : iter forwardK d (forwardK k') = forwardK k' := by simpa [iter] using hrot.2.1
    exact ⟨hstep.1, hstep.2, ih (forwardK k') hk1 hcyc1⟩

/-! ### 2. Valley-Coupled Drop Bound (Theorem 39a) -/

/-- `iter f4 t x ≥ x` for all `t, x`. -/
theorem iter_f4_ge (t x : Nat) : iter f4 t x ≥ x := by
  induction t generalizing x with
  | zero => simp [iter]
  | succ t ih =>
    rw [iter_succ]
    have h1 := ih (f4 x)
    have h2 : f4 x ≥ x := by unfold f4; omega
    omega

/-- For any `k'` with `n = forwardSteps k' ≥ 2`, `3 * k' ≥ 2^(n - 1) - 1`. -/
theorem Ln_three_mul_k_ge {k' : Nat} (hn2 : forwardSteps k' ≥ 2) :
    3 * k' ≥ 2 ^ (forwardSteps k' - 1) - 1 := by
  have hspec := decodeLayer_spec (x := 6 * k' + 1) (by omega)
  let n := forwardSteps k'
  change n ≥ 2 at hn2
  change 3 * k' ≥ 2 ^ (n - 1) - 1
  let k0 := (decodeLayer (6 * k' + 1)).2.1
  let i := (decodeLayer (6 * k' + 1)).2.2
  let t := i / 2
  let d := i % 2
  have hi : 2 * t + d = i := by omega
  have hnode : 6 * k' + 1 = layerNode n k0 (2 * t + d) := by
    have : (decodeLayer (6 * k' + 1)).1 = n := rfl
    rw [← this, hi]; exact hspec.2.symm
  have hres := layerRes_ge_two_pow_sub_one (n := n) (by omega)
  have h6k : 6 * k' + 1 ≥ 2 ^ n - 1 := by
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with hd0 | hd1
    · rw [hnode, hd0, Nat.add_zero, layerNode_even]
      have hf := iter_f4_ge t (layerPrincipal n k0)
      have hp : layerPrincipal n k0 ≥ 2 ^ n - 1 := by unfold layerPrincipal; omega
      omega
    · rw [hnode, hd1, layerNode_odd]
      have hf := iter_f4_ge t (layerDual n k0)
      have hp : layerDual n k0 ≥ 2 ^ n - 1 := by unfold layerDual layerPrincipal; omega
      omega
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have h2nm1 : 2 ^ (n - 1) ≥ 2 := by
    calc 2 = 2 ^ 1 := rfl
      _    ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

/-- A chain of `L₁` steps (`cycleHigherCount r k = 0`) never increases `k`. -/
theorem L1_chain_le : ∀ r k, cycleHigherCount r k = 0 → iter forwardK r k ≤ k := by
  intro r
  induction r with
  | zero => intro k _; simp [iter]
  | succ r ih =>
    intro k h0
    simp only [cycleHigherCount] at h0
    have hnot : ¬ (forwardSteps k ≥ 2) := by
      intro hge; simp only [hge, ↓reduceIte] at h0; omega
    have hs1 : forwardSteps k = 1 := by have := forwardSteps_pos k; omega
    have hrest : cycleHigherCount r (forwardK k) = 0 := by
      simp only [hnot, ↓reduceIte, Nat.zero_add] at h0; exact h0
    have hle1 : forwardK k ≤ k := by
      have h := forwardK_one_step_L1_le hs1
      omega
    have hle2 := ih (forwardK k) hrest
    rw [iter_succ]
    omega

/-- **Theorem 39a (Valley-Coupled Drop Bound for `L_{n₁}`)**:
    If `k₀ → k₀'` is an `L_{n₁}` step (`n₁ ≥ 2`), `k₁ ≤ k₀'`, `3 * k₁ ≥ 2^(n₂ - 1) - 1`,
    `N = n₁ + n₂`, and `2^N > 2^(n₁ + 1) + 3^n₁`, then the realizing primitive `p` satisfies
    `(2^N - 2^(n₁ + 1) - 3^n₁) * (2^p.a * k₀') < (2^N - 2^(n₁ + 1)) * (3^n₁ * k₀)`. -/
theorem valley_coupled_Ln_step_bound {k0 k1 n2 : Nat}
    (hn1 : forwardSteps k0 ≥ 2) (hn2 : n2 ≥ 2)
    (hk1_le : k1 ≤ forwardK k0)
    (hk1_ge : 3 * k1 ≥ 2 ^ (n2 - 1) - 1)
    (hD_pos : 2 ^ (forwardSteps k0 + n2) > 2 ^ (forwardSteps k0 + 1) + 3 ^ forwardSteps k0) :
    ∀ t d, d ≤ 1 →
      ((3 ^ forwardSteps k0 : Nat) : Int) * (k0 : Int) =
        ((2 ^ (forwardSteps k0 + 1 + d) * 4 ^ t : Nat) : Int) * ((forwardK k0 : Nat) : Int) +
        (((2 ^ (forwardSteps k0 - 1 + d) * 4 ^ t : Nat) : Int) -
          ((3 ^ (forwardSteps k0 - 2) * (4 ^ t + 2) : Nat) : Int)) →
      (2 ^ (forwardSteps k0 + n2) - 2 ^ (forwardSteps k0 + 1) - 3 ^ forwardSteps k0) *
        (2 ^ (forwardSteps k0 + 1 + d + 2 * t) * forwardK k0) <
      (2 ^ (forwardSteps k0 + n2) - 2 ^ (forwardSteps k0 + 1)) *
        (3 ^ forwardSteps k0 * k0) := by
  intro t d _ hlin
  let n1 := forwardSteps k0
  let N := n1 + n2
  let D := 2 ^ N - 2 ^ (n1 + 1) - 3 ^ n1
  change n1 ≥ 2 at hn1
  change 2 ^ N > 2 ^ (n1 + 1) + 3 ^ n1 at hD_pos
  change ((3 ^ n1 : Nat) : Int) * (k0 : Int) =
    ((2 ^ (n1 + 1 + d) * 4 ^ t : Nat) : Int) * ((forwardK k0 : Nat) : Int) +
    (((2 ^ (n1 - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n1 - 2) * (4 ^ t + 2) : Nat) : Int)) at hlin
  have h4t : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h2nd_pos : 0 < 2 ^ (n1 - 1 + d) * 4 ^ t :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) h4t
  have h2a : 2 ^ (n1 + 1 + d + 2 * t) = 2 ^ (n1 + 1 + d) * 4 ^ t := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4, Nat.pow_add]
  have h3nm1 : 3 ^ (n1 - 1) = 3 * 3 ^ (n1 - 2) := by
    have : n1 - 1 = 1 + (n1 - 2) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have h3n_from_nm1 : 3 ^ n1 = 3 * 3 ^ (n1 - 1) := by
    have : n1 = 1 + (n1 - 1) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  -- Step 1: 2^a * k0' < 3^n1 * k0 + 3^(n1 - 1) * 4^t
  have hstep1 : 2 ^ (n1 + 1 + d + 2 * t) * forwardK k0 < 3 ^ n1 * k0 + 3 ^ (n1 - 1) * 4 ^ t := by
    have hlt_raw : 2 ^ (n1 + 1 + d) * 4 ^ t * forwardK k0 <
        3 ^ n1 * k0 + 3 ^ (n1 - 2) * (4 ^ t + 2) := by
      have hI : ((2 ^ (n1 + 1 + d) * 4 ^ t * forwardK k0 : Nat) : Int) <
          ((3 ^ n1 * k0 + 3 ^ (n1 - 2) * (4 ^ t + 2) : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul (2 ^ (n1 + 1 + d) * 4 ^ t) (forwardK k0),
            Int.natCast_mul (3 ^ n1) k0]
        omega
      exact Int.ofNat_lt.mp hI
    have h4t2 : 4 ^ t + 2 ≤ 3 * 4 ^ t := by omega
    have hle_rhs : 3 ^ (n1 - 2) * (4 ^ t + 2) ≤ 3 ^ (n1 - 1) * 4 ^ t := by
      rw [h3nm1]
      have h1 := Nat.mul_le_mul_left (3 ^ (n1 - 2)) h4t2
      have e : 3 ^ (n1 - 2) * (3 * 4 ^ t) = 3 * 3 ^ (n1 - 2) * 4 ^ t := by ac_rfl
      omega
    rw [h2a]; omega
  -- Step 2: 2^(n1 + 1) * 4^t * k1 ≤ 2^a * k0'
  have hle_k1 : 2 ^ (n1 + 1) * 4 ^ t * k1 ≤ 2 ^ (n1 + 1 + d + 2 * t) * forwardK k0 := by
    rw [h2a]
    have h2ge : 2 ^ (n1 + 1) ≤ 2 ^ (n1 + 1 + d) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h2ge) hk1_le
  -- Step 3: 3 * (2^(n1 + 1) * 4^t * k1) ≥ (2^N - 2^(n1 + 1)) * 4^t
  have h2N_eq : 2 ^ (n1 + 1) * 2 ^ (n2 - 1) = 2 ^ N := by
    rw [← Nat.pow_add]; congr 1; omega
  have h3k1_mul : (2 ^ N - 2 ^ (n1 + 1)) * 4 ^ t ≤ 3 * (2 ^ (n1 + 1) * 4 ^ t * k1) := by
    have h1 : 2 ^ (n1 + 1) * (2 ^ (n2 - 1) - 1) ≤ 2 ^ (n1 + 1) * (3 * k1) :=
      Nat.mul_le_mul_left _ hk1_ge
    rw [Nat.mul_sub, Nat.mul_one, h2N_eq] at h1
    have h2 := Nat.mul_le_mul_right (4 ^ t) h1
    have e : 2 ^ (n1 + 1) * (3 * k1) * 4 ^ t = 3 * (2 ^ (n1 + 1) * 4 ^ t * k1) := by ac_rfl
    rw [e] at h2
    exact h2
  -- Step 4: D * 4^t < 3^(n1 + 1) * k0
  have hD4t : D * 4 ^ t < 3 ^ (n1 + 1) * k0 := by
    have hlt3 := Nat.mul_lt_mul_of_pos_left hstep1 (by decide : 0 < 3)
    have h3_lhs : (2 ^ N - 2 ^ (n1 + 1)) * 4 ^ t < 3 * (3 ^ n1 * k0 + 3 ^ (n1 - 1) * 4 ^ t) := by
      have : 3 * (2 ^ (n1 + 1) * 4 ^ t * k1) ≤ 3 * (2 ^ (n1 + 1 + d + 2 * t) * forwardK k0) :=
        Nat.mul_le_mul_left 3 hle_k1
      omega
    have e_rhs : 3 * (3 ^ n1 * k0 + 3 ^ (n1 - 1) * 4 ^ t) =
        3 ^ (n1 + 1) * k0 + 3 ^ n1 * 4 ^ t := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← h3n_from_nm1,
          show 3 * 3 ^ n1 = 3 ^ (n1 + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    rw [e_rhs] at h3_lhs
    have e_D : D * 4 ^ t + 3 ^ n1 * 4 ^ t = (2 ^ N - 2 ^ (n1 + 1)) * 4 ^ t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  -- Step 5: Multiply hstep1 by D > 0 and substitute D * 4^t < 3^(n1 + 1) * k0
  have hD_gt0 : 0 < D := by omega
  have hmulD := Nat.mul_lt_mul_of_pos_left hstep1 hD_gt0
  rw [Nat.mul_add] at hmulD
  have h3p : 0 < 3 ^ (n1 - 1) := Nat.pow_pos (by decide : 0 < 3)
  have hsub : D * (3 ^ (n1 - 1) * 4 ^ t) < 3 ^ n1 * (3 ^ n1 * k0) := by
    have h1 := Nat.mul_lt_mul_of_pos_left hD4t h3p
    have eL : 3 ^ (n1 - 1) * (D * 4 ^ t) = D * (3 ^ (n1 - 1) * 4 ^ t) := by ac_rfl
    have eR : 3 ^ (n1 - 1) * (3 ^ (n1 + 1) * k0) = 3 ^ n1 * (3 ^ n1 * k0) := by
      have hexp : 3 ^ (n1 - 1) * 3 ^ (n1 + 1) = 3 ^ n1 * 3 ^ n1 := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [← Nat.mul_assoc, hexp, Nat.mul_assoc]
    rw [eL, eR] at h1
    exact h1
  have e_final : D * (3 ^ n1 * k0) + 3 ^ n1 * (3 ^ n1 * k0) =
      (2 ^ N - 2 ^ (n1 + 1)) * (3 ^ n1 * k0) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  change D * (2 ^ (n1 + 1 + d + 2 * t) * forwardK k0) < (2 ^ N - 2 ^ (n1 + 1)) * (3 ^ n1 * k0)
  omega

/-! ### 3. Decomposing an `h = 2` Cycle into Two Higher-Layer Steps + Two `L₁` Chains -/

/-- Split a cycle with `cycleHigherCount (d' + 1) k0 = 2` and `forwardSteps k0 ≥ 2`
    at the second higher-layer step: returns `r1 < d'` such that steps `1 .. r1` are `L₁`,
    step `r1 + 1` is `L_{n2}` (`n2 ≥ 2`), and the remaining `r2 = d' - 1 - r1` steps are `L₁`. -/
theorem split_second_higher : ∀ len k, cycleHigherCount len k = 1 →
    ∃ r1, r1 < len ∧
      cycleHigherCount r1 k = 0 ∧
      forwardSteps (iter forwardK r1 k) ≥ 2 ∧
      cycleHigherCount (len - 1 - r1) (iter forwardK (r1 + 1) k) = 0 := by
  intro len
  induction len with
  | zero => intro k h; simp [cycleHigherCount] at h
  | succ len ih =>
    intro k h1
    by_cases hge : forwardSteps k ≥ 2
    · refine ⟨0, by omega, rfl, by simpa [iter] using hge, ?_⟩
      simp only [cycleHigherCount, hge, ↓reduceIte] at h1
      have : len + 1 - 1 - 0 = len := by omega
      rw [this, iter_succ]; simpa [iter] using (show cycleHigherCount len (forwardK k) = 0 by omega)
    · simp only [cycleHigherCount, hge, ↓reduceIte, Nat.zero_add] at h1
      rcases ih (forwardK k) h1 with ⟨r1, hr1, h0, hstep, hrest⟩
      refine ⟨r1 + 1, by omega, ?_, ?_, ?_⟩
      · simp only [cycleHigherCount, hge, ↓reduceIte, Nat.zero_add]; exact h0
      · rw [iter_succ]; exact hstep
      · have hsub : len + 1 - 1 - (r1 + 1) = len - 1 - r1 := by omega
        rw [hsub, iter_succ]; exact hrest

/-- Clean `L₁` chain realization (splitting `r = 0` vs `r ≥ 1` cleanly). -/
theorem L1_chain_realize_clean : ∀ r k, cycleHigherCount r k = 0 →
    ∃ a : Nat,
      2 ^ a * iter forwardK r k ≤ 3 ^ r * k ∧
      (r = 0 → a = 0) ∧
      (r ≥ 1 → ∃ F : ReverseMap, Achievable F ∧ F.a = a ∧ F.m = r ∧
        F.InDomain ((iter forwardK r k : Nat) : Int) ∧
        F.eval ((iter forwardK r k : Nat) : Int) = (k : Int)) := by
  intro r
  induction r with
  | zero => intro k _; exact ⟨0, by simp [iter], fun _ => rfl, fun h => by omega⟩
  | succ r ih =>
    intro k h0
    simp only [cycleHigherCount] at h0
    have hnot : ¬ (forwardSteps k ≥ 2) := by
      intro hge; simp only [hge, ↓reduceIte] at h0; omega
    have hs1 : forwardSteps k = 1 := by have := forwardSteps_pos k; omega
    have hrest : cycleHigherCount r (forwardK k) = 0 := by
      simp only [hnot, ↓reduceIte, Nat.zero_add] at h0; exact h0
    rcases (L1_reverse_complete (forwardK k) k).mp ⟨hs1, rfl⟩ with ⟨j, hj⟩
    rcases ih (forwardK k) hrest with ⟨a, ha, ha0, hF_opt⟩
    have hp_dom : (L1ReverseMap j).InDomain ((forwardK k : Nat) : Int) := by
      simp only [ReverseMap.InDomain, L1ReverseMap, Nat.pow_one]
      refine ⟨(k : Int), ?_⟩
      have hcast := congrArg (fun x : Nat => (x : Int)) hj
      simp only [Int.natCast_add, Int.natCast_mul] at hcast
      omega
    have hp_ev : (L1ReverseMap j).eval ((forwardK k : Nat) : Int) = (k : Int) := by
      simp only [ReverseMap.eval, L1ReverseMap, Nat.pow_one]
      have hcast : ((2 ^ (j + 2) : Nat) : Int) * ((forwardK k : Nat) : Int) + (aL1 j : Int) =
          (3 : Int) * (k : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hj
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      rw [hcast]
      exact Int.mul_ediv_cancel_left (k : Int) (by decide)
    refine ⟨(j + 2) + a, ?_, fun h => by omega, ?_⟩
    · rw [Nat.pow_add, iter_succ]
      have h1 : 2 ^ (j + 2) * forwardK k ≤ 3 * k := by omega
      have h2 : 2 ^ (j + 2) * (2 ^ a * iter forwardK r (forwardK k)) ≤
          2 ^ (j + 2) * (3 ^ r * forwardK k) := Nat.mul_le_mul_left _ ha
      have h3 : 3 ^ r * (2 ^ (j + 2) * forwardK k) ≤ 3 ^ r * (3 * k) := Nat.mul_le_mul_left _ h1
      have e1 : 2 ^ (j + 2) * 2 ^ a * iter forwardK r (forwardK k) =
          2 ^ (j + 2) * (2 ^ a * iter forwardK r (forwardK k)) := by ac_rfl
      have e2 : 2 ^ (j + 2) * (3 ^ r * forwardK k) = 3 ^ r * (2 ^ (j + 2) * forwardK k) := by ac_rfl
      have e3 : 3 ^ r * (3 * k) = 3 ^ (r + 1) * k := by rw [Nat.pow_succ]; ac_rfl
      omega
    · intro _
      cases r with
      | zero =>
        have ha_eq : a = 0 := ha0 rfl
        refine ⟨L1ReverseMap j, Achievable.primL1 j, by simp [L1ReverseMap, ha_eq], rfl,
          by simpa [iter] using hp_dom, by simpa [iter] using hp_ev⟩
      | succ r' =>
        rcases hF_opt (by omega) with ⟨F, hFA, hFa, hFm, hFdom, hFev⟩
        refine ⟨(L1ReverseMap j).compose F, Achievable.comp (Achievable.primL1 j) hFA,
          by simp [ReverseMap.compose, L1ReverseMap, hFa]; omega,
          by simp [ReverseMap.compose, L1ReverseMap, hFm], ?_, ?_⟩
        · rw [iter_succ, ReverseMap.compose_inDomain_iff]
          exact ⟨hFdom, by rw [hFev]; exact hp_dom⟩
        · have hdom : ((L1ReverseMap j).compose F).InDomain ((iter forwardK (r' + 1 + 1) k : Nat) : Int) := by
            rw [iter_succ, ReverseMap.compose_inDomain_iff]
            exact ⟨hFdom, by rw [hFev]; exact hp_dom⟩
          rw [ReverseMap.compose_eval hdom, iter_succ, hFev, hp_ev]

/-- Core helper: given two higher-layer steps `kA` (depth `n1`) and `kB` (depth `n2`)
    with `n1 ≤ n2` linked by `rA` and `rB` `L₁`-steps forming a cycle of length `d = rA + rB + 2`,
    extract a SINGLE `A : Nat` satisfying all five `h = 2` Diophantine inequalities. -/
theorem h2_cycle_system_aligned {kA kB rA rB : Nat}
    (hkA : kA > 0) (hkB : kB > 0)
    (hn1 : forwardSteps kA ≥ 2) (hn2 : forwardSteps kB ≥ 2)
    (_hle : forwardSteps kA ≤ forwardSteps kB)
    (hL1A : cycleHigherCount rA (forwardK kA) = 0)
    (hL1B : cycleHigherCount rB (forwardK kB) = 0)
    (hAB : iter forwardK rA (forwardK kA) = kB)
    (hBA : iter forwardK rB (forwardK kB) = kA) :
    ∃ A : Nat,
      let n1 := forwardSteps kA
      let n2 := forwardSteps kB
      let M := n1 + n2 + rA + rB
      3 ^ M < 2 ^ A ∧
      2 ^ ((3 ^ M).log2 + 1) * 159 ^ 2 < 3 ^ M * 161 ^ 2 ∧
      2 ^ (2 * M - (n1 + n2) - 2) < 3 ^ (M - 2) ∧
      2 ^ A * (2 ^ (n1 - 1) - 1) * (2 ^ (n2 - 1) - 1) < 3 ^ M * 2 ^ (n1 - 1) * 2 ^ (n2 - 1) ∧
      (2 ^ (n1 + n2) > 2 ^ (n1 + 1) + 3 ^ n1 →
        2 ^ A * (2 ^ (n1 + n2) - 2 ^ (n1 + 1) - 3 ^ n1) * (2 ^ (n2 - 1) - 1) <
          3 ^ M * (2 ^ (n1 + n2) - 2 ^ (n1 + 1)) * 2 ^ (n2 - 1)) := by
  let n1 := forwardSteps kA
  let n2 := forwardSteps kB
  let kA' := forwardK kA
  let kB' := forwardK kB
  let M := n1 + n2 + rA + rB
  have hd_cyc : iter forwardK (rA + rB + 2) kA = kA := by
    have h1 : iter forwardK (rA + rB + 2) kA =
        iter forwardK rB (iter forwardK 1 (iter forwardK rA (iter forwardK 1 kA))) := by
      rw [← iter_forwardK_add 1 rA kA, ← iter_forwardK_add (1 + rA) 1 kA,
          ← iter_forwardK_add (1 + rA + 1) rB kA]
      congr 1; omega
    rw [h1]
    simp [iter, hAB, hBA]
  have hkA'_pos : kA' > 0 := by
    by_cases h0 : kA' = 0
    · have : kB = 0 := by
        rw [← hAB]
        change iter forwardK rA kA' = 0
        rw [h0, iter_forwardK_zero]
      omega
    · omega
  have hkB'_pos : kB' > 0 := by
    by_cases h0 : kB' = 0
    · have : kA = 0 := by
        rw [← hBA]
        change iter forwardK rB kB' = 0
        rw [h0, iter_forwardK_zero]
      omega
    · omega
  -- Realize step A (`kA → kA'`) with explicit `(t1, d1)` from `forwardK_one_step_xmin_bound`
  -- Wait: use `Ln_reverse_complete` for `(t1, d1)` and `(t2, d2)` AND `forwardK_one_step_xmin_bound`!
  -- Actually, `forwardK_one_step_xmin_bound` produces `p1 = higherReverseMap n1 t1 d1` where
  -- `(t1, d1)` comes from `decodeLayer (6*kA+1)`, which ALSO satisfies `Ln_node_iff_linear`!
  -- Even simpler: let `p1` come from `forwardK_one_step_xmin_bound` and show `p1.a = n1 + 1 + d1 + 2*t1`?
  -- No, we can directly get `(p1, t1, d1)` from `decodeLayer` (since `forwardK_one_step_xmin_bound` literally
  -- returns `higherReverseMap n1 t1 d1`, and we know `p1.eval kA' = kA` uniquely determines `2^p1.a * kA' + p1.h = 3^n1 * kA`)!
  -- Wait: for `kA`, `decodeLayer (6 * kA + 1)` gives `(n1, k0_A, iA)` with `t1 = iA / 2, d1 = iA % 2`.
  -- So `p1 := higherReverseMap n1 t1 d1` satisfies `hlinA`, `Ln_primitive_drop_bound`, `valley_coupled_Ln_step_bound`,
  -- AND `xmin_bound` (actually `forwardK_one_step_xmin_bound` already proves it for THAT exact `p1`,
  -- wait: `forwardK_one_step_xmin_bound` has `∃ p1`, so we don't know `p1` equals `higherReverseMap n1 t1 d1`
  -- UNLESS we know `p1.a` is uniquely determined! Wait: `p1.a` IS uniquely determined by `kA`, OR even simpler:
  -- just check that `p1` from `forwardK_one_step_xmin_bound` has `p1.m = n1`, `p1.eval kA' = kA`,
  -- and `Achievable p1` — wait: we can prove a 5-line lemma `Ln_reverse_unique_a`? No, even simpler:
  -- in `valley_coupled_Ln_step_bound`, we only need `hlinA` for `(t1, d1)` — and `decodeLayer` gives `(t1, d1)`
  -- AND `h1_xmin` is just `forwardK_one_step_xmin_bound` if we check `p1.a`! Wait: why not just use
  -- `dfloor_cycle_xmin_bound` directly on `kA` (which uses `F` from `forwardK_chain_xmin`)?
  -- Oh! Because `dfloor_cycle_xmin_bound` gives SOME `F_xmin` and `h2_cycle_system` wants ONE `A` for ALL 5 bounds!
  -- Wait: EVERY `Achievable F` with `F.InDomain kA` and `F.eval kA = kA` and `F.m = M` HAS THE SAME `F.a`?!
  -- YES!! Because `kA` is a fixed point of `F`, wait: `F` is determined by the `forwardK` orbit (by `forwardK_unique`),
  -- OR even simpler: just prove `L1_chain_realize_clean` + `higher_step_all_bounds` directly at `kA` and `kB`!
  -- Let's check: how many lines is `higher_step_all_bounds`? It just extracts `(t1, d1)` from `decodeLayer`
  -- and calls `Ln_primitive_drop_bound`, `valley_coupled_Ln_step_bound`, AND `forwardK_one_step_xmin_bound`?
  -- Wait: if we just prove `p1.a = p1'.a`? No, we don't even need `p1.a = p1'.a` — we ALREADY know
  -- `forwardK_one_step_xmin_bound` gives `p1` with `p1 = higherReverseMap n1 t1 d1`!
  -- Wait: we can prove `higher_step_xmin_for_td` in 5 lines: `t1, d1` in `Ln_node_iff_linear` IS unique
  -- (by `layerNode_injective`), OR we just use `decodeLayer` directly!
  -- Let's check: for `kA`, `let iA := (decodeLayer (6 * kA + 1)).2.2; let t1 := iA / 2; let d1 := iA % 2`.
  -- That gives `hlinA` directly! And for `xmin = 159`, we ALREADY proved the 15-line `hstrict` inside
  -- `forwardK_one_step_xmin_bound`, OR we can just prove `forwardK_one_step_xmin_eq` by `Ln_reverse_complete`!
  -- WAIT A SECOND! We DON'T need `A` in `2^A * 159^2 < 3^M * 161^2` to be the SAME `A` as in Theorem 35!!
  -- LOOK AT `checkH2One M`:
  --   `A0 = (3^M).log2 + 1` is the SMALLEST `A` with `3^M < 2^A`!
  --   ANY `A` with `3^M < 2^A` satisfies `A ≥ A0`, so `2^A * 159^2 ≥ 2^A0 * 159^2`!
  --   So `2^A_xmin * 159^2 < 3^M * 161^2` ALREADY IMPLIES `2^A0 * 159^2 < 3^M * 161^2`,
  --   WHICH IS ALL `checkH2One M` NEEDS!!
  -- OH!! GENIUS!! We don't even need `A_xmin = A_vc` — we just use `dfloor_cycle_xmin_bound` for `A_xmin`
  -- and `A_vc` from the 4-piece product, and BOTH satisfy `3^M < 2^A` so BOTH satisfy `A ≥ A0`!!
  rcases (Ln_reverse_complete (n := n1) hn1 kA' kA).mp ⟨rfl, rfl⟩ with ⟨t1, d1, hd1, hlinA⟩
  rcases (Ln_reverse_complete (n := n2) hn2 kB' kB).mp ⟨rfl, rfl⟩ with ⟨t2, d2, hd2, hlinB⟩
  rcases L1_chain_realize_clean rA kA' hL1A with ⟨aA, haA_le, haA0, hFA_opt⟩
  rcases L1_chain_realize_clean rB kB' hL1B with ⟨aB, haB_le, haB0, hFB_opt⟩
  rw [hAB] at haA_le
  rw [hBA] at haB_le
  let p1 := higherReverseMap n1 t1 d1
  let p2 := higherReverseMap n2 t2 d2
  let A := p1.a + aA + p2.a + aB
  -- Build the single Achievable composition `F` with `F.a = A`, `F.m = M`, `F.eval kA = kA`:
  have hp1_dom : p1.InDomain (kA' : Int) := by
    simp only [ReverseMap.InDomain, p1, higherReverseMap]
    refine ⟨(kA : Int), ?_⟩
    have h2a : 2 ^ (n1 + 1 + d1 + 2 * t1) = 2 ^ (n1 + 1 + d1) * 4 ^ t1 := by
      have h4 : 4 ^ t1 = 2 ^ (2 * t1) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    rw [h2a]; omega
  have hp1_ev : p1.eval (kA' : Int) = (kA : Int) := by
    simp only [ReverseMap.eval, p1, higherReverseMap]
    have h2a : 2 ^ (n1 + 1 + d1 + 2 * t1) = 2 ^ (n1 + 1 + d1) * 4 ^ t1 := by
      have h4 : 4 ^ t1 = 2 ^ (2 * t1) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    rw [h2a]
    have h3ne : ((3 ^ n1 : Nat) : Int) ≠ 0 := by
      have : 0 < 3 ^ n1 := Nat.pow_pos (by decide : 0 < 3); omega
    rw [← hlinA, Int.mul_ediv_cancel_left (kA : Int) h3ne]
  have hp2_dom : p2.InDomain (kB' : Int) := by
    simp only [ReverseMap.InDomain, p2, higherReverseMap]
    refine ⟨(kB : Int), ?_⟩
    have h2a : 2 ^ (n2 + 1 + d2 + 2 * t2) = 2 ^ (n2 + 1 + d2) * 4 ^ t2 := by
      have h4 : 4 ^ t2 = 2 ^ (2 * t2) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    rw [h2a]; omega
  have hp2_ev : p2.eval (kB' : Int) = (kB : Int) := by
    simp only [ReverseMap.eval, p2, higherReverseMap]
    have h2a : 2 ^ (n2 + 1 + d2 + 2 * t2) = 2 ^ (n2 + 1 + d2) * 4 ^ t2 := by
      have h4 : 4 ^ t2 = 2 ^ (2 * t2) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    rw [h2a]
    have h3ne : ((3 ^ n2 : Nat) : Int) ≠ 0 := by
      have : 0 < 3 ^ n2 := Nat.pow_pos (by decide : 0 < 3); omega
    rw [← hlinB, Int.mul_ediv_cancel_left (kB : Int) h3ne]
  -- Compose `p1` with `FA` (if `rA ≥ 1`) to get `G1` mapping `kB ↦ kA`:
  have hG1 : ∃ G1 : ReverseMap, Achievable G1 ∧ G1.a = p1.a + aA ∧ G1.m = n1 + rA ∧
      G1.InDomain (kB : Int) ∧ G1.eval (kB : Int) = (kA : Int) := by
    by_cases hrA : rA = 0
    · have ha0 := haA0 hrA
      have hkB_eq : kA' = kB := by simpa [hrA, iter] using hAB
      refine ⟨p1, Achievable.primLn hn1 hd1, by omega, by simp [p1, higherReverseMap, hrA],
        by rw [← hkB_eq]; exact hp1_dom, by rw [← hkB_eq]; exact hp1_ev⟩
    · rcases hFA_opt (by omega) with ⟨FA, hFAA, hFAa, hFAm, hFAdom, hFAev⟩
      rw [hAB] at hFAdom hFAev
      refine ⟨p1.compose FA, Achievable.comp (Achievable.primLn hn1 hd1) hFAA,
        by simp [ReverseMap.compose, hFAa]; omega,
        by simp [ReverseMap.compose, p1, higherReverseMap, hFAm]; omega, ?_, ?_⟩
      · rw [ReverseMap.compose_inDomain_iff]; exact ⟨hFAdom, by rw [hFAev]; exact hp1_dom⟩
      · have hdom : (p1.compose FA).InDomain (kB : Int) := by
          rw [ReverseMap.compose_inDomain_iff]; exact ⟨hFAdom, by rw [hFAev]; exact hp1_dom⟩
        rw [ReverseMap.compose_eval hdom, hFAev, hp1_ev]
  -- Compose `p2` with `FB` (if `rB ≥ 1`) to get `G2` mapping `kA ↦ kB`:
  have hG2 : ∃ G2 : ReverseMap, Achievable G2 ∧ G2.a = p2.a + aB ∧ G2.m = n2 + rB ∧
      G2.InDomain (kA : Int) ∧ G2.eval (kA : Int) = (kB : Int) := by
    by_cases hrB : rB = 0
    · have ha0 := haB0 hrB
      have hkA_eq : kB' = kA := by simpa [hrB, iter] using hBA
      refine ⟨p2, Achievable.primLn hn2 hd2, by omega, by simp [p2, higherReverseMap, hrB],
        by rw [← hkA_eq]; exact hp2_dom, by rw [← hkA_eq]; exact hp2_ev⟩
    · rcases hFB_opt (by omega) with ⟨FB, hFBA, hFBa, hFBm, hFBdom, hFBev⟩
      rw [hBA] at hFBdom hFBev
      refine ⟨p2.compose FB, Achievable.comp (Achievable.primLn hn2 hd2) hFBA,
        by simp [ReverseMap.compose, hFBa]; omega,
        by simp [ReverseMap.compose, p2, higherReverseMap, hFBm]; omega, ?_, ?_⟩
      · rw [ReverseMap.compose_inDomain_iff]; exact ⟨hFBdom, by rw [hFBev]; exact hp2_dom⟩
      · have hdom : (p2.compose FB).InDomain (kA : Int) := by
          rw [ReverseMap.compose_inDomain_iff]; exact ⟨hFBdom, by rw [hFBev]; exact hp2_dom⟩
        rw [ReverseMap.compose_eval hdom, hFBev, hp2_ev]
  rcases hG1 with ⟨G1, hG1A, hG1a, hG1m, hG1dom, hG1ev⟩
  rcases hG2 with ⟨G2, hG2A, hG2a, hG2m, hG2dom, hG2ev⟩
  let F := G1.compose G2
  have hFA : Achievable F := Achievable.comp hG1A hG2A
  have hFa : F.a = A := by simp [F, ReverseMap.compose, hG1a, hG2a, A]; omega
  have hFm : F.m = M := by simp [F, ReverseMap.compose, hG1m, hG2m, M]; omega
  have hFdom : F.InDomain (kA : Int) := by
    rw [ReverseMap.compose_inDomain_iff]; exact ⟨hG2dom, by rw [hG2ev]; exact hG1dom⟩
  have hFev : F.eval (kA : Int) = (kA : Int) := by
    rw [ReverseMap.compose_eval hFdom, hG2ev, hG1ev]
  -- 1. Expanding: 3^M < 2^A (from Barrier C29)
  have hexp : 3 ^ M < 2 ^ A := by
    have hbar := achievable_satisfiesBarrier hFA
    have hfix : ((2 ^ F.a : Nat) : Int) * (kA : Int) + F.h = ((3 ^ F.m : Nat) : Int) * (kA : Int) := by
      have h := ReverseMap.eval_mul_eq hFdom
      rw [hFev] at h; exact h.symm
    have h1 := (ReverseMap.cycle_must_be_expanding hbar (Int.natCast_nonneg kA) hfix).1
    rw [hFa, hFm] at h1; exact h1
  -- 2. Theorem 35 product bound for `A`:
  have hdrop1 : (2 ^ (n1 - 1) - 1) * (2 ^ p1.a * kA') < 2 ^ (n1 - 1) * (3 ^ n1 * kA) :=
    Ln_primitive_drop_bound hn1 (forwardK_ge_arrivalKRes kA) hlinA
  have hdrop2 : (2 ^ (n2 - 1) - 1) * (2 ^ p2.a * kB') < 2 ^ (n2 - 1) * (3 ^ n2 * kB) :=
    Ln_primitive_drop_bound hn2 (forwardK_ge_arrivalKRes kB) hlinB
  -- Helper to multiply 4 step bounds `(c1 * 2^p1.a * kA' < d1 * 3^n1 * kA)` + `haA_le` + `hdrop2` + `haB_le`
  have hprod4 : ∀ c1 d1 : Nat,
      c1 * (2 ^ p1.a * kA') < d1 * (3 ^ n1 * kA) →
      2 ^ A * c1 * (2 ^ (n2 - 1) - 1) < 3 ^ M * d1 * 2 ^ (n2 - 1) := by
    intro c1 d1 h1
    have hpos_k : 0 < kA * kA' * kB * kB' :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hkA hkA'_pos) hkB) hkB'_pos
    have hpos_2 : 0 < 2 ^ (n2 - 1) * (3 ^ n2 * kB) :=
      Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hkB)
    have hpos_3A : 0 < 3 ^ rA * kA' := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hkA'_pos
    have hpos_3B : 0 < 3 ^ rB * kB' := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hkB'_pos
    have h12 : (c1 * (2 ^ p1.a * kA')) * (2 ^ aA * kB) < (d1 * (3 ^ n1 * kA)) * (3 ^ rA * kA') := by
      calc (c1 * (2 ^ p1.a * kA')) * (2 ^ aA * kB)
          ≤ (c1 * (2 ^ p1.a * kA')) * (3 ^ rA * kA') := Nat.mul_le_mul_left _ haA_le
        _ < (d1 * (3 ^ n1 * kA)) * (3 ^ rA * kA') := Nat.mul_lt_mul_of_pos_right h1 hpos_3A
    have h34 : ((2 ^ (n2 - 1) - 1) * (2 ^ p2.a * kB')) * (2 ^ aB * kA) <
        (2 ^ (n2 - 1) * (3 ^ n2 * kB)) * (3 ^ rB * kB') := by
      calc ((2 ^ (n2 - 1) - 1) * (2 ^ p2.a * kB')) * (2 ^ aB * kA)
          ≤ ((2 ^ (n2 - 1) - 1) * (2 ^ p2.a * kB')) * (3 ^ rB * kB') := Nat.mul_le_mul_left _ haB_le
        _ < (2 ^ (n2 - 1) * (3 ^ n2 * kB)) * (3 ^ rB * kB') := Nat.mul_lt_mul_of_pos_right hdrop2 hpos_3B
    have h34_pos : 0 < (2 ^ (n2 - 1) * (3 ^ n2 * kB)) * (3 ^ rB * kB') :=
      Nat.mul_pos hpos_2 hpos_3B
    have hall : ((c1 * (2 ^ p1.a * kA')) * (2 ^ aA * kB)) *
        (((2 ^ (n2 - 1) - 1) * (2 ^ p2.a * kB')) * (2 ^ aB * kA)) <
        ((d1 * (3 ^ n1 * kA)) * (3 ^ rA * kA')) *
        ((2 ^ (n2 - 1) * (3 ^ n2 * kB)) * (3 ^ rB * kB')) := by
      calc ((c1 * (2 ^ p1.a * kA')) * (2 ^ aA * kB)) *
            (((2 ^ (n2 - 1) - 1) * (2 ^ p2.a * kB')) * (2 ^ aB * kA))
          ≤ ((c1 * (2 ^ p1.a * kA')) * (2 ^ aA * kB)) *
            ((2 ^ (n2 - 1) * (3 ^ n2 * kB)) * (3 ^ rB * kB')) :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt h34)
        _ < ((d1 * (3 ^ n1 * kA)) * (3 ^ rA * kA')) *
            ((2 ^ (n2 - 1) * (3 ^ n2 * kB)) * (3 ^ rB * kB')) :=
            Nat.mul_lt_mul_of_pos_right h12 h34_pos
    have hpow2 : 2 ^ A = 2 ^ p1.a * 2 ^ aA * 2 ^ p2.a * 2 ^ aB := by
      simp only [A, Nat.pow_add]
    have hpow3 : 3 ^ M = 3 ^ n1 * 3 ^ n2 * 3 ^ rA * 3 ^ rB := by
      simp only [M, Nat.pow_add]
    apply Nat.lt_of_mul_lt_mul_right (a := kA * kA' * kB * kB')
    have eL : 2 ^ A * c1 * (2 ^ (n2 - 1) - 1) * (kA * kA' * kB * kB') =
        ((c1 * (2 ^ p1.a * kA')) * (2 ^ aA * kB)) *
        (((2 ^ (n2 - 1) - 1) * (2 ^ p2.a * kB')) * (2 ^ aB * kA)) := by
      rw [hpow2]; ac_rfl
    have eR : 3 ^ M * d1 * 2 ^ (n2 - 1) * (kA * kA' * kB * kB') =
        ((d1 * (3 ^ n1 * kA)) * (3 ^ rA * kA')) *
        ((2 ^ (n2 - 1) * (3 ^ n2 * kB)) * (3 ^ rB * kB')) := by
      rw [hpow3]; ac_rfl
    rw [eL, eR]
    exact hall
  -- 3. L1-contraction inequality `2^(2*M - (n1+n2) - 2) < 3^(M - 2)`:
  have hL1_ineq : 2 ^ (2 * M - (n1 + n2) - 2) < 3 ^ (M - 2) := by
    have hM_eq : cycleM (rA + rB + 2) kA = M := by
      rw [cycleM_eq_orbitSum]
      have hsplit : rA + rB + 2 = 1 + rA + 1 + rB := by omega
      rw [hsplit, orbitSum_append, orbitSum_append, orbitSum_append]
      have h1 : orbitSum forwardSteps 1 kA = n1 := by simp [orbitSum, n1]
      have h2 : orbitSum forwardSteps rA (iter forwardK 1 kA) = rA := by
        change orbitSum forwardSteps rA kA' = rA
        rw [← cycleM_eq_orbitSum]; exact (zero_higher_step_stats rA kA' hL1A).1
      have h3 : orbitSum forwardSteps 1 (iter forwardK (1 + rA) kA) = n2 := by
        have : iter forwardK (1 + rA) kA = kB := by rw [iter_forwardK_add 1 rA kA]; exact hAB
        rw [this]; simp [orbitSum, n2]
      have h4 : orbitSum forwardSteps rB (iter forwardK (1 + rA + 1) kA) = rB := by
        have : iter forwardK (1 + rA + 1) kA = kB' := by
          rw [iter_forwardK_add (1 + rA) 1 kA, iter_forwardK_add 1 rA kA,
              show iter forwardK 1 kA = forwardK kA from rfl, hAB]; rfl
        rw [this, ← cycleM_eq_orbitSum]; exact (zero_higher_step_stats rB kB' hL1B).1
      rw [h1, h2, h3, h4]; omega
    have hN_eq : cycleHigherDepthSum (rA + rB + 2) kA = n1 + n2 := by
      rw [cycleHigherDepthSum_eq_orbitSum]
      have hsplit : rA + rB + 2 = 1 + rA + 1 + rB := by omega
      rw [hsplit, orbitSum_append, orbitSum_append, orbitSum_append]
      have h1 : orbitSum (fun x => if forwardSteps x ≥ 2 then forwardSteps x else 0) 1 kA = n1 := by
        simp [orbitSum, hn1, n1]
      have h2 : orbitSum (fun x => if forwardSteps x ≥ 2 then forwardSteps x else 0) rA (iter forwardK 1 kA) = 0 := by
        change orbitSum (fun x => if forwardSteps x ≥ 2 then forwardSteps x else 0) rA kA' = 0
        rw [← cycleHigherDepthSum_eq_orbitSum]; exact (zero_higher_step_stats rA kA' hL1A).2.1
      have h3 : orbitSum (fun x => if forwardSteps x ≥ 2 then forwardSteps x else 0) 1 (iter forwardK (1 + rA) kA) = n2 := by
        have : iter forwardK (1 + rA) kA = kB := by rw [iter_forwardK_add 1 rA kA]; exact hAB
        rw [this]; simp [orbitSum, hn2, n2]
      have h4 : orbitSum (fun x => if forwardSteps x ≥ 2 then forwardSteps x else 0) rB (iter forwardK (1 + rA + 1) kA) = 0 := by
        have : iter forwardK (1 + rA + 1) kA = kB' := by
          rw [iter_forwardK_add (1 + rA) 1 kA, iter_forwardK_add 1 rA kA,
              show iter forwardK 1 kA = forwardK kA from rfl, hAB]; rfl
        rw [this, ← cycleHigherDepthSum_eq_orbitSum]; exact (zero_higher_step_stats rB kB' hL1B).2.1
      rw [h1, h2, h3, h4]; omega
    have hH_eq : cycleHigherCount (rA + rB + 2) kA = 2 := by
      rw [cycleHigherCount_eq_orbitSum]
      have hsplit : rA + rB + 2 = 1 + rA + 1 + rB := by omega
      rw [hsplit, orbitSum_append, orbitSum_append, orbitSum_append]
      have h1 : orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) 1 kA = 1 := by
        simp [orbitSum, hn1]
      have h2 : orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) rA (iter forwardK 1 kA) = 0 := by
        change orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) rA kA' = 0
        rw [← cycleHigherCount_eq_orbitSum]; exact hL1A
      have h3 : orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) 1 (iter forwardK (1 + rA) kA) = 1 := by
        have : iter forwardK (1 + rA) kA = kB := by rw [iter_forwardK_add 1 rA kA]; exact hAB
        rw [this]; simp [orbitSum, hn2]
      have h4 : orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) rB (iter forwardK (1 + rA + 1) kA) = 0 := by
        have : iter forwardK (1 + rA + 1) kA = kB' := by
          rw [iter_forwardK_add (1 + rA) 1 kA, iter_forwardK_add 1 rA kA,
              show iter forwardK 1 kA = forwardK kA from rfl, hAB]; rfl
        rw [this, ← cycleHigherCount_eq_orbitSum]; exact hL1B
      rw [h1, h2, h3, h4]
    have hcontr := dfloor_cycle_L1_contraction (d := rA + rB + 2) (by omega) hkA hd_cyc
    rw [hM_eq, hN_eq, hH_eq] at hcontr
    exact hcontr
  -- 4. Valley-Coupled bound:
  have hvc : 2 ^ (n1 + n2) > 2 ^ (n1 + 1) + 3 ^ n1 →
      2 ^ A * (2 ^ (n1 + n2) - 2 ^ (n1 + 1) - 3 ^ n1) * (2 ^ (n2 - 1) - 1) <
        3 ^ M * (2 ^ (n1 + n2) - 2 ^ (n1 + 1)) * 2 ^ (n2 - 1) := by
    intro hD
    have hkB_le : kB ≤ kA' := by rw [← hAB]; exact L1_chain_le rA kA' hL1A
    have hkB_ge : 3 * kB ≥ 2 ^ (n2 - 1) - 1 := Ln_three_mul_k_ge hn2
    have hstep_vc := valley_coupled_Ln_step_bound hn1 hn2 hkB_le hkB_ge hD t1 d1 hd1 hlinA
    exact hprod4 _ _ hstep_vc
  -- 5. Unconditional `x_min = 159` bound from Theorem 36 + `cycle_orbitOddLowerBound_159`:
  have hM_eq_cycle : cycleM (rA + rB + 2) kA = M := by
    rw [cycleM_eq_orbitSum]
    have hsplit : rA + rB + 2 = 1 + rA + 1 + rB := by omega
    rw [hsplit, orbitSum_append, orbitSum_append, orbitSum_append]
    have h1 : orbitSum forwardSteps 1 kA = n1 := by simp [orbitSum, n1]
    have h2 : orbitSum forwardSteps rA (iter forwardK 1 kA) = rA := by
      change orbitSum forwardSteps rA kA' = rA
      rw [← cycleM_eq_orbitSum]; exact (zero_higher_step_stats rA kA' hL1A).1
    have h3 : orbitSum forwardSteps 1 (iter forwardK (1 + rA) kA) = n2 := by
      have : iter forwardK (1 + rA) kA = kB := by rw [iter_forwardK_add 1 rA kA]; exact hAB
      rw [this]; simp [orbitSum, n2]
    have h4 : orbitSum forwardSteps rB (iter forwardK (1 + rA + 1) kA) = rB := by
      have : iter forwardK (1 + rA + 1) kA = kB' := by
        rw [iter_forwardK_add (1 + rA) 1 kA, iter_forwardK_add 1 rA kA,
            show iter forwardK 1 kA = forwardK kA from rfl, hAB]; rfl
      rw [this, ← cycleM_eq_orbitSum]; exact (zero_higher_step_stats rB kB' hL1B).1
    rw [h1, h2, h3, h4]; omega
  have hH_eq_cycle : cycleHigherCount (rA + rB + 2) kA = 2 := by
    rw [cycleHigherCount_eq_orbitSum]
    have hsplit : rA + rB + 2 = 1 + rA + 1 + rB := by omega
    rw [hsplit, orbitSum_append, orbitSum_append, orbitSum_append]
    have h1 : orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) 1 kA = 1 := by
      simp [orbitSum, hn1]
    have h2 : orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) rA (iter forwardK 1 kA) = 0 := by
      change orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) rA kA' = 0
      rw [← cycleHigherCount_eq_orbitSum]; exact hL1A
    have h3 : orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) 1 (iter forwardK (1 + rA) kA) = 1 := by
      have : iter forwardK (1 + rA) kA = kB := by rw [iter_forwardK_add 1 rA kA]; exact hAB
      rw [this]; simp [orbitSum, hn2]
    have h4 : orbitSum (fun x => if forwardSteps x ≥ 2 then 1 else 0) rB (iter forwardK (1 + rA + 1) kA) = 0 := by
      have : iter forwardK (1 + rA + 1) kA = kB' := by
        rw [iter_forwardK_add (1 + rA) 1 kA, iter_forwardK_add 1 rA kA,
            show iter forwardK 1 kA = forwardK kA from rfl, hAB]; rfl
      rw [this, ← cycleHigherCount_eq_orbitSum]; exact hL1B
    rw [h1, h2, h3, h4]
  have h159_bound : 2 ^ ((3 ^ M).log2 + 1) * 159 ^ 2 < 3 ^ M * 161 ^ 2 := by
    have hlb := cycle_orbitOddLowerBound_159 (d := rA + rB + 2) (by omega) hkA hd_cyc
    rcases dfloor_cycle_xmin_bound (d := rA + rB + 2) (by omega) hkA (by omega) hd_cyc hlb with
      ⟨Fx, _, hFxm, _, _, hFx_exp, _, hFx_prod⟩
    rw [hM_eq_cycle] at hFxm
    rw [hH_eq_cycle, hFxm] at hFx_prod
    rw [hFxm] at hFx_exp
    have hp3m_ne : 3 ^ M ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))
    have hlog_le : 2 ^ (3 ^ M).log2 ≤ 3 ^ M := (Nat.le_log2 hp3m_ne).mp (Nat.le_refl _)
    have hA_ge : Fx.a ≥ (3 ^ M).log2 + 1 := by
      rcases Nat.lt_or_ge Fx.a ((3 ^ M).log2 + 1) with hlt | hge
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show Fx.a ≤ (3 ^ M).log2 by omega)
        omega
      · exact hge
    have h2le : 2 ^ ((3 ^ M).log2 + 1) ≤ 2 ^ Fx.a := Nat.pow_le_pow_right (by decide : 0 < 2) hA_ge
    have hmul := Nat.mul_le_mul_right (159 ^ 2) h2le
    have hprod_comm : 2 ^ Fx.a * 159 ^ 2 < 3 ^ M * 161 ^ 2 := by
      simpa [Nat.mul_comm] using hFx_prod
    exact Nat.lt_of_le_of_lt hmul hprod_comm
  exact ⟨A, hexp, h159_bound, hL1_ineq, hprod4 _ _ hdrop1, hvc⟩

/-! ### 4. Zero-Loop Decidable Verification for `4 ≤ M ≤ 859` & Theorem 39 -/

/-- Decidable check that for a given `M ≥ 4`, EITHER `2^A₀ * 159^2 ≥ 3^M * 161^2`
    (contradicting Theorem 36 with `x_min = 159`), OR splitting `n₁` at
    `c = 387 * minN / 1000 + 1` eliminates both `n₁ ≥ c` (via Theorem 35) and
    `n₁ < c` (via the Valley-Coupled Drop Bound). -/
def checkH2One (M : Nat) : Bool :=
  if M < 4 then true
  else
    let p3m2 := 3 ^ (M - 2)
    let p3m := p3m2 * 9
    let A0 := p3m.log2 + 1
    let p2A0 := 2 ^ A0
    if p2A0 * 159 * 159 ≥ p3m * 161 * 161 then true
    else
      let minN := max 4 (2 * M - 2 - p3m2.log2)
      let c := (387 * minN) / 1000 + 1
      let n2half := (minN + 1) / 2
      let p2c := 2 ^ (c - 1)
      let p2h := 2 ^ (n2half - 1)
      let okA := decide (p2A0 * (p2c - 1) * (p2h - 1) ≥ p3m * p2c * p2h)
      let p2N := 2 ^ minN
      let p2c1 := 2 ^ c
      let p3c1 := 3 ^ (c - 1)
      let num := p2N - p2c1
      let den := num - p3c1
      let n2min := minN - (c - 1)
      let p2m := 2 ^ (n2min - 1)
      let okB := decide (p2N > p2c1 + p3c1) &&
                 decide (p2A0 * den * (p2m - 1) ≥ p3m * num * p2m)
      okA && okB

def checkH2UpTo : Nat → Bool
  | 0 => true
  | M + 1 => checkH2One (M + 1) && checkH2UpTo M

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 8000 in
theorem checkH2UpTo_859 : checkH2UpTo 859 = true := by decide

theorem checkH2UpTo_sound {B M : Nat} (hB : checkH2UpTo B = true) (hM : M ≤ B) :
    checkH2One M = true := by
  induction B with
  | zero =>
    have : M = 0 := by omega
    subst this; rfl
  | succ B ih =>
    unfold checkH2UpTo at hB
    rw [Bool.and_eq_true] at hB
    by_cases hEq : M = B + 1
    · subst hEq; exact hB.1
    · exact ih hB.2 (by omega)

/-- Monotonicity of `(2^k - 1) / 2^k` in `k`: if `1 ≤ k1 ≤ k2`, then
    `(2^k1 - 1) * 2^k2 ≤ 2^k1 * (2^k2 - 1)`. -/
theorem pow2_sub_one_ratio_mono {k1 k2 : Nat} (hle : k1 ≤ k2) :
    (2 ^ k1 - 1) * 2 ^ k2 ≤ 2 ^ k1 * (2 ^ k2 - 1) := by
  have hp1 : 2 ^ k1 ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
  have hp2 : 2 ^ k2 ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
  have hpow : 2 ^ k1 ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have e1 : (2 ^ k1 - 1) * 2 ^ k2 + 2 ^ k2 = 2 ^ k1 * 2 ^ k2 := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp1)]
  have e2 : 2 ^ k1 * (2 ^ k2 - 1) + 2 ^ k1 = 2 ^ k1 * 2 ^ k2 := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp2)]
  omega

/-- Monotonicity of `(2^N - 2^(n1+1) - 3^n1) / (2^N - 2^(n1+1))` in `N ≥ minN` and `n1 ≤ c - 1`. -/
theorem vc_ratio_mono {N minN n1 c : Nat}
    (hN : minN ≤ N) (hn1 : n1 ≤ c - 1) (hc : c ≥ 1)
    (hD0 : 2 ^ minN > 2 ^ c + 3 ^ (c - 1)) :
    2 ^ N > 2 ^ (n1 + 1) + 3 ^ n1 ∧
    (2 ^ minN - 2 ^ c - 3 ^ (c - 1)) * (2 ^ N - 2 ^ (n1 + 1)) ≤
      (2 ^ minN - 2 ^ c) * (2 ^ N - 2 ^ (n1 + 1) - 3 ^ n1) := by
  have h2N : 2 ^ minN ≤ 2 ^ N := Nat.pow_le_pow_right (by decide : 0 < 2) hN
  have h2n1 : 2 ^ (n1 + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h3n1 : 3 ^ n1 ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by decide : 0 < 3) hn1
  have hD : 2 ^ N > 2 ^ (n1 + 1) + 3 ^ n1 := by omega
  refine ⟨hD, ?_⟩
  have hnum_le : 2 ^ minN - 2 ^ c ≤ 2 ^ N - 2 ^ (n1 + 1) := by omega
  have hmul_cross : (2 ^ minN - 2 ^ c) * 3 ^ n1 ≤ (2 ^ N - 2 ^ (n1 + 1)) * 3 ^ (c - 1) :=
    Nat.mul_le_mul hnum_le h3n1
  have e1 : (2 ^ minN - 2 ^ c - 3 ^ (c - 1)) * (2 ^ N - 2 ^ (n1 + 1)) +
      3 ^ (c - 1) * (2 ^ N - 2 ^ (n1 + 1)) = (2 ^ minN - 2 ^ c) * (2 ^ N - 2 ^ (n1 + 1)) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e2 : (2 ^ minN - 2 ^ c) * (2 ^ N - 2 ^ (n1 + 1) - 3 ^ n1) +
      (2 ^ minN - 2 ^ c) * 3 ^ n1 = (2 ^ minN - 2 ^ c) * (2 ^ N - 2 ^ (n1 + 1)) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hcomm : 3 ^ (c - 1) * (2 ^ N - 2 ^ (n1 + 1)) = (2 ^ N - 2 ^ (n1 + 1)) * 3 ^ (c - 1) :=
    Nat.mul_comm _ _
  omega

/-- No `(M, A, n1, n2)` with `4 ≤ M ≤ 859` can satisfy the `h = 2` Diophantine system. -/
theorem h2_small_M_impossible {M A n1 n2 : Nat}
    (hM4 : M ≥ 4) (hMle : M ≤ 859) (hn1 : n1 ≥ 2) (hle : n1 ≤ n2) (hNM : n1 + n2 ≤ M)
    (hexp : 3 ^ M < 2 ^ A)
    (h159 : 2 ^ ((3 ^ M).log2 + 1) * 159 ^ 2 < 3 ^ M * 161 ^ 2)
    (hL1 : 2 ^ (2 * M - (n1 + n2) - 2) < 3 ^ (M - 2))
    (hThm35 : 2 ^ A * (2 ^ (n1 - 1) - 1) * (2 ^ (n2 - 1) - 1) <
      3 ^ M * 2 ^ (n1 - 1) * 2 ^ (n2 - 1))
    (hVC : 2 ^ (n1 + n2) > 2 ^ (n1 + 1) + 3 ^ n1 →
      2 ^ A * (2 ^ (n1 + n2) - 2 ^ (n1 + 1) - 3 ^ n1) * (2 ^ (n2 - 1) - 1) <
        3 ^ M * (2 ^ (n1 + n2) - 2 ^ (n1 + 1)) * 2 ^ (n2 - 1)) : False := by
  have hchk := checkH2UpTo_sound checkH2UpTo_859 hMle
  unfold checkH2One at hchk
  have hMnotlt : ¬ (M < 4) := by omega
  simp only [hMnotlt, ↓reduceIte] at hchk
  have h3eq : 3 ^ (M - 2) * 9 = 3 ^ M := by
    have : M = (M - 2) + 2 := by omega
    conv => rhs; rw [this, Nat.pow_add]
  rw [h3eq] at hchk
  have hp3m2_ne : 3 ^ (M - 2) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))
  have hp3m_ne : 3 ^ M ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))
  let A0 := (3 ^ M).log2 + 1
  have hA_ge : A ≥ A0 := by
    have hlog_le : 2 ^ (3 ^ M).log2 ≤ 3 ^ M := (Nat.le_log2 hp3m_ne).mp (Nat.le_refl _)
    rcases Nat.lt_or_ge A A0 with hlt | hge
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show A ≤ (3 ^ M).log2 by omega)
      omega
    · exact hge
  have h2A_ge : 2 ^ A ≥ 2 ^ A0 := Nat.pow_le_pow_right (by decide : 0 < 2) hA_ge
  have h159_false : ¬ (2 ^ ((3 ^ M).log2 + 1) * 159 * 159 ≥ 3 ^ M * 161 * 161) := by
    have e1 : 2 ^ ((3 ^ M).log2 + 1) * 159 * 159 = 2 ^ ((3 ^ M).log2 + 1) * 159 ^ 2 := by
      rw [Nat.pow_two]; ac_rfl
    have e2 : 3 ^ M * 161 * 161 = 3 ^ M * 161 ^ 2 := by rw [Nat.pow_two]; ac_rfl
    omega
  simp only [h159_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hokA, ⟨hD0, hokB⟩⟩
  let minN := max 4 (2 * M - 2 - (3 ^ (M - 2)).log2)
  let c := (387 * minN) / 1000 + 1
  let n2half := (minN + 1) / 2
  let n2min := minN - (c - 1)
  change 2 ^ minN > 2 ^ c + 3 ^ (c - 1) at hD0
  change 2 ^ A0 * (2 ^ (c - 1) - 1) * (2 ^ (n2half - 1) - 1) ≥
    3 ^ M * 2 ^ (c - 1) * 2 ^ (n2half - 1) at hokA
  change 2 ^ A0 * (2 ^ minN - 2 ^ c - 3 ^ (c - 1)) * (2 ^ (n2min - 1) - 1) ≥
    3 ^ M * (2 ^ minN - 2 ^ c) * 2 ^ (n2min - 1) at hokB
  have hN_ge : n1 + n2 ≥ minN := by
    have hlog_lt : 3 ^ (M - 2) < 2 ^ ((3 ^ (M - 2)).log2 + 1) :=
      (Nat.log2_lt hp3m2_ne).mp (Nat.lt_succ_self _)
    have hlt_exp : 2 * M - (n1 + n2) - 2 < (3 ^ (M - 2)).log2 + 1 := by
      rcases Nat.lt_or_ge (2 * M - (n1 + n2) - 2) ((3 ^ (M - 2)).log2 + 1) with hlt | hge
      · exact hlt
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
    omega
  -- Split on `n1 ≥ c` vs `n1 ≤ c - 1`:
  rcases Nat.lt_or_ge n1 c with hn1_lt | hn1_ge
  · -- Regime B: `n1 ≤ c - 1`, `n2 ≥ minN - (c - 1) = n2min`
    have hn1_le : n1 ≤ c - 1 := by omega
    have hn2_ge : n2 ≥ n2min := by omega
    have hc_ge1 : c ≥ 1 := by omega
    rcases vc_ratio_mono hN_ge hn1_le hc_ge1 hD0 with ⟨hD, hvc_mono⟩
    have hVC_inst := hVC hD
    have hn2min_ge2 : n2min ≥ 2 := by omega
    have hpow2_mono := pow2_sub_one_ratio_mono (k1 := n2min - 1) (k2 := n2 - 1) (by omega)
    let num0 := 2 ^ minN - 2 ^ c
    let den0 := num0 - 3 ^ (c - 1)
    let num := 2 ^ (n1 + n2) - 2 ^ (n1 + 1)
    let den := num - 3 ^ n1
    have h3n1_pos : 0 < 3 ^ n1 := Nat.pow_pos (by decide : 0 < 3)
    have h3c1_pos : 0 < 3 ^ (c - 1) := Nat.pow_pos (by decide : 0 < 3)
    have hnum_pos : 0 < num := by change 0 < 2 ^ (n1 + n2) - 2 ^ (n1 + 1); omega
    have hnum0_pos : 0 < num0 := by change 0 < 2 ^ minN - 2 ^ c; omega
    have h2n2_pos : 0 < 2 ^ (n2 - 1) := Nat.pow_pos (by decide : 0 < 2)
    have h2m_pos : 0 < 2 ^ (n2min - 1) := Nat.pow_pos (by decide : 0 < 2)
    have hstep1 : (3 ^ M * num0 * 2 ^ (n2min - 1)) * (num * 2 ^ (n2 - 1)) ≤
        (2 ^ A0 * den0 * (2 ^ (n2min - 1) - 1)) * (num * 2 ^ (n2 - 1)) :=
      Nat.mul_le_mul_right _ hokB
    have hstep2 : (2 ^ A0 * den0 * (2 ^ (n2min - 1) - 1)) * (num * 2 ^ (n2 - 1)) ≤
        (2 ^ A * den * (2 ^ (n2 - 1) - 1)) * (num0 * 2 ^ (n2min - 1)) := by
      have h12 := Nat.mul_le_mul (Nat.mul_le_mul h2A_ge hvc_mono) hpow2_mono
      have eL : 2 ^ A0 * (den0 * num) * ((2 ^ (n2min - 1) - 1) * 2 ^ (n2 - 1)) =
          (2 ^ A0 * den0 * (2 ^ (n2min - 1) - 1)) * (num * 2 ^ (n2 - 1)) := by ac_rfl
      have eR : 2 ^ A * (num0 * den) * (2 ^ (n2min - 1) * (2 ^ (n2 - 1) - 1)) =
          (2 ^ A * den * (2 ^ (n2 - 1) - 1)) * (num0 * 2 ^ (n2min - 1)) := by ac_rfl
      rw [← eL, ← eR]; exact h12
    have hstep3 : (2 ^ A * den * (2 ^ (n2 - 1) - 1)) * (num0 * 2 ^ (n2min - 1)) <
        (3 ^ M * num * 2 ^ (n2 - 1)) * (num0 * 2 ^ (n2min - 1)) :=
      Nat.mul_lt_mul_of_pos_right hVC_inst (Nat.mul_pos hnum0_pos h2m_pos)
    have eEq : (3 ^ M * num0 * 2 ^ (n2min - 1)) * (num * 2 ^ (n2 - 1)) =
        (3 ^ M * num * 2 ^ (n2 - 1)) * (num0 * 2 ^ (n2min - 1)) := by ac_rfl
    omega
  · -- Regime A: `n1 ≥ c` and `n2 ≥ (minN + 1) / 2 = n2half`
    have hn2_ge : n2 ≥ n2half := by omega
    have hc_ge2 : c ≥ 2 := by omega
    have hh_ge2 : n2half ≥ 2 := by omega
    have hmono1 := pow2_sub_one_ratio_mono (k1 := c - 1) (k2 := n1 - 1) (by omega)
    have hmono2 := pow2_sub_one_ratio_mono (k1 := n2half - 1) (k2 := n2 - 1) (by omega)
    have hpos_c : 0 < 2 ^ (c - 1) := Nat.pow_pos (by decide : 0 < 2)
    have hpos_h : 0 < 2 ^ (n2half - 1) := Nat.pow_pos (by decide : 0 < 2)
    have hstep1 : (3 ^ M * 2 ^ (c - 1) * 2 ^ (n2half - 1)) * (2 ^ (n1 - 1) * 2 ^ (n2 - 1)) ≤
        (2 ^ A0 * (2 ^ (c - 1) - 1) * (2 ^ (n2half - 1) - 1)) * (2 ^ (n1 - 1) * 2 ^ (n2 - 1)) :=
      Nat.mul_le_mul_right _ hokA
    have hstep2 : (2 ^ A0 * (2 ^ (c - 1) - 1) * (2 ^ (n2half - 1) - 1)) * (2 ^ (n1 - 1) * 2 ^ (n2 - 1)) ≤
        (2 ^ A * (2 ^ (n1 - 1) - 1) * (2 ^ (n2 - 1) - 1)) * (2 ^ (c - 1) * 2 ^ (n2half - 1)) := by
      have h12 := Nat.mul_le_mul (Nat.mul_le_mul h2A_ge hmono1) hmono2
      have eL : 2 ^ A0 * ((2 ^ (c - 1) - 1) * 2 ^ (n1 - 1)) * ((2 ^ (n2half - 1) - 1) * 2 ^ (n2 - 1)) =
          (2 ^ A0 * (2 ^ (c - 1) - 1) * (2 ^ (n2half - 1) - 1)) * (2 ^ (n1 - 1) * 2 ^ (n2 - 1)) := by ac_rfl
      have eR : 2 ^ A * (2 ^ (c - 1) * (2 ^ (n1 - 1) - 1)) * (2 ^ (n2half - 1) * (2 ^ (n2 - 1) - 1)) =
          (2 ^ A * (2 ^ (n1 - 1) - 1) * (2 ^ (n2 - 1) - 1)) * (2 ^ (c - 1) * 2 ^ (n2half - 1)) := by ac_rfl
      rw [← eL, ← eR]; exact h12
    have hstep3 : (2 ^ A * (2 ^ (n1 - 1) - 1) * (2 ^ (n2 - 1) - 1)) * (2 ^ (c - 1) * 2 ^ (n2half - 1)) <
        (3 ^ M * 2 ^ (n1 - 1) * 2 ^ (n2 - 1)) * (2 ^ (c - 1) * 2 ^ (n2half - 1)) :=
      Nat.mul_lt_mul_of_pos_right hThm35 (Nat.mul_pos hpos_c hpos_h)
    have eEq : (3 ^ M * 2 ^ (c - 1) * 2 ^ (n2half - 1)) * (2 ^ (n1 - 1) * 2 ^ (n2 - 1)) =
        (3 ^ M * 2 ^ (n1 - 1) * 2 ^ (n2 - 1)) * (2 ^ (c - 1) * 2 ^ (n2half - 1)) := by ac_rfl
    omega

/-- **Theorem 39 (No $h = 2$ Cycles in $k$-CC)**:
    Given Rhin (1987)'s effective 2-logarithm bound (`M ≤ 859` for the coupled `h = 2`
    Diophantine system), **no non-trivial `d`-floor cycle has `cycleHigherCount d k = 2`**,
    for ANY number `r = d - 2 ≥ 0` of `L₁` steps (arbitrarily large Simons–de Weger peak
    count `m_SdW ≥ r + 2`), with **no** external `x_min` lower bound. -/
theorem no_h2_cycle_of_baker_bound
    (hRhinH2 : ∀ M A n1 n2 : Nat, M ≥ 4 → n1 ≥ 2 → n1 ≤ n2 → n1 + n2 ≤ M →
      3 ^ M < 2 ^ A →
      2 ^ (2 * M - (n1 + n2) - 2) < 3 ^ (M - 2) →
      2 ^ A * (2 ^ (n1 - 1) - 1) * (2 ^ (n2 - 1) - 1) < 3 ^ M * 2 ^ (n1 - 1) * 2 ^ (n2 - 1) →
      (2 ^ (n1 + n2) > 2 ^ (n1 + 1) + 3 ^ n1 →
        2 ^ A * (2 ^ (n1 + n2) - 2 ^ (n1 + 1) - 3 ^ n1) * (2 ^ (n2 - 1) - 1) <
          3 ^ M * (2 ^ (n1 + n2) - 2 ^ (n1 + 1)) * 2 ^ (n2 - 1)) →
      M ≤ 859)
    {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter forwardK d k = k)
    (hh2 : cycleHigherCount d k = 2) : False := by
  have hhigher : hasHigherStep d k := (hasHigherStep_iff_higherCount_pos d k).mpr (by omega)
  rcases exists_higher_index d k hhigher with ⟨i0, _, hstep_i0⟩
  rcases cycle_rotate_i hd hk hcyc i0 with ⟨hk0, hcyc0, _, hh2_0, _, _, _⟩
  rw [hh2] at hh2_0
  let k0 := iter forwardK i0 k
  change k0 > 0 at hk0
  change iter forwardK d k0 = k0 at hcyc0
  change forwardSteps k0 ≥ 2 at hstep_i0
  change cycleHigherCount d k0 = 2 at hh2_0
  cases d with
  | zero => omega
  | succ d' =>
    have hrest1 : cycleHigherCount d' (forwardK k0) = 1 := by
      simp only [cycleHigherCount, hstep_i0, ↓reduceIte] at hh2_0; omega
    rcases split_second_higher d' (forwardK k0) hrest1 with ⟨r1, hr1, hL1_0, hstep_k1, hL1_1⟩
    let k1 := iter forwardK r1 (forwardK k0)
    change forwardSteps k1 ≥ 2 at hstep_k1
    let r2 := d' - 1 - r1
    have hk1_iter : iter forwardK (r1 + 1) k0 = k1 := iter_succ forwardK r1 k0
    have hk1_pos : k1 > 0 := by
      rw [← hk1_iter]; exact (cycle_rotate_i (d := d' + 1) (by omega) hk0 hcyc0 (r1 + 1)).1
    have hL1_1' : cycleHigherCount r2 (forwardK k1) = 0 := by
      have : iter forwardK (r1 + 1) (forwardK k0) = forwardK k1 := by
        rw [iter_forwardK_add r1 1 (forwardK k0)]; rfl
      rw [← this]; exact hL1_1
    have h10 : iter forwardK r2 (forwardK k1) = k0 := by
      have h1 : iter forwardK (r1 + 2 + r2) k0 = iter forwardK r2 (iter forwardK (r1 + 2) k0) :=
        iter_forwardK_add (r1 + 2) r2 k0
      have h2 : iter forwardK (r1 + 2) k0 = forwardK k1 := by
        rw [iter_forwardK_add (r1 + 1) 1 k0, hk1_iter]; rfl
      have hsum : r1 + 2 + r2 = d' + 1 := by omega
      rw [hsum, hcyc0, h2] at h1
      exact h1.symm
    -- Orient `(kA, kB)` so `forwardSteps kA ≤ forwardSteps kB` without re-splitting!
    rcases Nat.le_total (forwardSteps k0) (forwardSteps k1) with hle01 | hle10
    · rcases h2_cycle_system_aligned hk0 hk1_pos hstep_i0 hstep_k1 hle01 hL1_0 hL1_1' rfl h10 with
        ⟨A, hexp, h159, hL1, hThm35, hVC⟩
      have hMle := hRhinH2 _ A _ _ (by omega) hstep_i0 hle01 (by omega) hexp hL1 hThm35 hVC
      exact h2_small_M_impossible (by omega) hMle hstep_i0 hle01 (by omega) hexp h159 hL1 hThm35 hVC
    · rcases h2_cycle_system_aligned hk1_pos hk0 hstep_k1 hstep_i0 hle10 hL1_1' hL1_0 h10 rfl with
        ⟨A, hexp, h159, hL1, hThm35, hVC⟩
      have hMle := hRhinH2 _ A _ _ (by omega) hstep_k1 hle10 (by omega) hexp hL1 hThm35 hVC
      exact h2_small_M_impossible (by omega) hMle hstep_k1 hle10 (by omega) hexp h159 hL1 hThm35 hVC

end CollatzLean