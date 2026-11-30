import CollatzLean.Layers

/-!
# CollatzLean.Rooms

Formalization of the **Layer Partition**, **Rooms & Floors (`Aᵢ`)**, and
**Conjectures 2, 6, 6.1 (1), and 10** — carefully separating what is unconditionally
provable from what is equivalent to the Collatz Conjecture:

## Unconditionally Proven (No CC Assumed)
1. **Layer Partition (`layerNode_exists`, `layerNode_unique`)**:
   Every odd natural number `x` belongs to a unique `Lₙ(k)` node `layerNode n k i`
   with `n ≥ 1`, `k ≥ 0`, `i ≥ 0`.
2. **Iterated Layer Descent (`layer_descend_to_L1`, `layer_no_early_L1`)**:
   Every node in `Lₙ(k)` (`n ≥ 1`) descends in `n - 1` odd Collatz steps into
   `L₁(descendToL1 n k)`, without hitting `L₁` at any earlier step.
3. **Conjecture 6 — Unique Forward `k`-Map (`forwardK`, `forwardK_hits_L1`, `forwardK_first_L1`, `forwardK_unique`)**:
   Every `k ∈ ℕ` has a unique `k' = forwardK k` such that `L₁(k)` descends into `L₁(k')`
   with no intermediate `L₁` hits.
4. **Conjecture 2 — Disjoint Floors (`floor_disjoint`)**:
   With `A₀ = {0}` and `A_{i+1} = {k' > 0 | forwardK k' ∈ Aᵢ}`, we have
   `InFloor i k → InFloor j k → i = j` unconditionally (from determinism of `forwardK`).
5. **Conjecture 10 — Floor-to-`L₁` Lifting (`floor_reaches_one`)**:
   If `k ∈ Aᵢ` for some `i`, then every `x ∈ L₁(k)` reaches `1` under `collatzOdd`.

## Proven as an Equivalence (Does NOT Assume or Prove CC)
6. **Conjecture 6.1 / 1 (`collatz_iff_floors_span`)**:
   `CollatzConjecture ↔ ∀ k, ∃ i, InFloor i k`.
-/

namespace CollatzLean

/-! ### 1. Iterated Odd Collatz Map & `f₄` -/

/-- `t`-fold iteration of a function `f`. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => iter f t (f x)

theorem iter_zero (f : Nat → Nat) (x : Nat) : iter f 0 x = x := rfl

theorem iter_succ (f : Nat → Nat) (t x : Nat) : iter f (t + 1) x = iter f t (f x) := rfl

theorem iter_add (f : Nat → Nat) (a b x : Nat) :
    iter f (a + b) x = iter f b (iter f a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add, iter_succ, iter_succ, ih]

theorem iter_succ_right (f : Nat → Nat) (t x : Nat) :
    iter f (t + 1) x = f (iter f t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [iter_succ, ih (f x)]
    rfl

/-- Every positive integer has an odd `oddPart`. -/
theorem oddPart_odd {n : Nat} (hn : n > 0) : oddPart n % 2 = 1 := by
  induction n using oddPart.induct with
  | case1 n h ih =>
    rw [oddPart]; split
    · exact ih (by omega)
    · contradiction
  | case2 n h =>
    rw [oddPart]; split
    · contradiction
    · omega

theorem collatzOdd_odd (x : Nat) : collatzOdd x % 2 = 1 :=
  oddPart_odd (by omega)

theorem collatzOdd_one : collatzOdd 1 = 1 := by
  simpa using collatzOdd_8k1 0

theorem collatzOdd_three : collatzOdd 3 = 5 := by
  simpa [f4] using collatzOdd_16k3 0

theorem collatzOdd_five : collatzOdd 5 = 1 := by
  have h : (5 : Nat) = f4 1 := rfl
  rw [h, collatzOdd_f4, collatzOdd_one]

/-- `ReachesOne x`: `x` reaches `1` after finitely many odd Collatz steps. -/
def ReachesOne (x : Nat) : Prop :=
  ∃ t : Nat, iter collatzOdd t x = 1

/-- The Collatz Conjecture: every odd natural number reaches `1`. -/
def CollatzConjecture : Prop :=
  ∀ x : Nat, x % 2 = 1 → ReachesOne x

/-! ### 2. 2-adic Decomposition & `f₄` Stripping -/

/-- The 2-adic valuation `ν₂(n)` (for `n > 0`; returns `0` for `n = 0`). -/
def val2 (n : Nat) : Nat :=
  if n > 0 ∧ n % 2 = 0 then
    val2 (n / 2) + 1
  else
    0
termination_by n
decreasing_by omega

/-- Exact factorization `2^(val2 n) * oddPart n = n`. -/
theorem two_pow_val2_mul_oddPart (n : Nat) : 2 ^ val2 n * oddPart n = n := by
  induction n using val2.induct with
  | case1 n h ih =>
    rw [val2, oddPart]; split
    · rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (oddPart (n / 2)), ← Nat.mul_assoc, ih]
      omega
    · contradiction
  | case2 n h =>
    rw [val2, oddPart]; split
    · contradiction
    · simp

theorem val2_pos_of_even {n : Nat} (hpos : n > 0) (heven : n % 2 = 0) : val2 n ≥ 1 := by
  rw [val2]; split
  · omega
  · omega

/-- Uniqueness of the 2-adic factorization `2^v * q = n` with `q` odd. -/
theorem two_pow_mul_odd_unique {v1 v2 q1 q2 : Nat}
    (hq1 : q1 % 2 = 1) (hq2 : q2 % 2 = 1)
    (heq : 2 ^ v1 * q1 = 2 ^ v2 * q2) :
    v1 = v2 ∧ q1 = q2 := by
  induction v1 generalizing v2 with
  | zero =>
    cases v2 with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at heq
      exact ⟨rfl, heq⟩
    | succ v2 =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at heq
      have h2 : 2 ^ v2 * 2 * q2 = 2 * (2 ^ v2 * q2) := by
        rw [Nat.mul_comm (2 ^ v2) 2, Nat.mul_assoc]
      omega
  | succ v1 ih =>
    cases v2 with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at heq
      have h1 : 2 ^ v1 * 2 * q1 = 2 * (2 ^ v1 * q1) := by
        rw [Nat.mul_comm (2 ^ v1) 2, Nat.mul_assoc]
      omega
    | succ v2 =>
      simp only [Nat.pow_succ] at heq
      have heq' : 2 ^ v1 * q1 = 2 ^ v2 * q2 := by
        have h1 : 2 ^ v1 * 2 * q1 = 2 * (2 ^ v1 * q1) := by
          rw [Nat.mul_comm (2 ^ v1) 2, Nat.mul_assoc]
        have h2 : 2 ^ v2 * 2 * q2 = 2 * (2 ^ v2 * q2) := by
          rw [Nat.mul_comm (2 ^ v2) 2, Nat.mul_assoc]
        omega
      rcases ih heq' with ⟨hv, hq⟩
      exact ⟨by omega, hq⟩

/-- Strip repeated `f₄(y) = 4y + 1` applications from an odd `x` until `root % 8 ≠ 5`.
    Returns `(root, t)` with `iter f4 t root = x`. -/
def stripF4 (x : Nat) : Nat × Nat :=
  if x % 8 = 5 then
    let p := stripF4 ((x - 1) / 4)
    (p.1, p.2 + 1)
  else
    (x, 0)
termination_by x
decreasing_by omega

theorem stripF4_spec (x : Nat) (hodd : x % 2 = 1) :
    iter f4 (stripF4 x).2 (stripF4 x).1 = x ∧
    (stripF4 x).1 % 2 = 1 ∧
    (stripF4 x).1 % 8 ≠ 5 := by
  induction x using stripF4.induct with
  | case1 x h ih =>
    rw [stripF4]; split
    · dsimp only
      have hodd' : ((x - 1) / 4) % 2 = 1 := by omega
      rcases ih hodd' with ⟨hiter, hrodd, hr5⟩
      refine ⟨?_, hrodd, hr5⟩
      rw [iter_succ_right, hiter]
      unfold f4
      omega
    · contradiction
  | case2 x h =>
    rw [stripF4]; split
    · contradiction
    · exact ⟨rfl, hodd, h⟩

theorem iter_f4_odd {r : Nat} (hr : r % 2 = 1) (t : Nat) : iter f4 t r % 2 = 1 := by
  induction t generalizing r with
  | zero => exact hr
  | succ t ih =>
    rw [iter_succ]
    apply ih
    unfold f4
    omega

theorem iter_f4_mod8_eq5 {r : Nat} (hr : r % 2 = 1) (t : Nat) :
    iter f4 (t + 1) r % 8 = 5 := by
  rw [iter_succ_right]
  have hodd : iter f4 t r % 2 = 1 := iter_f4_odd hr t
  change (4 * iter f4 t r + 1) % 8 = 5
  omega

/-- Uniqueness of `f₄`-stripping for odd roots `r % 8 ≠ 5`. -/
theorem iter_f4_unique {r1 r2 t1 t2 : Nat}
    (ho1 : r1 % 2 = 1) (ho2 : r2 % 2 = 1)
    (h1 : r1 % 8 ≠ 5) (h2 : r2 % 8 ≠ 5)
    (heq : iter f4 t1 r1 = iter f4 t2 r2) :
    r1 = r2 ∧ t1 = t2 := by
  induction t1 generalizing t2 with
  | zero =>
    cases t2 with
    | zero => exact ⟨heq, rfl⟩
    | succ t2 =>
      have h5 : iter f4 (t2 + 1) r2 % 8 = 5 := iter_f4_mod8_eq5 ho2 t2
      rw [iter_zero] at heq
      omega
  | succ t1 ih =>
    cases t2 with
    | zero =>
      have h5 : iter f4 (t1 + 1) r1 % 8 = 5 := iter_f4_mod8_eq5 ho1 t1
      rw [iter_zero] at heq
      omega
    | succ t2 =>
      rw [iter_succ_right, iter_succ_right] at heq
      have h4 : 4 * iter f4 t1 r1 + 1 = 4 * iter f4 t2 r2 + 1 := heq
      have heq' : iter f4 t1 r1 = iter f4 t2 r2 := by omega
      rcases ih heq' with ⟨hr, ht⟩
      exact ⟨hr, by omega⟩

theorem collatzOdd_iter_f4 (t x : Nat) : collatzOdd (iter f4 t x) = collatzOdd x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iter_succ_right, collatzOdd_f4, ih]

/-! ### 3. Layer Partition Theorem (`Lₙ(k)` Partitions All Odd Integers) -/

theorem layerNode_even (n k t : Nat) :
    layerNode n k (2 * t) = iter f4 t (layerPrincipal n k) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hidx : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [hidx, layerNode, ih, ← iter_succ_right f4]

theorem layerNode_odd (n k t : Nat) :
    layerNode n k (2 * t + 1) = iter f4 t (layerDual n k) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hidx : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hidx, layerNode, ih, ← iter_succ_right f4]

theorem layerPrincipal_add_one {n : Nat} (hn : n ≥ 1) (k : Nat) :
    layerPrincipal n k + 1 =
      2 ^ n * (if n % 2 = 1 then 4 * k + 1 else 4 * k + 3) := by
  unfold layerPrincipal layerMod layerRes
  have hpow : 2 ^ (n + 2) = 2 ^ n * 4 := Nat.pow_add 2 n 2
  have hpos : 2 ^ n ≥ 2 := by
    calc 2 = 2 ^ 1 := by rfl
      _    ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  by_cases hpar : n % 2 = 1
  · simp only [hpar, ↓reduceIte, hpow]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have : 2 ^ n * 4 * k = 2 ^ n * (4 * k) := Nat.mul_assoc _ _ _
    rw [this]
    omega
  · simp only [hpar, ↓reduceIte, hpow]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    have h1 : 2 ^ n * 4 * k = 2 ^ n * (4 * k) := Nat.mul_assoc _ _ _
    have h2 : 2 ^ n * 3 = 3 * 2 ^ n := Nat.mul_comm _ _
    rw [h1, h2]
    omega

theorem layerDual_add_one {n : Nat} (hn : n ≥ 1) (k : Nat) :
    layerDual n k + 1 =
      2 ^ (n + 1) * (if n % 2 = 1 then 4 * k + 1 else 4 * k + 3) := by
  unfold layerDual
  have h1 : 2 * layerPrincipal n k + 1 + 1 = 2 * (layerPrincipal n k + 1) := by omega
  rw [h1, layerPrincipal_add_one hn k, ← Nat.mul_assoc]
  have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]

theorem layerPrincipal_mod8_ne5 {n : Nat} (hn : n ≥ 1) (k : Nat) :
    layerPrincipal n k % 8 ≠ 5 := by
  have h := layerPrincipal_add_one hn k
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      unfold layerPrincipal layerMod layerRes
      simp only [Nat.reduceAdd, Nat.reducePow, Nat.one_mod, ↓reduceIte]
      omega
    | succ m =>
      have h4 : 4 ∣ 2 ^ (m + 2) := ⟨2 ^ m, by rw [Nat.pow_add, Nat.mul_comm]⟩
      rcases h4 with ⟨c, hc⟩
      rw [hc, Nat.mul_assoc] at h
      omega

theorem layerDual_mod8_ne5 {n : Nat} (hn : n ≥ 1) (k : Nat) :
    layerDual n k % 8 ≠ 5 := by
  have hodd := layerPrincipal_odd hn k
  unfold layerDual
  omega

/-- Constructive layer decoder: maps any odd `x` to `(n, k, i)` with `n ≥ 1` and
    `layerNode n k i = x`. -/
def decodeLayer (x : Nat) : Nat × Nat × Nat :=
  let r := (stripF4 x).1
  let t := (stripF4 x).2
  let v := val2 (r + 1)
  let q := oddPart (r + 1)
  let k := q / 4
  if (v % 2 = 1 ∧ q % 4 = 1) ∨ (v % 2 = 0 ∧ q % 4 = 3) then
    (v, k, 2 * t)
  else
    (v - 1, k, 2 * t + 1)

/-- **Layer Partition (Existence)**:
    Every odd `x` is decoded to a valid `(n, k, i)` with `n ≥ 1` and `layerNode n k i = x`. -/
theorem decodeLayer_spec {x : Nat} (hx : x % 2 = 1) :
    (decodeLayer x).1 ≥ 1 ∧
    layerNode (decodeLayer x).1 (decodeLayer x).2.1 (decodeLayer x).2.2 = x := by
  unfold decodeLayer
  dsimp only
  rcases stripF4_spec x hx with ⟨hiter, hrodd, hr5⟩
  let r := (stripF4 x).1
  let t := (stripF4 x).2
  let v := val2 (r + 1)
  let q := oddPart (r + 1)
  have hfac : 2 ^ v * q = r + 1 := two_pow_val2_mul_oddPart (r + 1)
  have hv_pos : v ≥ 1 := val2_pos_of_even (by omega) (by omega)
  have hq_odd : q % 2 = 1 := oddPart_odd (by omega)
  have hnot_bad : ¬ (v = 1 ∧ q % 4 = 3) := by
    rintro ⟨hv1, hq3⟩
    rw [hv1, Nat.pow_one] at hfac
    omega
  change (if (v % 2 = 1 ∧ q % 4 = 1) ∨ (v % 2 = 0 ∧ q % 4 = 3) then (v, q / 4, 2 * t) else (v - 1, q / 4, 2 * t + 1)).1 ≥ 1 ∧
    layerNode
      (if (v % 2 = 1 ∧ q % 4 = 1) ∨ (v % 2 = 0 ∧ q % 4 = 3) then (v, q / 4, 2 * t) else (v - 1, q / 4, 2 * t + 1)).1
      (if (v % 2 = 1 ∧ q % 4 = 1) ∨ (v % 2 = 0 ∧ q % 4 = 3) then (v, q / 4, 2 * t) else (v - 1, q / 4, 2 * t + 1)).2.1
      (if (v % 2 = 1 ∧ q % 4 = 1) ∨ (v % 2 = 0 ∧ q % 4 = 3) then (v, q / 4, 2 * t) else (v - 1, q / 4, 2 * t + 1)).2.2 = x
  by_cases hcond : (v % 2 = 1 ∧ q % 4 = 1) ∨ (v % 2 = 0 ∧ q % 4 = 3)
  · simp only [hcond, ↓reduceIte]
    refine ⟨hv_pos, ?_⟩
    rw [layerNode_even]
    have hroot : layerPrincipal v (q / 4) = r := by
      have h1 := layerPrincipal_add_one hv_pos (q / 4)
      rcases hcond with ⟨hv1, hq1⟩ | ⟨hv0, hq3⟩
      · simp only [hv1, ↓reduceIte] at h1
        have hqeq : 4 * (q / 4) + 1 = q := by omega
        rw [hqeq, hfac] at h1
        omega
      · have hv_ne : ¬ (v % 2 = 1) := by omega
        simp only [hv_ne, ↓reduceIte] at h1
        have hqeq : 4 * (q / 4) + 3 = q := by omega
        rw [hqeq, hfac] at h1
        omega
    rw [hroot, hiter]
  · simp only [hcond, ↓reduceIte]
    have hv_ge2 : v ≥ 2 := by
      by_cases hq1 : q % 4 = 1
      · have : v % 2 = 0 := by omega
        omega
      · have hq3 : q % 4 = 3 := by omega
        have : v % 2 = 1 := by omega
        omega
    refine ⟨by omega, ?_⟩
    rw [layerNode_odd]
    have hroot : layerDual (v - 1) (q / 4) = r := by
      have h1 := layerDual_add_one (n := v - 1) (by omega) (q / 4)
      have hv_sub : v - 1 + 1 = v := by omega
      rw [hv_sub] at h1
      by_cases hq1 : q % 4 = 1
      · have hv0 : v % 2 = 0 := by omega
        have hpar : (v - 1) % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte] at h1
        have hqeq : 4 * (q / 4) + 1 = q := by omega
        rw [hqeq, hfac] at h1
        omega
      · have hq3 : q % 4 = 3 := by omega
        have hv1 : v % 2 = 1 := by omega
        have hpar : ¬ ((v - 1) % 2 = 1) := by omega
        simp only [hpar, ↓reduceIte] at h1
        have hqeq : 4 * (q / 4) + 3 = q := by omega
        rw [hqeq, hfac] at h1
        omega
    rw [hroot, hiter]

theorem layerNode_exists {x : Nat} (hx : x % 2 = 1) :
    ∃ n k i, n ≥ 1 ∧ layerNode n k i = x :=
  ⟨(decodeLayer x).1, (decodeLayer x).2.1, (decodeLayer x).2.2, decodeLayer_spec hx⟩

/-- Helper: principal and dual roots are mutually distinct and injective in `(n, k)`. -/
private theorem layerRoot_unique {n1 n2 k1 k2 : Nat} {d1 d2 : Bool}
    (hn1 : n1 ≥ 1) (hn2 : n2 ≥ 1)
    (heq : (if d1 then layerDual n1 k1 else layerPrincipal n1 k1) =
           (if d2 then layerDual n2 k2 else layerPrincipal n2 k2)) :
    n1 = n2 ∧ k1 = k2 ∧ d1 = d2 := by
  let v1 := if d1 then n1 + 1 else n1
  let v2 := if d2 then n2 + 1 else n2
  let q1 := if n1 % 2 = 1 then 4 * k1 + 1 else 4 * k1 + 3
  let q2 := if n2 % 2 = 1 then 4 * k2 + 1 else 4 * k2 + 3
  have hfac1 : (if d1 then layerDual n1 k1 else layerPrincipal n1 k1) + 1 = 2 ^ v1 * q1 := by
    cases d1
    · exact layerPrincipal_add_one hn1 k1
    · exact layerDual_add_one hn1 k1
  have hfac2 : (if d2 then layerDual n2 k2 else layerPrincipal n2 k2) + 1 = 2 ^ v2 * q2 := by
    cases d2
    · exact layerPrincipal_add_one hn2 k2
    · exact layerDual_add_one hn2 k2
  have hpow : 2 ^ v1 * q1 = 2 ^ v2 * q2 := by
    rw [← hfac1, ← hfac2, heq]
  have hq1_odd : q1 % 2 = 1 := by dsimp [q1]; split <;> omega
  have hq2_odd : q2 % 2 = 1 := by dsimp [q2]; split <;> omega
  rcases two_pow_mul_odd_unique hq1_odd hq2_odd hpow with ⟨hv, hq⟩
  have hpar : (n1 % 2 = 1) ↔ (n2 % 2 = 1) := by
    dsimp [q1, q2] at hq
    by_cases h1 : n1 % 2 = 1 <;> by_cases h2 : n2 % 2 = 1 <;> simp_all <;> omega
  have hk : k1 = k2 := by
    dsimp [q1, q2] at hq
    by_cases h1 : n1 % 2 = 1
    · have h2 : n2 % 2 = 1 := hpar.mp h1
      simp only [h1, h2, ↓reduceIte] at hq
      omega
    · have h2 : ¬ (n2 % 2 = 1) := mt hpar.mpr h1
      simp only [h1, h2, ↓reduceIte] at hq
      omega
  have hpar_eq : n1 % 2 = n2 % 2 := by
    by_cases h1 : n1 % 2 = 1
    · have h2 : n2 % 2 = 1 := hpar.mp h1; omega
    · have h2 : ¬ (n2 % 2 = 1) := mt hpar.mpr h1; omega
  have hd : d1 = d2 := by
    cases d1 <;> cases d2 <;> simp [v1, v2] at hv <;> first | rfl | omega
  have hn : n1 = n2 := by
    cases d1 <;> cases d2 <;> simp [v1, v2] at hv <;> first | omega | contradiction
  exact ⟨hn, hk, hd⟩

/-- **Layer Partition (Uniqueness)**:
    Every odd integer belongs to a unique `layerNode n k i` (`n ≥ 1`). -/
theorem layerNode_unique {n1 n2 k1 k2 i1 i2 : Nat}
    (hn1 : n1 ≥ 1) (hn2 : n2 ≥ 1)
    (heq : layerNode n1 k1 i1 = layerNode n2 k2 i2) :
    n1 = n2 ∧ k1 = k2 ∧ i1 = i2 := by
  let t1 := i1 / 2
  let t2 := i2 / 2
  let d1 : Bool := decide (i1 % 2 = 1)
  let d2 : Bool := decide (i2 % 2 = 1)
  let r1 := if d1 then layerDual n1 k1 else layerPrincipal n1 k1
  let r2 := if d2 then layerDual n2 k2 else layerPrincipal n2 k2
  have hnode1 : layerNode n1 k1 i1 = iter f4 t1 r1 := by
    by_cases h : i1 % 2 = 1
    · have hi : i1 = 2 * t1 + 1 := by omega
      have hd : d1 = true := by simp [d1, h]
      rw [hi, layerNode_odd]; simp [r1, hd]
    · have hi : i1 = 2 * t1 := by omega
      have hd : d1 = false := by simp [d1, h]
      rw [hi, layerNode_even]; simp [r1, hd]
  have hnode2 : layerNode n2 k2 i2 = iter f4 t2 r2 := by
    by_cases h : i2 % 2 = 1
    · have hi : i2 = 2 * t2 + 1 := by omega
      have hd : d2 = true := by simp [d2, h]
      rw [hi, layerNode_odd]; simp [r2, hd]
    · have hi : i2 = 2 * t2 := by omega
      have hd : d2 = false := by simp [d2, h]
      rw [hi, layerNode_even]; simp [r2, hd]
  have hiter : iter f4 t1 r1 = iter f4 t2 r2 := by rw [← hnode1, ← hnode2, heq]
  have ho1 : r1 % 2 = 1 := by
    dsimp [r1]; cases d1
    · exact layerPrincipal_odd hn1 k1
    · simp only [↓reduceIte]; unfold layerDual; omega
  have ho2 : r2 % 2 = 1 := by
    dsimp [r2]; cases d2
    · exact layerPrincipal_odd hn2 k2
    · simp only [↓reduceIte]; unfold layerDual; omega
  have hne1 : r1 % 8 ≠ 5 := by
    dsimp [r1]; cases d1
    · exact layerPrincipal_mod8_ne5 hn1 k1
    · exact layerDual_mod8_ne5 hn1 k1
  have hne2 : r2 % 8 ≠ 5 := by
    dsimp [r2]; cases d2
    · exact layerPrincipal_mod8_ne5 hn2 k2
    · exact layerDual_mod8_ne5 hn2 k2
  rcases iter_f4_unique ho1 ho2 hne1 hne2 hiter with ⟨hr, ht⟩
  rcases layerRoot_unique hn1 hn2 hr with ⟨hn, hk, hd⟩
  have hi : i1 = i2 := by
    have hmod : i1 % 2 = i2 % 2 := by
      dsimp [d1, d2] at hd
      by_cases h1 : i1 % 2 = 1 <;> by_cases h2 : i2 % 2 = 1 <;> simp_all <;> omega
    omega
  exact ⟨hn, hk, hi⟩

/-! ### 4. Layer Membership & Iterated Descent to `L₁` -/

/-- `x` belongs to layer `Lₙ(k)`. -/
def InLayer (n k x : Nat) : Prop :=
  ∃ i : Nat, layerNode n k i = x

theorem inLayer_unique {n1 n2 k1 k2 x : Nat}
    (hn1 : n1 ≥ 1) (hn2 : n2 ≥ 1)
    (h1 : InLayer n1 k1 x) (h2 : InLayer n2 k2 x) :
    n1 = n2 ∧ k1 = k2 := by
  rcases h1 with ⟨i1, hi1⟩
  rcases h2 with ⟨i2, hi2⟩
  rcases layerNode_unique hn1 hn2 (hi1.trans hi2.symm) with ⟨hn, hk, _⟩
  exact ⟨hn, hk⟩

theorem inLayer_f4 {n k x : Nat} (hx : InLayer n k x) : InLayer n k (f4 x) := by
  rcases hx with ⟨i, rfl⟩
  exact ⟨i + 2, rfl⟩

/-- One odd Collatz step maps every node of `L_{n+1}(k)` into `Lₙ(nextLayerK n k)`. -/
theorem inLayer_step {n k x : Nat} (hn : n ≥ 1) (hx : InLayer (n + 1) k x) :
    InLayer n (nextLayerK n k) (collatzOdd x) := by
  rcases hx with ⟨i, rfl⟩
  by_cases h : i % 2 = 1
  · have hi : i = 2 * (i / 2) + 1 := by omega
    rw [hi, layerNode_odd, collatzOdd_iter_f4, layer_step_dual hn k]
    exact ⟨1, rfl⟩
  · have hi : i = 2 * (i / 2) := by omega
    rw [hi, layerNode_even, collatzOdd_iter_f4, layer_step_principal hn k]
    exact ⟨0, rfl⟩

/-- `descendToL1 n k` is the `L₁` index reached after `n - 1` odd Collatz steps from `Lₙ(k)`. -/
def descendToL1 : Nat → Nat → Nat
  | 0, k => k
  | 1, k => k
  | n + 2, k => descendToL1 (n + 1) (nextLayerK (n + 1) k)

/-- After `m` steps (`m ≤ n - 1`), any `x ∈ Lₙ(k)` lies in layer `L_{n - m}(_)`. -/
theorem inLayer_iter_step {n k x m : Nat} (hn : n ≥ 1) (hm : m ≤ n - 1) (hx : InLayer n k x) :
    ∃ k', InLayer (n - m) k' (iter collatzOdd m x) := by
  induction m generalizing n k x with
  | zero => exact ⟨k, by simpa [iter] using hx⟩
  | succ m ih =>
    have hn_eq : n = (n - 1) + 1 := by omega
    have hx' : InLayer ((n - 1) + 1) k x := by rwa [← hn_eq]
    have hstep : InLayer (n - 1) (nextLayerK (n - 1) k) (collatzOdd x) :=
      inLayer_step (by omega) hx'
    rcases ih (by omega) (by omega) hstep with ⟨k', hk'⟩
    have hsub : n - 1 - m = n - (m + 1) := by omega
    rw [hsub] at hk'
    exact ⟨k', hk'⟩

/-- Every `x ∈ Lₙ(k)` (`n ≥ 1`) descends in `n - 1` steps into `L₁(descendToL1 n k)`. -/
theorem layer_descend_to_L1 {n k x : Nat} (hn : n ≥ 1) (hx : InLayer n k x) :
    InLayer 1 (descendToL1 n k) (iter collatzOdd (n - 1) x) := by
  induction n generalizing k x with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [descendToL1, iter] using hx
    | succ m =>
      have hstep : InLayer (m + 1) (nextLayerK (m + 1) k) (collatzOdd x) :=
        inLayer_step (by omega) hx
      have hrec := ih (by omega) hstep
      simpa [descendToL1, iter_succ] using hrec

/-- No element of `Lₙ(k)` hits `L₁` strictly before `n - 1` steps. -/
theorem layer_no_early_L1 {n k x m : Nat} (hn : n ≥ 1) (hx : InLayer n k x) (hm : m < n - 1) :
    ∀ k', ¬ InLayer 1 k' (iter collatzOdd m x) := by
  intro k' hL1
  rcases inLayer_iter_step (m := m) hn (by omega) hx with ⟨k'', hk''⟩
  have hnm : n - m ≥ 1 := by omega
  have h1 : (1 : Nat) ≥ 1 := by omega
  have h := (inLayer_unique hnm h1 hk'' hL1).1
  omega

/-! ### 5. Conjecture 6: Unique Forward `k`-Map -/

/-- Number of odd Collatz steps for `L₁(k)` to hit its next `L₁` layer (always `≥ 1`). -/
def forwardSteps (k : Nat) : Nat :=
  (decodeLayer (6 * k + 1)).1

/-- The unique `k'` such that `L₁(k)` descends into `L₁(k')` without intermediate `L₁` hits. -/
def forwardK (k : Nat) : Nat :=
  descendToL1 (decodeLayer (6 * k + 1)).1 (decodeLayer (6 * k + 1)).2.1

theorem forwardSteps_pos (k : Nat) : forwardSteps k ≥ 1 :=
  (decodeLayer_spec (x := 6 * k + 1) (by omega)).1

/-- One odd step from any `x ∈ L₁(k)` lands in the unique layer of `6k + 1`. -/
theorem inLayer_L1_first_step {k x : Nat} (hx : InLayer 1 k x) :
    InLayer (decodeLayer (6 * k + 1)).1 (decodeLayer (6 * k + 1)).2.1 (collatzOdd x) := by
  have h6k : InLayer (decodeLayer (6 * k + 1)).1 (decodeLayer (6 * k + 1)).2.1 (6 * k + 1) :=
    ⟨(decodeLayer (6 * k + 1)).2.2, (decodeLayer_spec (x := 6 * k + 1) (by omega)).2⟩
  rcases hx with ⟨i, rfl⟩
  by_cases h : i % 2 = 1
  · have hi : i = 2 * (i / 2) + 1 := by omega
    rw [hi, layerNode_odd, collatzOdd_iter_f4]
    have hdual : layerDual 1 k = 16 * k + 3 := by
      unfold layerDual layerPrincipal layerMod layerRes
      simp only [Nat.reduceAdd, Nat.reducePow, Nat.one_mod, ↓reduceIte]
      omega
    rw [hdual, collatzOdd_16k3]
    exact inLayer_f4 h6k
  · have hi : i = 2 * (i / 2) := by omega
    rw [hi, layerNode_even, collatzOdd_iter_f4]
    have hprin : layerPrincipal 1 k = 8 * k + 1 := by
      unfold layerPrincipal layerMod layerRes
      simp only [Nat.reduceAdd, Nat.reducePow, Nat.one_mod, ↓reduceIte]
    rw [hprin, collatzOdd_8k1]
    exact h6k

/-- **Conjecture 6 (Existence)**: Every `x ∈ L₁(k)` reaches `L₁(forwardK k)` in `forwardSteps k` steps. -/
theorem forwardK_hits_L1 {k x : Nat} (hx : InLayer 1 k x) :
    InLayer 1 (forwardK k) (iter collatzOdd (forwardSteps k) x) := by
  have hpos : forwardSteps k ≥ 1 := forwardSteps_pos k
  have heq : forwardSteps k = (forwardSteps k - 1) + 1 := by omega
  have hstep1 := inLayer_L1_first_step hx
  have hdesc := layer_descend_to_L1 hpos hstep1
  rw [heq, Nat.add_comm, iter_add]
  simpa [forwardK, forwardSteps, iter] using hdesc

/-- **Conjecture 6 (Minimality)**: No `x ∈ L₁(k)` hits `L₁` strictly between `0` and `forwardSteps k`. -/
theorem forwardK_first_L1 {k x m : Nat} (hx : InLayer 1 k x)
    (hm0 : 0 < m) (hm : m < forwardSteps k) :
    ∀ k', ¬ InLayer 1 k' (iter collatzOdd m x) := by
  have hpos : forwardSteps k ≥ 1 := forwardSteps_pos k
  have hstep1 := inLayer_L1_first_step hx
  have heq : m = 1 + (m - 1) := by omega
  rw [heq, iter_add]
  exact layer_no_early_L1 hpos hstep1 (by omega)

/-- **Conjecture 6 (Uniqueness)**:
    If any `x ∈ L₁(k)` first hits `L₁(k')` at step `s ≥ 1` (with no earlier `L₁` hits),
    then `s = forwardSteps k` and `k' = forwardK k`. -/
theorem forwardK_unique {k k' x s : Nat} (hx : InLayer 1 k x)
    (hs : s ≥ 1)
    (hhit : InLayer 1 k' (iter collatzOdd s x))
    (hmin : ∀ m, 0 < m → m < s → ∀ k'', ¬ InLayer 1 k'' (iter collatzOdd m x)) :
    s = forwardSteps k ∧ k' = forwardK k := by
  have hs_eq : s = forwardSteps k := by
    cases Nat.lt_trichotomy s (forwardSteps k) with
    | inl hlt =>
      exact absurd hhit (forwardK_first_L1 hx hs hlt k')
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        exact absurd (forwardK_hits_L1 hx) (hmin (forwardSteps k) (forwardSteps_pos k) hgt (forwardK k))
  subst hs_eq
  have hk_eq := (inLayer_unique (by omega) (by omega) hhit (forwardK_hits_L1 hx)).2
  exact ⟨rfl, hk_eq⟩

theorem forwardK_zero : forwardK 0 = 0 := by
  have h1 : InLayer 1 0 1 := ⟨0, by decide⟩
  have hhit : InLayer 1 0 (iter collatzOdd 1 1) := by
    rw [iter_succ, iter_zero, collatzOdd_one]
    exact h1
  exact (forwardK_unique h1 (by omega) hhit (by intro m hm0 hm1; omega)).2.symm

/-! ### 6. Reverse Map `R`, Floors `Aᵢ`, and Conjectures 2, 10, 6.1 (1) -/

/-- `k' ∈ R(k)`: `k' > 0` and `L₁(k')` descends directly into `Room(k)` (i.e. `forwardK k' = k`). -/
def InR (k k' : Nat) : Prop :=
  k' > 0 ∧ forwardK k' = k

/-- Floor membership `k ∈ Aᵢ`: `A₀ = {0}`, `A_{i+1} = ⋃_{k ∈ Aᵢ} R(k)`. -/
inductive InFloor : Nat → Nat → Prop where
  | zero : InFloor 0 0
  | step {i k k' : Nat} : InFloor i k → InR k k' → InFloor (i + 1) k'

theorem inFloor_iter_eq_zero {i k : Nat} (h : InFloor i k) :
    iter forwardK i k = 0 := by
  induction h with
  | zero => rfl
  | step _ hr ih =>
    rw [iter_succ, hr.2, ih]

theorem inFloor_iter_pos {i k : Nat} (h : InFloor i k) :
    ∀ t < i, iter forwardK t k > 0 := by
  induction h with
  | zero => intro t ht; omega
  | step _ hr ih =>
    intro t ht
    cases t with
    | zero => exact hr.1
    | succ t =>
      rw [iter_succ, hr.2]
      exact ih t (by omega)

/-- **Conjecture 2 (Disjoint Floors — Unconditional)**:
    No `k` belongs to two distinct floors `Aᵢ` and `Aⱼ` (`i ≠ j`).
    Note: This holds unconditionally from determinism of `forwardK`, without assuming CC. -/
theorem floor_disjoint {i j k : Nat} (hi : InFloor i k) (hj : InFloor j k) : i = j := by
  cases Nat.lt_trichotomy i j with
  | inl hlt =>
    have h0 := inFloor_iter_eq_zero hi
    have hpos := inFloor_iter_pos hj i hlt
    omega
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have h0 := inFloor_iter_eq_zero hj
      have hpos := inFloor_iter_pos hi j hgt
      omega

/-- Every element of `L₁(0)` reaches `1` in 2 odd steps. -/
theorem layer1_zero_reaches_one {x : Nat} (hx : InLayer 1 0 x) : ReachesOne x := by
  rcases hx with ⟨i, rfl⟩
  refine ⟨2, ?_⟩
  by_cases h : i % 2 = 1
  · have hi : i = 2 * (i / 2) + 1 := by omega
    rw [hi, layerNode_odd, iter_succ, collatzOdd_iter_f4]
    have hdual : layerDual 1 0 = 3 := by decide
    rw [hdual, collatzOdd_three, iter_succ, iter_zero, collatzOdd_five]
  · have hi : i = 2 * (i / 2) := by omega
    rw [hi, layerNode_even, iter_succ, collatzOdd_iter_f4]
    have hprin : layerPrincipal 1 0 = 1 := by decide
    rw [hprin, collatzOdd_one, iter_succ, iter_zero, collatzOdd_one]

/-- **Conjecture 10 (Floor-to-`L₁` Lifting — Unconditional)**:
    If `k ∈ Aᵢ` for some floor `i`, then every `x ∈ L₁(k)` reaches `1`. -/
theorem floor_reaches_one {i k : Nat} (hf : InFloor i k) :
    ∀ x, InLayer 1 k x → ReachesOne x := by
  induction hf with
  | zero =>
    intro x hx
    exact layer1_zero_reaches_one hx
  | step _ hr ih =>
    intro x hx
    have hhit : InLayer 1 (forwardK _) (iter collatzOdd (forwardSteps _) x) := forwardK_hits_L1 hx
    rw [hr.2] at hhit
    rcases ih _ hhit with ⟨t, ht⟩
    exact ⟨forwardSteps _ + t, by rw [iter_add, ht]⟩

/-- Helper for `CollatzConjecture → ∀ k, ∃ i, InFloor i k`:
    Strong induction on the number of steps `t` from any `x ∈ L₁(k)` to `1`. -/
private theorem reaches_one_in_floor (t : Nat) :
    ∀ k x, InLayer 1 k x → iter collatzOdd t x = 1 → ∃ i, InFloor i k := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro k x hx ht
    cases k with
    | zero => exact ⟨0, InFloor.zero⟩
    | succ k =>
      have h1_L1 : InLayer 1 0 1 := ⟨0, by decide⟩
      have ht_ge : forwardSteps (k + 1) ≤ t := by
        cases Nat.lt_or_ge t (forwardSteps (k + 1)) with
        | inl hlt =>
          cases t with
          | zero =>
            rw [iter_zero] at ht
            rw [ht] at hx
            have hk0 := (inLayer_unique (by omega) (by omega) hx h1_L1).2
            omega
          | succ t' =>
            have hnot := forwardK_first_L1 hx (by omega : 0 < t' + 1) hlt 0
            rw [ht] at hnot
            exact absurd h1_L1 hnot
        | inr hge => exact hge
      let s := forwardSteps (k + 1)
      have hs_pos : s ≥ 1 := forwardSteps_pos (k + 1)
      have hy_L1 : InLayer 1 (forwardK (k + 1)) (iter collatzOdd s x) := forwardK_hits_L1 hx
      have hy_reach : iter collatzOdd (t - s) (iter collatzOdd s x) = 1 := by
        rw [← iter_add]
        have hadd : s + (t - s) = t := by omega
        rw [hadd]
        exact ht
      rcases ih (t - s) (by omega) (forwardK (k + 1)) (iter collatzOdd s x) hy_L1 hy_reach with ⟨i, hi⟩
      exact ⟨i + 1, InFloor.step hi ⟨by omega, rfl⟩⟩

/-- **Conjecture 6.1 / Conjecture 1 (Equivalence to the Collatz Conjecture)**:
    The Collatz Conjecture holds if and only if every `k ∈ ℕ` lies on some floor `Aᵢ`. -/
theorem collatz_iff_floors_span :
    CollatzConjecture ↔ ∀ k : Nat, ∃ i : Nat, InFloor i k := by
  constructor
  · intro hCC k
    have hx_L1 : InLayer 1 k (layerPrincipal 1 k) := ⟨0, rfl⟩
    have hx_odd : layerPrincipal 1 k % 2 = 1 := layerPrincipal_odd (by omega) k
    rcases hCC (layerPrincipal 1 k) hx_odd with ⟨t, ht⟩
    exact reaches_one_in_floor t k (layerPrincipal 1 k) hx_L1 ht
  · intro hspan x hodd
    rcases layerNode_exists hodd with ⟨n, k, i, hn, hi⟩
    have hx : InLayer n k x := ⟨i, hi⟩
    have hL1 : InLayer 1 (descendToL1 n k) (iter collatzOdd (n - 1) x) :=
      layer_descend_to_L1 hn hx
    rcases hspan (descendToL1 n k) with ⟨fl, hfl⟩
    rcases floor_reaches_one hfl _ hL1 with ⟨t, ht⟩
    exact ⟨(n - 1) + t, by rw [iter_add, ht]⟩

/-- A descending `forwardK`-chain of length `len` from `k` to `0` (visiting `0` for the first time at `len`). -/
def DescendingChain (k len : Nat) : Prop :=
  iter forwardK len k = 0 ∧ ∀ t < len, iter forwardK t k > 0

/-- `k ∈ Aᵢ` if and only if `k` has a descending `forwardK`-chain of length `i` to `0`. -/
theorem inFloor_iff_descendingChain (i k : Nat) :
    InFloor i k ↔ DescendingChain k i := by
  constructor
  · intro h
    exact ⟨inFloor_iter_eq_zero h, inFloor_iter_pos h⟩
  · induction i generalizing k with
    | zero =>
      rintro ⟨h0, _⟩
      rw [iter_zero] at h0
      subst h0
      exact InFloor.zero
    | succ i ih =>
      rintro ⟨h0, hpos⟩
      have hk_pos : k > 0 := hpos 0 (by omega)
      have hnext : DescendingChain (forwardK k) i := by
        refine ⟨by simpa [iter_succ] using h0, fun t ht => ?_⟩
        simpa [iter_succ] using hpos (t + 1) (by omega)
      exact InFloor.step (ih (forwardK k) hnext) ⟨hk_pos, rfl⟩

/-- **Conjecture 7 (Equivalence to the Collatz Conjecture)**:
    The Collatz Conjecture holds if and only if every `k ∈ ℕ` has a unique descending
    `forwardK`-chain to `0`. -/
theorem collatz_iff_unique_chain :
    CollatzConjecture ↔
      ∀ k : Nat, ∃ len : Nat, DescendingChain k len ∧ ∀ len', DescendingChain k len' → len' = len := by
  rw [collatz_iff_floors_span]
  constructor
  · intro hspan k
    rcases hspan k with ⟨i, hi⟩
    refine ⟨i, (inFloor_iff_descendingChain i k).mp hi, fun len' hlen' => ?_⟩
    exact floor_disjoint ((inFloor_iff_descendingChain len' k).mpr hlen') hi
  · intro huniq k
    rcases huniq k with ⟨len, hlen, _⟩
    exact ⟨len, (inFloor_iff_descendingChain len k).mpr hlen⟩

/-- **Conjecture 11 (Equivalence to the Collatz Conjecture)**:
    The Collatz Conjecture holds if and only if for every `N`, finitely many floors
    `A₀ ∪ ... ∪ Aₘ` cover all `k < N` (equivalently, `min (ℕ \ ⋃_{i ≤ m} Aᵢ) → ∞`). -/
theorem collatz_iff_bounded_prefixes :
    CollatzConjecture ↔ ∀ N : Nat, ∃ m : Nat, ∀ k < N, ∃ i ≤ m, InFloor i k := by
  rw [collatz_iff_floors_span]
  constructor
  · intro hspan N
    induction N with
    | zero => exact ⟨0, fun k hk => by omega⟩
    | succ N ih =>
      rcases ih with ⟨m1, hm1⟩
      rcases hspan N with ⟨iN, hiN⟩
      refine ⟨max m1 iN, fun k hk => ?_⟩
      cases Nat.lt_or_ge k N with
      | inl hlt =>
        rcases hm1 k hlt with ⟨i, hi, hfl⟩
        exact ⟨i, Nat.le_trans hi (Nat.le_max_left m1 iN), hfl⟩
      | inr hge =>
        have hkN : k = N := by omega
        subst hkN
        exact ⟨iN, Nat.le_max_right m1 iN, hiN⟩
  · intro hpref k
    rcases hpref (k + 1) with ⟨m, hm⟩
    rcases hm k (by omega) with ⟨i, _, hfl⟩
    exact ⟨i, hfl⟩

end CollatzLean
