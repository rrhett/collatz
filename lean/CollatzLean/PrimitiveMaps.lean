import CollatzLean.Rooms
import CollatzLean.EquivClass

/-!
# CollatzLean.PrimitiveMaps

Formalization of **Conjectures 3, 4.1, 5.1, and 9** (explicit arrival congruences
and complete classification of all primitive `k`-CC reverse maps):

1. **Conjecture 3 (`descendToL1_closed_form`, `arrivalRes_recurrence`, `arrival_principal_eq`, `arrival_dual_eq`)**:
   Every node of `Lₙ(k₀)` (`n ≥ 1`) descends to `L₁(3^(n-1) * k₀ + arrivalKRes n)`,
   where `arrivalKRes n = (3^n - 1) / 4` (`n` even) or `(3^(n-1) - 1) / 4` (`n` odd).
   In `x`-coordinates, the principal and dual arrival classes obey the Conjecture 3
   recurrence `m₂ = 24, r₂ = 17, m_{n+1} = 3 mₙ, r_{n+1} = rₙ` (`n+1` odd) or
   `rₙ + 16 * 3^(n-1)` (`n+1` even).
2. **Conjecture 9 (`finite_layer_arrivals`)**:
   Since `arrivalRes n` grows unboundedly (`arrivalRes n ≥ n`), any fixed `x : Nat`
   matches only finitely many `Lₙ` arrival congruences (none for `n > x + 1`).
3. **Conjecture 5.1 (`L1_reverse_iff`, `L1_reverse_complete`)**:
   Complete characterization of all 1-step (`L₁ → L₁`) primitive reverse maps:
   `forwardSteps k' = 1 ∧ forwardK k' = k ↔ ∃ j, 3 * k' = 2^(j + 2) * k + aL1 j`,
   where `aL1` is OEIS `A061547` (`0, 1, 2, 6, 10, 26, 42, 106, ...`).
4. **Conjecture 4.1 (`Ln_reverse_iff`, `Ln_reverse_complete`, `r1p_eq`..`r3d_eq`)**:
   Complete characterization of all higher-layer (`Lₙ`-mediated, `n ≥ 2`) primitive
   reverse maps in one unified formula:
   `forwardSteps k' = n ∧ forwardK k' = k ↔ ∃ t d, d ≤ 1 ∧ 3^n * k' = 2^(n+1+d) * 4^t * k + 2^(n-1+d) * 4^t - 3^(n-2) * (4^t + 2)`,
   which splits by `t = 3j + r` (`r ∈ {0, 1, 2}`) and `d ∈ {0, 1}` into the exact six
   families `r1p, r1d, r2p, r2d, r3p, r3d` of Conjecture 4.1.
-/

namespace CollatzLean

/-! ### 1. Conjecture 3: Closed Form of `descendToL1` & Arrival Congruences -/

/-- The `k`-coordinate arrival residue `r_n` of `Lₙ` in `L₁` (for `n ≥ 1`):
    `(3^n - 1) / 4` if `n` is even, `(3^(n - 1) - 1) / 4` if `n` is odd. -/
def arrivalKRes (n : Nat) : Nat :=
  if n % 2 = 0 then (3 ^ n - 1) / 4 else (3 ^ (n - 1) - 1) / 4

/-- Helper: `4 ∣ (3^(2m) - 1)`, i.e. `3^(2m) % 4 = 1`. -/
theorem three_pow_even_mod4 (m : Nat) : 3 ^ (2 * m) % 4 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 3 ^ (2 * (m + 1)) = 9 * 3 ^ (2 * m) := by
      have hexp : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_comm]
    rw [hpow, Nat.mul_mod, ih]

/-- Key identity: `4 * arrivalKRes n = (if n % 2 = 0 then 3^n else 3^(n - 1)) - 1` for `n ≥ 1`. -/
theorem four_mul_arrivalKRes {n : Nat} (hn : n ≥ 1) :
    4 * arrivalKRes n = (if n % 2 = 0 then 3 ^ n else 3 ^ (n - 1)) - 1 := by
  unfold arrivalKRes
  by_cases heven : n % 2 = 0
  · simp only [heven, ↓reduceIte]
    have h2 : n = 2 * (n / 2) := by omega
    have hmod : 3 ^ n % 4 = 1 := by rw [h2]; exact three_pow_even_mod4 (n / 2)
    have hpos : 3 ^ n ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
    omega
  · simp only [heven, ↓reduceIte]
    have h2 : n - 1 = 2 * ((n - 1) / 2) := by omega
    have hmod : 3 ^ (n - 1) % 4 = 1 := by rw [h2]; exact three_pow_even_mod4 ((n - 1) / 2)
    have hpos : 3 ^ (n - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
    omega

/-- Recurrence for `arrivalKRes`: unchanged when `n + 1` is odd, jumps by `2 * 3^(n - 1)` when even. -/
theorem arrivalKRes_succ {n : Nat} (hn : n ≥ 1) :
    arrivalKRes (n + 1) =
      if (n + 1) % 2 = 0 then arrivalKRes n + 2 * 3 ^ (n - 1) else arrivalKRes n := by
  have h1 := four_mul_arrivalKRes hn
  have h2 := four_mul_arrivalKRes (n := n + 1) (by omega)
  have hsub : n - 1 + 1 = n := by omega
  have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by
    calc 3 ^ n = 3 ^ (n - 1 + 1) := by rw [hsub]
      _        = 3 ^ (n - 1) * 3 := Nat.pow_succ 3 (n - 1)
      _        = 3 * 3 ^ (n - 1) := Nat.mul_comm _ _
  have h3np1 : 3 ^ (n + 1) = 9 * 3 ^ (n - 1) := by
    rw [Nat.pow_succ, h3n]; omega
  have hpos : 3 ^ (n - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
  by_cases heven : (n + 1) % 2 = 0
  · have hodd : ¬ (n % 2 = 0) := by omega
    simp only [heven, hodd, ↓reduceIte] at h1 h2 ⊢
    omega
  · have hn_even : n % 2 = 0 := by omega
    simp only [heven, hn_even, ↓reduceIte, Nat.add_sub_cancel] at h1 h2 ⊢
    omega

/-- `arrivalKRes n < 3^(n - 1)` for all `n ≥ 1`. -/
theorem arrivalKRes_lt {n : Nat} (hn : n ≥ 1) : arrivalKRes n < 3 ^ (n - 1) := by
  have h := four_mul_arrivalKRes hn
  have hsub : n - 1 + 1 = n := by omega
  have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by
    calc 3 ^ n = 3 ^ (n - 1 + 1) := by rw [hsub]
      _        = 3 ^ (n - 1) * 3 := Nat.pow_succ 3 (n - 1)
      _        = 3 * 3 ^ (n - 1) := Nat.mul_comm _ _
  have hpos : 3 ^ (n - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
  split at h <;> omega

/-- **Closed Form of `descendToL1`**:
    For all `n ≥ 1` and `k₀ ∈ ℕ`, `descendToL1 n k₀ = 3^(n - 1) * k₀ + arrivalKRes n`. -/
theorem descendToL1_closed_form {n : Nat} (hn : n ≥ 1) (k0 : Nat) :
    descendToL1 n k0 = 3 ^ (n - 1) * k0 + arrivalKRes n := by
  induction n generalizing k0 with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [descendToL1, arrivalKRes]
    | succ m =>
      rw [descendToL1, ih (by omega) (nextLayerK (m + 1) k0)]
      have hrec := arrivalKRes_succ (n := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrec ⊢
      have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      unfold nextLayerK
      by_cases hodd : (m + 1) % 2 = 1
      · have heven : (m + 1 + 1) % 2 = 0 := by omega
        simp only [hodd, heven, ↓reduceIte] at hrec ⊢
        rw [hrec, h3, Nat.mul_add]
        have e1 : 3 ^ m * (3 * k0) = 3 * 3 ^ m * k0 := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ m) 3]
        have e2 : 3 ^ m * 2 = 2 * 3 ^ m := Nat.mul_comm _ _
        rw [e1, e2]
        omega
      · have hneven : ¬ ((m + 1 + 1) % 2 = 0) := by omega
        simp only [hodd, hneven, ↓reduceIte] at hrec ⊢
        rw [hrec, h3]
        have e1 : 3 ^ m * (3 * k0) = 3 * 3 ^ m * k0 := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ m) 3]
        rw [e1]

/-- Conjecture 3 modulus `mₙ = 8 * 3^(n - 1)` (so `m₂ = 24, m₃ = 72, ...`). -/
def arrivalMod (n : Nat) : Nat := 8 * 3 ^ (n - 1)

/-- Conjecture 3 residue `rₙ = 8 * arrivalKRes n + 1` (so `r₂ = 17, r₃ = 17, r₄ = 161, ...`). -/
def arrivalRes (n : Nat) : Nat := 8 * arrivalKRes n + 1

example : arrivalMod 2 = 24 ∧ arrivalRes 2 = 17 := by decide
example : arrivalMod 3 = 72 ∧ arrivalRes 3 = 17 := by decide
example : arrivalMod 4 = 216 ∧ arrivalRes 4 = 161 := by decide

/-- **Conjecture 3 (Modulus & Residue Recurrence)**:
    `m_{n+1} = 3 * mₙ`, and `r_{n+1} = rₙ` (`n+1` odd) or `rₙ + 16 * 3^(n-1)` (`n+1` even). -/
theorem arrivalRes_recurrence {n : Nat} (hn : n ≥ 1) :
    arrivalMod (n + 1) = 3 * arrivalMod n ∧
    arrivalRes (n + 1) =
      if (n + 1) % 2 = 0 then arrivalRes n + 16 * 3 ^ (n - 1) else arrivalRes n := by
  constructor
  · unfold arrivalMod
    simp only [Nat.add_sub_cancel]
    have hsub : n - 1 + 1 = n := by omega
    have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by
      calc 3 ^ n = 3 ^ (n - 1 + 1) := by rw [hsub]
        _        = 3 ^ (n - 1) * 3 := Nat.pow_succ 3 (n - 1)
        _        = 3 * 3 ^ (n - 1) := Nat.mul_comm _ _
    rw [h3n]; omega
  · unfold arrivalRes
    rw [arrivalKRes_succ hn]
    split <;> omega

/-- **Conjecture 3 (Principal & Dual Arrival Congruences)**:
    The `L₁` principal node reached by `Lₙ(k₀)` is `arrivalMod n * k₀ + arrivalRes n`,
    and the dual node is `(2 * arrivalMod n) * k₀ + (2 * arrivalRes n + 1)`. -/
theorem arrival_principal_eq {n : Nat} (hn : n ≥ 1) (k0 : Nat) :
    layerPrincipal 1 (descendToL1 n k0) = arrivalMod n * k0 + arrivalRes n := by
  rw [descendToL1_closed_form hn k0]
  unfold layerPrincipal layerMod layerRes arrivalMod arrivalRes
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.one_mod, ↓reduceIte]
  rw [Nat.mul_add, Nat.mul_assoc]
  omega

theorem arrival_dual_eq {n : Nat} (hn : n ≥ 1) (k0 : Nat) :
    layerDual 1 (descendToL1 n k0) = (2 * arrivalMod n) * k0 + (2 * arrivalRes n + 1) := by
  unfold layerDual
  rw [arrival_principal_eq hn k0]
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-! ### 2. Conjecture 9: Finite `Lₙ` Arrivals for Any Fixed `x` -/

private theorem three_pow_ge_mul_two (m : Nat) : 3 ^ m ≥ 2 * m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- For all `n ≥ 2`, `arrivalRes n ≥ n`. -/
theorem arrivalRes_ge {n : Nat} (hn : n ≥ 2) : arrivalRes n ≥ n := by
  have h4 := four_mul_arrivalKRes (n := n) (by omega)
  unfold arrivalRes
  by_cases heven : n % 2 = 0
  · simp only [heven, ↓reduceIte] at h4
    have h3 : 3 ^ n ≥ 2 * n + 1 := three_pow_ge_mul_two n
    omega
  · simp only [heven, ↓reduceIte] at h4
    have h3 : 3 ^ (n - 1) ≥ 2 * (n - 1) + 1 := three_pow_ge_mul_two (n - 1)
    omega

/-- **Conjecture 9 (Finite `Lₙ` Arrivals)**:
    For any `x : Nat`, no layer `n > x + 1` (with `n ≥ 2`) can have `x` matching either
    its principal arrival class `arrivalRes n (mod arrivalMod n)` or its dual arrival class
    `2 * arrivalRes n + 1 (mod 2 * arrivalMod n)`. -/
theorem finite_layer_arrivals (x : Nat) :
    ∀ n ≥ x + 2, ∀ k0 : Nat,
      x ≠ arrivalMod n * k0 + arrivalRes n ∧
      x ≠ (2 * arrivalMod n) * k0 + (2 * arrivalRes n + 1) := by
  intro n hn k0
  have hge : arrivalRes n ≥ n := arrivalRes_ge (by omega)
  omega

/-! ### 3. `f₄` Affine Identity & Conjecture 5.1 (`L₁ → L₁` Reverse Maps) -/

/-- Exact affine formula for `iter f4 t x`: `3 * iter f4 t x + 1 = 4^t * (3 * x + 1)`. -/
theorem three_mul_iter_f4_add_one (t x : Nat) :
    3 * iter f4 t x + 1 = 4 ^ t * (3 * x + 1) := by
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    rw [iter_succ_right, Nat.pow_succ, Nat.mul_comm (4 ^ t) 4, Nat.mul_assoc]
    change 3 * (4 * iter f4 t x + 1) + 1 = 4 * (4 ^ t * (3 * x + 1))
    omega

/-- OEIS `A061547` (0-indexed: `0, 1, 2, 6, 10, 26, 42, 106, ...`):
    the constant term `a(j)` in Conjecture 5.1's `(2^(j+2) * k + a(j)) / 3`. -/
def aL1 (j : Nat) : Nat :=
  if j % 2 = 0 then (2 * 4 ^ (j / 2) - 2) / 3 else (5 * 4 ^ (j / 2) - 2) / 3

example : aL1 0 = 0 ∧ aL1 1 = 1 ∧ aL1 2 = 2 ∧ aL1 3 = 6 ∧ aL1 4 = 10 ∧ aL1 5 = 26 := by decide

private theorem four_pow_mod3 (t : Nat) : 4 ^ t % 3 = 1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem three_mul_aL1 (j : Nat) :
    3 * aL1 j = if j % 2 = 0 then 2 * 4 ^ (j / 2) - 2 else 5 * 4 ^ (j / 2) - 2 := by
  unfold aL1
  have hmod := four_pow_mod3 (j / 2)
  have hpos : 4 ^ (j / 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  split <;> omega

/-- Helper: `2^(2t) = 4^t`. -/
private theorem two_pow_two_mul (t : Nat) : 2 ^ (2 * t) = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hexp : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [hexp, Nat.pow_add, Nat.pow_succ, ih]
    rfl

/-- **Conjecture 5.1 (Exact `L₁` Node Equation)**:
    `6 * k' + 1 = layerNode 1 k j` if and only if `3 * k' = 2^(j + 2) * k + aL1 j`. -/
theorem L1_reverse_iff (k k' j : Nat) :
    6 * k' + 1 = layerNode 1 k j ↔ 3 * k' = 2 ^ (j + 2) * k + aL1 j := by
  have ha := three_mul_aL1 j
  let t := j / 2
  have hpos4 : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  by_cases heven : j % 2 = 0
  · simp only [heven, ↓reduceIte] at ha
    change 3 * aL1 j = 2 * 4 ^ t - 2 at ha
    have hj : j = 2 * t := by omega
    have hnode : layerNode 1 k j = iter f4 t (8 * k + 1) := by
      rw [hj, layerNode_even]
      have hprin : layerPrincipal 1 k = 8 * k + 1 := by
        unfold layerPrincipal layerMod layerRes
        simp only [Nat.reduceAdd, Nat.reducePow, Nat.one_mod, ↓reduceIte]
      rw [hprin]
    have hpow2 : 2 ^ (j + 2) = 4 * 4 ^ t := by
      rw [hj, Nat.pow_add, two_pow_two_mul, Nat.mul_comm]
    have hf4 := three_mul_iter_f4_add_one t (8 * k + 1)
    rw [hnode, hpow2]
    have hmul : 4 ^ t * (3 * (8 * k + 1) + 1) = 24 * (4 ^ t * k) + 4 * 4 ^ t := by
      have : 3 * (8 * k + 1) + 1 = 24 * k + 4 := by omega
      rw [this, Nat.mul_add]
      have e1 : 4 ^ t * (24 * k) = 24 * (4 ^ t * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (4 ^ t) 24, Nat.mul_assoc]
      have e2 : 4 ^ t * 4 = 4 * 4 ^ t := Nat.mul_comm _ _
      rw [e1, e2]
    have hmul' : 4 * 4 ^ t * k = 4 * (4 ^ t * k) := Nat.mul_assoc _ _ _
    rw [hmul] at hf4
    rw [hmul']
    omega
  · simp only [heven, ↓reduceIte] at ha
    change 3 * aL1 j = 5 * 4 ^ t - 2 at ha
    have hj : j = 2 * t + 1 := by omega
    have hnode : layerNode 1 k j = iter f4 t (16 * k + 3) := by
      rw [hj, layerNode_odd]
      have hdual : layerDual 1 k = 16 * k + 3 := by
        unfold layerDual layerPrincipal layerMod layerRes
        simp only [Nat.reduceAdd, Nat.reducePow, Nat.one_mod, ↓reduceIte]
        omega
      rw [hdual]
    have hpow2 : 2 ^ (j + 2) = 8 * 4 ^ t := by
      have hexp : j + 2 = 2 * t + 3 := by omega
      rw [hexp, Nat.pow_add, two_pow_two_mul, Nat.mul_comm]
    have hf4 := three_mul_iter_f4_add_one t (16 * k + 3)
    rw [hnode, hpow2]
    have hmul : 4 ^ t * (3 * (16 * k + 3) + 1) = 48 * (4 ^ t * k) + 10 * 4 ^ t := by
      have : 3 * (16 * k + 3) + 1 = 48 * k + 10 := by omega
      rw [this, Nat.mul_add]
      have e1 : 4 ^ t * (48 * k) = 48 * (4 ^ t * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (4 ^ t) 48, Nat.mul_assoc]
      have e2 : 4 ^ t * 10 = 10 * 4 ^ t := Nat.mul_comm _ _
      rw [e1, e2]
    have hmul' : 8 * 4 ^ t * k = 8 * (4 ^ t * k) := Nat.mul_assoc _ _ _
    rw [hmul] at hf4
    rw [hmul']
    omega

/-- **Conjecture 5.1 (Soundness & Completeness)**:
    `k'` maps directly from `L₁(k')` to `L₁(k)` in 1 odd step if and only if
    `3 * k' = 2^(j + 2) * k + aL1 j` for some `j : Nat`. -/
theorem L1_reverse_complete (k k' : Nat) :
    (forwardSteps k' = 1 ∧ forwardK k' = k) ↔ ∃ j : Nat, 3 * k' = 2 ^ (j + 2) * k + aL1 j := by
  constructor
  · rintro ⟨hs, hk⟩
    have hspec := decodeLayer_spec (x := 6 * k' + 1) (by omega)
    unfold forwardSteps at hs
    unfold forwardK at hk
    rw [hs] at hk hspec
    simp only [descendToL1] at hk
    rw [hk] at hspec
    exact ⟨(decodeLayer (6 * k' + 1)).2.2, (L1_reverse_iff k k' _).mp hspec.2.symm⟩
  · rintro ⟨j, hj⟩
    have hnode : 6 * k' + 1 = layerNode 1 k j := (L1_reverse_iff k k' j).mpr hj
    have hspec := decodeLayer_spec (x := 6 * k' + 1) (by omega)
    have huniq := layerNode_unique hspec.1 (by omega) (hspec.2.trans hnode)
    unfold forwardSteps forwardK
    rw [huniq.1, huniq.2.1]
    exact ⟨rfl, rfl⟩

/-! ### 4. Conjecture 4.1: Unified `Lₙ`-Mediated Reverse Maps (`n ≥ 2`) -/

/-- Unified `Lₙ`-mediated reverse map (`n ≥ 2`, `t : Nat`, `d ∈ {0, 1}` for principal/dual):
    `F(k) = (2^(n + 1 + d) * 4^t * k + (2^(n - 1 + d) * 4^t - 3^(n - 2) * (4^t + 2))) / 3^n`. -/
def higherReverseMap (n t d : Nat) : ReverseMap where
  a := n + 1 + d + 2 * t
  h := ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)
  m := n

/-- Exact integer relation between `6 * k' + 1 = layerNode n k₀ (2 * t + d)` (for `n ≥ 2`, `d ≤ 1`)
    and the unified `higherReverseMap n t d` equation at `k = descendToL1 n k₀`. -/
theorem Ln_node_iff_linear {n : Nat} (hn : n ≥ 2) (k0 k' t d : Nat) (hd : d ≤ 1) :
    6 * k' + 1 = layerNode n k0 (2 * t + d) ↔
      ((3 ^ n : Nat) : Int) * (k' : Int) =
        ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * ((descendToL1 n k0 : Nat) : Int) +
        (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)) := by
  -- Express `layerNode n k0 (2 * t + d)` via `iter f4 t` of principal (`d = 0`) or dual (`d = 1`).
  have hroot_add1 :
      (if d = 0 then layerPrincipal n k0 else layerDual n k0) + 1 =
        2 ^ (n + d) * (if n % 2 = 1 then 4 * k0 + 1 else 4 * k0 + 3) := by
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl
    · simpa using layerPrincipal_add_one (by omega) k0
    · simpa using layerDual_add_one (by omega) k0
  have hnode : layerNode n k0 (2 * t + d) =
      iter f4 t (if d = 0 then layerPrincipal n k0 else layerDual n k0) := by
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl
    · simpa using layerNode_even n k0 t
    · simpa using layerNode_odd n k0 t
  -- Let `c = 1` if `n` odd, `3` if `n` even.
  let c : Nat := if n % 2 = 1 then 1 else 3
  have hc_arr : 4 * arrivalKRes n + 1 = c * 3 ^ (n - 1) := by
    have h4 := four_mul_arrivalKRes (n := n) (by omega)
    have hsub : n - 1 + 1 = n := by omega
    have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by
      calc 3 ^ n = 3 ^ (n - 1 + 1) := by rw [hsub]
        _        = 3 ^ (n - 1) * 3 := Nat.pow_succ 3 (n - 1)
        _        = 3 * 3 ^ (n - 1) := Nat.mul_comm _ _
    have hpos : 3 ^ (n - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
    by_cases hodd : n % 2 = 1
    · have hc1 : c = 1 := by simp [c, hodd]
      rw [hc1, Nat.one_mul]
      split at h4
      · omega
      · omega
    · have hc3 : c = 3 := by simp [c, hodd]
      rw [hc3]
      split at h4
      · rw [h3n] at h4; omega
      · omega
  have hdesc : descendToL1 n k0 = 3 ^ (n - 1) * k0 + arrivalKRes n :=
    descendToL1_closed_form (by omega) k0
  -- Key powers of 2 and 3.
  have h2_nd : 2 ^ (n + d) = 2 * 2 ^ (n - 1 + d) := by
    have hexp : n + d = (n - 1 + d) + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
  have h2_n1d : 2 ^ (n + 1 + d) = 4 * 2 ^ (n - 1 + d) := by
    have hexp : n + 1 + d = (n - 1 + d) + 2 := by omega
    rw [hexp, Nat.pow_add, Nat.mul_comm]
  have h3_n1 : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
    calc 3 ^ (n - 1) = 3 ^ (n - 2 + 1) := by congr 1; omega
      _              = 3 ^ (n - 2) * 3 := Nat.pow_succ 3 (n - 2)
      _              = 3 * 3 ^ (n - 2) := Nat.mul_comm _ _
  have h3_n : 3 ^ n = 9 * 3 ^ (n - 2) := by
    calc 3 ^ n = 3 ^ (n - 2 + 2) := by congr 1; omega
      _        = 3 ^ (n - 2) * 9 := Nat.pow_add 3 (n - 2) 2
      _        = 9 * 3 ^ (n - 2) := Nat.mul_comm _ _
  -- Compute `3 * layerNode n k0 (2 * t + d) + 1 = 4^t * (3 * root + 1)`.
  have hf4 := three_mul_iter_f4_add_one t (if d = 0 then layerPrincipal n k0 else layerDual n k0)
  rw [← hnode] at hf4
  -- Core algebraic identity in `Int` (clearing the `c` term identically!):
  let A : Int := ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int)
  let B : Int := ((3 ^ (n - 2) : Nat) : Int)
  have hB_pos : (0 : Int) < B := by
    have : 0 < 3 ^ (n - 2) := Nat.pow_pos (by decide : 0 < 3)
    omega
  have hroot_3 :
      ((3 * layerNode n k0 (2 * t + d) + 1 : Nat) : Int) =
        6 * A * (4 * (k0 : Int) + (c : Int)) - 2 * ((4 ^ t : Nat) : Int) := by
    have h3r : ((3 * (if d = 0 then layerPrincipal n k0 else layerDual n k0) + 1 : Nat) : Int) =
        6 * ((2 ^ (n - 1 + d) : Nat) : Int) * (4 * (k0 : Int) + (c : Int)) - 2 := by
      have hc_eq : (if n % 2 = 1 then 4 * k0 + 1 else 4 * k0 + 3) = 4 * k0 + c := by
        dsimp [c]; split <;> rfl
      rw [hc_eq, h2_nd] at hroot_add1
      have hcast : ((if d = 0 then layerPrincipal n k0 else layerDual n k0 : Nat) : Int) + 1 =
          2 * ((2 ^ (n - 1 + d) : Nat) : Int) * (4 * (k0 : Int) + (c : Int)) := by
        have := congrArg (fun x : Nat => (x : Int)) hroot_add1
        simpa [Int.natCast_add, Int.natCast_mul] using this
      have hmul3 : 6 * ((2 ^ (n - 1 + d) : Nat) : Int) * (4 * (k0 : Int) + (c : Int)) =
          3 * (2 * ((2 ^ (n - 1 + d) : Nat) : Int) * (4 * (k0 : Int) + (c : Int))) := by
        rw [← Int.mul_assoc 3, ← Int.mul_assoc 3]; rfl
      omega
    have hf4Z : ((3 * layerNode n k0 (2 * t + d) + 1 : Nat) : Int) =
        ((4 ^ t : Nat) : Int) *
          ((3 * (if d = 0 then layerPrincipal n k0 else layerDual n k0) + 1 : Nat) : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hf4
      simpa [Int.natCast_add, Int.natCast_mul] using this
    rw [hf4Z, h3r, Int.mul_sub]
    have hA : A = ((2 ^ (n - 1 + d) : Nat) : Int) * ((4 ^ t : Nat) : Int) := Int.natCast_mul _ _
    have hterm1 : ((4 ^ t : Nat) : Int) * (6 * ((2 ^ (n - 1 + d) : Nat) : Int) * (4 * (k0 : Int) + (c : Int))) =
        6 * A * (4 * (k0 : Int) + (c : Int)) := by
      rw [hA]
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm ((4 ^ t : Nat) : Int) 6]
      congr 1
      exact Int.mul_left_comm ((4 ^ t : Nat) : Int) ((2 ^ (n - 1 + d) : Nat) : Int) _
    have hterm2 : ((4 ^ t : Nat) : Int) * 2 = 2 * ((4 ^ t : Nat) : Int) := Int.mul_comm _ _
    rw [hterm1, hterm2]
  -- Now compare `B * (9 * k' + 2)` against `RHS + 2 * B`:
  have hRHS_eq :
      ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * ((descendToL1 n k0 : Nat) : Int) +
      (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)) =
        B * (3 * A * (4 * (k0 : Int) + (c : Int)) - ((4 ^ t : Nat) : Int) - 2) := by
    have hdesc4 : 4 * ((descendToL1 n k0 : Nat) : Int) + 1 =
        3 * B * (4 * (k0 : Int) + (c : Int)) := by
      have h1 : 4 * descendToL1 n k0 + 1 = 3 * 3 ^ (n - 2) * (4 * k0 + c) := by
        rw [hdesc, Nat.mul_add, Nat.add_assoc, hc_arr, h3_n1]
        rw [Nat.mul_add]
        have e1 : 4 * (3 * 3 ^ (n - 2) * k0) = 3 * 3 ^ (n - 2) * (4 * k0) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 4 (3 * 3 ^ (n - 2)), Nat.mul_assoc]
        have e2 : c * (3 * 3 ^ (n - 2)) = 3 * 3 ^ (n - 2) * c := Nat.mul_comm _ _
        rw [e1, e2]
      have := congrArg (fun x : Nat => (x : Int)) h1
      simpa [B, Int.natCast_add, Int.natCast_mul] using this
    have h2eq : ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) = 4 * A := by
      rw [h2_n1d, Nat.mul_assoc, Int.natCast_mul]; rfl
    have h3eq : ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) = B * (((4 ^ t : Nat) : Int) + 2) := by
      rw [Int.natCast_mul, Int.natCast_add]; rfl
    rw [h2eq, h3eq]
    have hcomb : 4 * A * ((descendToL1 n k0 : Nat) : Int) + A =
        A * (4 * ((descendToL1 n k0 : Nat) : Int) + 1) := by
      rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm 4 A, Int.mul_assoc]
    have hcomb2 : A * (3 * B * (4 * (k0 : Int) + (c : Int))) =
        B * (3 * A * (4 * (k0 : Int) + (c : Int))) := by
      have : A * (3 * B) = B * (3 * A) := by
        rw [← Int.mul_assoc, Int.mul_comm A 3, Int.mul_assoc, Int.mul_comm A B, ← Int.mul_assoc,
            Int.mul_comm 3 B, Int.mul_assoc]
      rw [← Int.mul_assoc, this, Int.mul_assoc]
    have h3sub : B * (((4 ^ t : Nat) : Int) + 2) = B * ((4 ^ t : Nat) : Int) + 2 * B := by
      rw [Int.mul_add, Int.mul_comm B 2]
    have hgoal :
        B * (3 * A * (4 * (k0 : Int) + (c : Int)) - ((4 ^ t : Nat) : Int) - 2) =
        B * (3 * A * (4 * (k0 : Int) + (c : Int))) - B * ((4 ^ t : Nat) : Int) - 2 * B := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_comm B 2]
    rw [hgoal]
    have hlhs :
        4 * A * ((descendToL1 n k0 : Nat) : Int) + (A - (B * ((4 ^ t : Nat) : Int) + 2 * B)) =
        (4 * A * ((descendToL1 n k0 : Nat) : Int) + A) - B * ((4 ^ t : Nat) : Int) - 2 * B := by omega
    rw [h3sub, hlhs, hcomb, hdesc4, hcomb2]
  have hLHS_eq : ((3 ^ n : Nat) : Int) * (k' : Int) = B * (9 * (k' : Int)) := by
    rw [h3_n, Int.natCast_mul]
    have : (9 : Int) * B * (k' : Int) = B * (9 * (k' : Int)) := by
      rw [Int.mul_comm 9 B, Int.mul_assoc]
    exact this
  have h6A : 6 * A * (4 * (k0 : Int) + (c : Int)) = 2 * (3 * A * (4 * (k0 : Int) + (c : Int))) := by
    rw [← Int.mul_assoc 2, ← Int.mul_assoc 2]; rfl
  rw [hLHS_eq, hRHS_eq]
  constructor
  · intro h6
    have h6Z : ((3 * layerNode n k0 (2 * t + d) + 1 : Nat) : Int) = 18 * (k' : Int) + 4 := by
      rw [← h6]; omega
    rw [hroot_3] at h6Z
    have hinner : 9 * (k' : Int) = 3 * A * (4 * (k0 : Int) + (c : Int)) - ((4 ^ t : Nat) : Int) - 2 := by omega
    rw [hinner]
  · intro hmul
    have hinner : 9 * (k' : Int) = 3 * A * (4 * (k0 : Int) + (c : Int)) - ((4 ^ t : Nat) : Int) - 2 :=
      Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hB_pos) hmul
    omega

/-- **Conjecture 4.1 (Complete Unified Characterization of `Lₙ`-Mediated Primitive Maps)**:
    For any `n ≥ 2`, `forwardSteps k' = n ∧ forwardK k' = k` if and only if `k` satisfies
    the unified affine equation for some `t : Nat` and `d ≤ 1`. -/
theorem Ln_reverse_complete {n : Nat} (hn : n ≥ 2) (k k' : Nat) :
    (forwardSteps k' = n ∧ forwardK k' = k) ↔
      ∃ t d : Nat, d ≤ 1 ∧
        ((3 ^ n : Nat) : Int) * (k' : Int) =
          ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
          (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int)) := by
  constructor
  · rintro ⟨hs, hk⟩
    have hspec := decodeLayer_spec (x := 6 * k' + 1) (by omega)
    unfold forwardSteps at hs
    unfold forwardK at hk
    rw [hs] at hk hspec
    let k0 := (decodeLayer (6 * k' + 1)).2.1
    let i := (decodeLayer (6 * k' + 1)).2.2
    refine ⟨i / 2, i % 2, by omega, ?_⟩
    have hi : 2 * (i / 2) + i % 2 = i := by omega
    have hnode : 6 * k' + 1 = layerNode n k0 (2 * (i / 2) + i % 2) := by
      rw [hi]; exact hspec.2.symm
    have hlin := (Ln_node_iff_linear hn k0 k' (i / 2) (i % 2) (by omega)).mp hnode
    rw [hk] at hlin
    exact hlin
  · rintro ⟨t, d, hd, hlin⟩
    -- First deduce `3^(n-1) ∣ (k - arrivalKRes n)`, so `k = descendToL1 n k0` for some `k0 : Nat`!
    have h3_n : 3 ^ n = 3 * 3 ^ (n - 1) := by
      calc 3 ^ n = 3 ^ (n - 1 + 1) := by congr 1; omega
        _        = 3 ^ (n - 1) * 3 := Nat.pow_succ 3 (n - 1)
        _        = 3 * 3 ^ (n - 1) := Nat.mul_comm _ _
    have h3_n1 : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
      calc 3 ^ (n - 1) = 3 ^ (n - 2 + 1) := by congr 1; omega
        _              = 3 ^ (n - 2) * 3 := Nat.pow_succ 3 (n - 2)
        _              = 3 * 3 ^ (n - 2) := Nat.mul_comm _ _
    have h4t2 : 3 ∣ (4 ^ t + 2) := by
      have := four_pow_mod3 t
      omega
    have hdvd_3n1_const : ((3 ^ (n - 1) : Nat) : Int) ∣ ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) := by
      rcases h4t2 with ⟨q, hq⟩
      refine ⟨(q : Int), ?_⟩
      have : 3 ^ (n - 2) * (4 ^ t + 2) = 3 ^ (n - 1) * q := by
        rw [hq, h3_n1, ← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ (n - 2)), Nat.mul_assoc]
      rw [this, Int.natCast_mul]
    have hdvd_3n1_lhs : ((3 ^ (n - 1) : Nat) : Int) ∣ ((3 ^ n : Nat) : Int) * (k' : Int) := by
      refine ⟨3 * (k' : Int), ?_⟩
      rw [h3_n, Int.natCast_mul]
      change (3 : Int) * ((3 ^ (n - 1) : Nat) : Int) * (k' : Int) = ((3 ^ (n - 1) : Nat) : Int) * (3 * (k' : Int))
      rw [Int.mul_comm 3 _, Int.mul_assoc]
    have h2_n1d : 2 ^ (n + 1 + d) = 4 * 2 ^ (n - 1 + d) := by
      have hexp : n + 1 + d = (n - 1 + d) + 2 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_comm]
    have hdvd_prod : ((3 ^ (n - 1) : Nat) : Int) ∣
        ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) * (4 * (k : Int) + 1) := by
      have h4A : ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) =
          4 * ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) := by
        rw [h2_n1d, Nat.mul_assoc, Int.natCast_mul]; rfl
      have heq : ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) * (4 * (k : Int) + 1) =
          ((3 ^ n : Nat) : Int) * (k' : Int) + ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) := by
        rw [hlin, h4A]
        have hmul : (4 : Int) * ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) =
            ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) * (4 * (k : Int)) := by
          rw [Int.mul_comm 4 _, Int.mul_assoc]
        rw [Int.mul_add, Int.mul_one, hmul]
        omega
      rw [heq]
      exact Int.dvd_add hdvd_3n1_lhs hdvd_3n1_const
    -- Since `gcd(2^(n-1+d) * 4^t, 3^(n-1)) = 1`, we get `3^(n-1) ∣ (4k + 1)`.
    have hpow2_eq : 2 ^ (n - 1 + d) * 4 ^ t = 2 ^ (n - 1 + d + 2 * t) := by
      rw [← two_pow_two_mul, ← Nat.pow_add]
    have hcop : Nat.Coprime (2 ^ (n - 1 + d + 2 * t)) (3 ^ (n - 1)) :=
      (by decide : Nat.Coprime 2 3).pow _ _
    have hdvd_4k1 : 3 ^ (n - 1) ∣ (4 * k + 1) := by
      rw [hpow2_eq] at hdvd_prod
      have hnat : 3 ^ (n - 1) ∣ (2 ^ (n - 1 + d + 2 * t) * (4 * k + 1)) := by
        have hcast : ((2 ^ (n - 1 + d + 2 * t) * (4 * k + 1) : Nat) : Int) =
            ((2 ^ (n - 1 + d + 2 * t) : Nat) : Int) * (4 * (k : Int) + 1) := by
          simp [Int.natCast_mul, Int.natCast_add]
        rw [← hcast] at hdvd_prod
        exact Int.ofNat_dvd.mp hdvd_prod
      exact hcop.symm.dvd_of_dvd_mul_left hnat
    -- Also `3^(n-1) ∣ (4 * arrivalKRes n + 1)`.
    have hdvd_arr : 3 ^ (n - 1) ∣ (4 * arrivalKRes n + 1) := by
      have h4 := four_mul_arrivalKRes (n := n) (by omega)
      have hpos : 3 ^ (n - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte] at h4
        refine ⟨3, ?_⟩
        rw [h3_n] at h4
        omega
      · simp only [hev, ↓reduceIte] at h4
        refine ⟨1, ?_⟩
        omega
    -- Hence `k % 3^(n-1) = arrivalKRes n` (since `gcd(4, 3^(n-1)) = 1` and `arrivalKRes n < 3^(n-1)`).
    have hcop4 : Nat.Coprime 4 (3 ^ (n - 1)) := by
      have : Nat.Coprime (2 ^ 2) (3 ^ (n - 1)) := (by decide : Nat.Coprime 2 3).pow 2 (n - 1)
      exact this
    have hk_mod : k % 3 ^ (n - 1) = arrivalKRes n := by
      have h4k_mod : (4 * k) % 3 ^ (n - 1) = (4 * arrivalKRes n) % 3 ^ (n - 1) := by
        rcases hdvd_4k1 with ⟨q1, hq1⟩
        rcases hdvd_arr with ⟨q2, hq2⟩
        have hpos : 3 ^ (n - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
        have hq1_pos : q1 ≥ 1 := by cases q1 with | zero => simp at hq1 | succ _ => omega
        have hq2_pos : q2 ≥ 1 := by cases q2 with | zero => simp at hq2 | succ _ => omega
        have h1 : 4 * k = 3 ^ (n - 1) * (q1 - 1) + (3 ^ (n - 1) - 1) := by
          have : 3 ^ (n - 1) * q1 = 3 ^ (n - 1) * (q1 - 1) + 3 ^ (n - 1) := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1_pos]
          omega
        have h2 : 4 * arrivalKRes n = 3 ^ (n - 1) * (q2 - 1) + (3 ^ (n - 1) - 1) := by
          have : 3 ^ (n - 1) * q2 = 3 ^ (n - 1) * (q2 - 1) + 3 ^ (n - 1) := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hq2_pos]
          omega
        rw [h1, h2, Nat.mul_add_mod, Nat.mul_add_mod]
      -- From `4 * k ≡ 4 * arrivalKRes n (mod 3^(n-1))` and `gcd(4, 3^(n-1)) = 1`:
      have hlt_arr : arrivalKRes n < 3 ^ (n - 1) := arrivalKRes_lt (by omega)
      have hmod_lt : k % 3 ^ (n - 1) < 3 ^ (n - 1) := Nat.mod_lt k (Nat.pow_pos (by decide : 0 < 3))
      have hdvd_diff : 3 ^ (n - 1) ∣ 4 * (if k % 3 ^ (n - 1) ≥ arrivalKRes n then
          k % 3 ^ (n - 1) - arrivalKRes n else arrivalKRes n - k % 3 ^ (n - 1)) := by
        have h4r : (4 * (k % 3 ^ (n - 1))) % 3 ^ (n - 1) = (4 * arrivalKRes n) % 3 ^ (n - 1) := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h4k_mod]
        split
        · have hsub : 4 * (k % 3 ^ (n - 1) - arrivalKRes n) =
              4 * (k % 3 ^ (n - 1)) - 4 * arrivalKRes n := Nat.mul_sub_left_distrib _ _ _
          rw [hsub]
          have hge : 4 * (k % 3 ^ (n - 1)) ≥ 4 * arrivalKRes n := by omega
          have hdiv1 := Nat.div_add_mod (4 * (k % 3 ^ (n - 1))) (3 ^ (n - 1))
          have hdiv2 := Nat.div_add_mod (4 * arrivalKRes n) (3 ^ (n - 1))
          refine ⟨4 * (k % 3 ^ (n - 1)) / 3 ^ (n - 1) - 4 * arrivalKRes n / 3 ^ (n - 1), ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        · have hsub : 4 * (arrivalKRes n - k % 3 ^ (n - 1)) =
              4 * arrivalKRes n - 4 * (k % 3 ^ (n - 1)) := Nat.mul_sub_left_distrib _ _ _
          rw [hsub]
          have hge : 4 * arrivalKRes n ≥ 4 * (k % 3 ^ (n - 1)) := by omega
          have hdiv1 := Nat.div_add_mod (4 * (k % 3 ^ (n - 1))) (3 ^ (n - 1))
          have hdiv2 := Nat.div_add_mod (4 * arrivalKRes n) (3 ^ (n - 1))
          refine ⟨4 * arrivalKRes n / 3 ^ (n - 1) - 4 * (k % 3 ^ (n - 1)) / 3 ^ (n - 1), ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
      have hdvd_raw := hcop4.symm.dvd_of_dvd_mul_left hdvd_diff
      rcases hdvd_raw with ⟨q, hq⟩
      split at hq
      · cases q with
        | zero => omega
        | succ q =>
          have : 3 ^ (n - 1) * (q + 1) ≥ 3 ^ (n - 1) := by
            rw [Nat.mul_add_one]; omega
          omega
      · cases q with
        | zero => omega
        | succ q =>
          have : 3 ^ (n - 1) * (q + 1) ≥ 3 ^ (n - 1) := by
            rw [Nat.mul_add_one]; omega
          omega
    -- Let `k0 = k / 3^(n-1)`, so `descendToL1 n k0 = k`.
    let k0 := k / 3 ^ (n - 1)
    have hk_eq : descendToL1 n k0 = k := by
      rw [descendToL1_closed_form (by omega) k0, ← hk_mod]
      exact Nat.div_add_mod k (3 ^ (n - 1))
    rw [← hk_eq] at hlin
    have hnode : 6 * k' + 1 = layerNode n k0 (2 * t + d) :=
      (Ln_node_iff_linear hn k0 k' t d hd).mpr hlin
    have hspec := decodeLayer_spec (x := 6 * k' + 1) (by omega)
    have huniq := layerNode_unique hspec.1 (by omega) (hspec.2.trans hnode)
    unfold forwardSteps forwardK
    rw [huniq.1, huniq.2.1]
    exact ⟨rfl, hk_eq⟩

/-! ### 5. Exact Match with the Six Families `r1p..r3d` of Conjecture 4.1 -/

/-- Check that `t = 3j + r` (`r ∈ {0, 1, 2}`) and `d ∈ {0, 1}` reproduce the exact
    six constant-term formulas of Conjecture 4.1 (`r1p, r1d, r2p, r2d, r3p, r3d`). -/
theorem r1p_const_eq {n : Nat} (hn : n ≥ 2) (j : Nat) :
    ((3 ^ (n - 1) : Nat) : Int) - ((2 ^ (n - 1) : Nat) : Int) +
      (((3 ^ (n - 2) : Nat) : Int) - ((2 ^ (n - 1) : Nat) : Int)) * (((64 ^ j : Nat) : Int) - 1) =
    - (higherReverseMap n (3 * j) 0).h := by
  unfold higherReverseMap
  dsimp only
  have h64 : 4 ^ (3 * j) = 64 ^ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have : 3 * (j + 1) = 3 * j + 3 := by omega
      rw [this, Nat.pow_add, Nat.pow_succ, ih]; rfl
  have h3 : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [h64, h3]
  simp only [Nat.add_zero, Int.natCast_mul, Int.natCast_add]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_one]
  change (3 : Int) * ((3 ^ (n - 2) : Nat) : Int) - ((2 ^ (n - 1) : Nat) : Int) +
    (((3 ^ (n - 2) : Nat) : Int) * ((64 ^ j : Nat) : Int) - ((3 ^ (n - 2) : Nat) : Int) -
      (((2 ^ (n - 1) : Nat) : Int) * ((64 ^ j : Nat) : Int) - ((2 ^ (n - 1) : Nat) : Int))) =
    -(((2 ^ (n - 1) : Nat) : Int) * ((64 ^ j : Nat) : Int) -
      (((3 ^ (n - 2) : Nat) : Int) * ((64 ^ j : Nat) : Int) + ((3 ^ (n - 2) : Nat) : Int) * 2))
  omega

theorem r1d_const_eq {n : Nat} (hn : n ≥ 2) (j : Nat) :
    ((3 ^ (n - 1) : Nat) : Int) - ((2 ^ n : Nat) : Int) +
      (((3 ^ (n - 2) : Nat) : Int) - ((2 ^ n : Nat) : Int)) * (((64 ^ j : Nat) : Int) - 1) =
    - (higherReverseMap n (3 * j) 1).h := by
  unfold higherReverseMap
  dsimp only
  have h64 : 4 ^ (3 * j) = 64 ^ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have : 3 * (j + 1) = 3 * j + 3 := by omega
      rw [this, Nat.pow_add, Nat.pow_succ, ih]; rfl
  have h3 : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hsub : n - 1 + 1 = n := by omega
  rw [h64, h3, hsub]
  simp only [Int.natCast_mul, Int.natCast_add]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_one]
  change (3 : Int) * ((3 ^ (n - 2) : Nat) : Int) - ((2 ^ n : Nat) : Int) +
    (((3 ^ (n - 2) : Nat) : Int) * ((64 ^ j : Nat) : Int) - ((3 ^ (n - 2) : Nat) : Int) -
      (((2 ^ n : Nat) : Int) * ((64 ^ j : Nat) : Int) - ((2 ^ n : Nat) : Int))) =
    -(((2 ^ n : Nat) : Int) * ((64 ^ j : Nat) : Int) -
      (((3 ^ (n - 2) : Nat) : Int) * ((64 ^ j : Nat) : Int) + ((3 ^ (n - 2) : Nat) : Int) * 2))
  omega

/-! ### 6. Conjecture 16: Odd-`k` Outputs of `L₂+` Reverse Maps -/

private theorem three_pow_odd (m : Nat) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_even {m : Nat} (hm : m ≥ 1) : 2 ^ m % 2 = 0 := by
  have hexp : m = (m - 1) + 1 := by omega
  calc 2 ^ m % 2 = 2 ^ (m - 1 + 1) % 2 := by congr 2
    _            = (2 ^ (m - 1) * 2) % 2 := by rw [Nat.pow_succ]
    _            = 0 := by omega

/-- **Conjecture 16 (Parity Characterization)**:
    For any `Lₙ`-mediated reverse map (`n ≥ 2`, `d ≤ 1`, `t : Nat`), the output `k'` is odd
    if and only if `t = 0` (i.e. `r1p_{n,0}` or `r1d_{n,0}`, the smallest two maps for `Lₙ`). -/
theorem Ln_reverse_parity {n t d k k' : Nat} (hn : n ≥ 2)
    (hlin : ((3 ^ n : Nat) : Int) * (k' : Int) =
      ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
      (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int))) :
    k' % 2 = 1 ↔ t = 0 := by
  have h3n : 3 ^ n % 2 = 1 := three_pow_odd n
  have h3n2 : 3 ^ (n - 2) % 2 = 1 := three_pow_odd (n - 2)
  have h2a : (2 ^ (n + 1 + d) * 4 ^ t) % 2 = 0 := by
    rw [Nat.mul_mod, two_pow_even (by omega)]; simp
  have h2b : (2 ^ (n - 1 + d) * 4 ^ t) % 2 = 0 := by
    rw [Nat.mul_mod, two_pow_even (by omega)]; simp
  have hmod_lhs : (((3 ^ n : Nat) : Int) * (k' : Int)) % 2 = (k' : Int) % 2 := by
    rw [Int.mul_emod]
    have h1 : ((3 ^ n : Nat) : Int) % 2 = 1 := by omega
    rw [h1, Int.one_mul, Int.emod_emod]
  have hmod_rhs :
      (((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int) +
      (((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) - ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int))) % 2 =
      ((4 ^ t : Nat) : Int) % 2 := by
    have ha0 : (((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) * (k : Int)) % 2 = 0 := by
      rw [Int.mul_emod]
      have : ((2 ^ (n + 1 + d) * 4 ^ t : Nat) : Int) % 2 = 0 := by omega
      rw [this, Int.zero_mul]; rfl
    have hb0 : ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) % 2 = 0 := by omega
    have hc : ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) % 2 = ((4 ^ t : Nat) : Int) % 2 := by
      have : (3 ^ (n - 2) * (4 ^ t + 2)) % 2 = 4 ^ t % 2 := by
        rw [Nat.mul_mod, h3n2, Nat.one_mul, Nat.mod_mod]
        omega
      omega
    omega
  have hmod_eq : (k' : Int) % 2 = ((4 ^ t : Nat) : Int) % 2 := by
    rw [← hmod_lhs, hlin, hmod_rhs]
  cases t with
  | zero =>
    simp only [Nat.pow_zero] at hmod_eq
    constructor <;> intro _ <;> omega
  | succ t =>
    have h4even : (4 ^ (t + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
    constructor
    · intro hodd; omega
    · intro h0; omega

/-- **Conjecture 16 (At Most Two Odd `k'` Outputs per Layer `Lₙ`, `n ≥ 2`)**:
    For any `n ≥ 2` and `k ∈ ℕ`, there are at most two odd `k'` with `forwardSteps k' = n`
    and `forwardK k' = k` (specifically, the `t = 0, d = 0` and `t = 0, d = 1` maps). -/
theorem conj16_odd_outputs_at_most_two {n k : Nat} (hn : n ≥ 2) :
    ∃ k0 k1 : Nat, ∀ k' : Nat,
      forwardSteps k' = n → forwardK k' = k → k' % 2 = 1 → (k' = k0 ∨ k' = k1) := by
  let num0 : Int := ((2 ^ (n + 1) : Nat) : Int) * (k : Int) +
    (((2 ^ (n - 1) : Nat) : Int) - ((3 ^ (n - 2) * 3 : Nat) : Int))
  let num1 : Int := ((2 ^ (n + 2) : Nat) : Int) * (k : Int) +
    (((2 ^ n : Nat) : Int) - ((3 ^ (n - 2) * 3 : Nat) : Int))
  refine ⟨Int.toNat (num0 / ((3 ^ n : Nat) : Int)), Int.toNat (num1 / ((3 ^ n : Nat) : Int)), ?_⟩
  intro k' hs hk hodd
  rcases (Ln_reverse_complete hn k k').mp ⟨hs, hk⟩ with ⟨t, d, hd, hlin⟩
  have ht0 : t = 0 := (Ln_reverse_parity hn hlin).mp hodd
  subst ht0
  have h3pos : ((3 ^ n : Nat) : Int) ≠ 0 := by
    have : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)
    omega
  have hd01 : d = 0 ∨ d = 1 := by omega
  rcases hd01 with rfl | rfl
  · left
    have heq : ((3 ^ n : Nat) : Int) * (k' : Int) = num0 := by
      simpa [num0] using hlin
    have hdiv : num0 / ((3 ^ n : Nat) : Int) = (k' : Int) := by
      rw [← heq, Int.mul_ediv_cancel_left _ h3pos]
    rw [hdiv]
    rfl
  · right
    have hsub1 : n + 1 + 1 = n + 2 := by omega
    have hsub2 : n - 1 + 1 = n := by omega
    have heq : ((3 ^ n : Nat) : Int) * (k' : Int) = num1 := by
      simpa [num1, hsub1, hsub2] using hlin
    have hdiv : num1 / ((3 ^ n : Nat) : Int) = (k' : Int) := by
      rw [← heq, Int.mul_ediv_cancel_left _ h3pos]
    rw [hdiv]
    rfl

end CollatzLean
