import CollatzLean.Basic

/-!
# CollatzLean.Layers

Formalization of **Definition 2.2 (Layers `Lₙ(k)`)** and the single-step descent
of **Proposition 2.3(b)** (`L_{n+1}(k) → L_n(k')` index relation) from
`paper/layer_induced_collatz.tex`.

## Closed Form of the Layer Recurrence
The layer recurrence:
  `m₁ = 8`, `r₁ = 1`, `m_{n+1} = 2 mₙ`, `r_{n+1} ≡ 3⁻¹ (2 rₙ - 1) (mod m_{n+1})`
has the exact closed form (for all `n ≥ 1`):
- `mₙ = 2^(n + 2)`
- `rₙ = 2^n - 1` if `n` is odd (`1, 7, 31, 127, ...`)
- `rₙ = 3 * 2^n - 1` if `n` is even (`11, 47, 191, ...`)

From this closed form, single-step descent (`k' = 3k + 2` for `n + 1` even,
`k' = 3k` for `n + 1` odd) and preservation of duality follow directly.
-/

namespace CollatzLean

/-- Layer modulus `mₙ = 2^(n + 2)` (so `m₁ = 8, m₂ = 16, m₃ = 32, ...`). -/
def layerMod (n : Nat) : Nat :=
  2 ^ (n + 2)

/-- Layer principal residue `rₙ` (for `n ≥ 1`):
    `2^n - 1` if `n` is odd, `3 * 2^n - 1` if `n` is even. -/
def layerRes (n : Nat) : Nat :=
  if n % 2 = 1 then 2 ^ n - 1 else 3 * 2 ^ n - 1

/-- Principal node `Lₙ(k)₀ = mₙ * k + rₙ`. -/
def layerPrincipal (n k : Nat) : Nat :=
  layerMod n * k + layerRes n

/-- Dual node `Lₙ(k)₁ = 2 * Lₙ(k)₀ + 1`. -/
def layerDual (n k : Nat) : Nat :=
  2 * layerPrincipal n k + 1

/-- General node `Lₙ(k)ᵢ`: `a₀ = principal`, `a₁ = dual`, `a_{i+2} = f₄(aᵢ)`. -/
def layerNode (n k : Nat) : Nat → Nat
  | 0 => layerPrincipal n k
  | 1 => layerDual n k
  | i + 2 => f4 (layerNode n k i)

/-- The descending `k`-index from Conjecture 14: `L_{n+1}(k) → Lₙ(nextLayerK n k)`. -/
def nextLayerK (n k : Nat) : Nat :=
  if n % 2 = 1 then 3 * k + 2 else 3 * k

-- Sanity checks on the first four layers: `8k+1, 16k+11, 32k+7, 64k+47`.
example : layerRes 1 = 1 ∧ layerMod 1 = 8 := by decide
example : layerRes 2 = 11 ∧ layerMod 2 = 16 := by decide
example : layerRes 3 = 7 ∧ layerMod 3 = 32 := by decide
example : layerRes 4 = 47 ∧ layerMod 4 = 64 := by decide

/-- For all `n ≥ 1`, `layerRes n < layerMod n`. -/
theorem layerRes_lt_mod {n : Nat} (hn : n ≥ 1) : layerRes n < layerMod n := by
  unfold layerRes layerMod
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
    calc 2 ^ (n + 2) = 2 ^ n * 2 ^ 2 := Nat.pow_add 2 n 2
      _              = 4 * 2 ^ n     := Nat.mul_comm _ _
  have hpos : 2 ^ n ≥ 2 := by
    calc 2 = 2 ^ 1 := by rfl
      _    ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  split <;> omega

/-- For all `n ≥ 1`, `layerRes n` is odd. -/
theorem layerRes_odd {n : Nat} (hn : n ≥ 1) : layerRes n % 2 = 1 := by
  unfold layerRes
  have heven : 2 ^ n % 2 = 0 := by
    have hsub : n - 1 + 1 = n := by omega
    rw [← hsub, Nat.pow_succ]
    omega
  have hpos : 2 ^ n ≥ 2 := by
    calc 2 = 2 ^ 1 := by rfl
      _    ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  split <;> omega

/-- Every principal node `Lₙ(k)₀` (`n ≥ 1`) is odd. -/
theorem layerPrincipal_odd {n : Nat} (hn : n ≥ 1) (k : Nat) :
    layerPrincipal n k % 2 = 1 := by
  unfold layerPrincipal layerMod
  have hm_even : 2 ^ (n + 2) % 2 = 0 := by
    rw [Nat.pow_succ]
    omega
  have hr_odd : layerRes n % 2 = 1 := layerRes_odd hn
  have hmul_even : (2 ^ (n + 2) * k) % 2 = 0 := by
    rw [Nat.mul_mod, hm_even]
    simp
  omega

/-- Key algebraic identity for principal descent:
    `3 * L_{n+1}(k)₀ + 1 = 2 * Lₙ(nextLayerK n k)₀` for all `n ≥ 1`. -/
theorem layerPrincipal_three_mul_add_one {n : Nat} (hn : n ≥ 1) (k : Nat) :
    3 * layerPrincipal (n + 1) k + 1 = 2 * layerPrincipal n (nextLayerK n k) := by
  unfold layerPrincipal layerMod layerRes nextLayerK
  have hpos : 2 ^ n ≥ 2 := by
    calc 2 = 2 ^ 1 := by rfl
      _    ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have h2np1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2np2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_succ, h2np1]; omega
  have h2np3 : 2 ^ (n + 1 + 2) = 8 * 2 ^ n := by
    have : n + 1 + 2 = n + 2 + 1 := by omega
    rw [this, Nat.pow_succ, h2np2]
    omega
  -- Split on the parity of `n`.
  by_cases hpar : n % 2 = 1
  · have hpar_next : ¬ ((n + 1) % 2 = 1) := by omega
    simp only [hpar, hpar_next, ↓reduceIte, h2np3, h2np2, h2np1]
    -- `3 * (8 * 2^n * k + (3 * (2 * 2^n) - 1)) + 1 = 2 * (4 * 2^n * (3 * k + 2) + (2^n - 1))`
    have hmul1 : 8 * 2 ^ n * k = 8 * (2 ^ n * k) := Nat.mul_assoc 8 (2 ^ n) k
    have hmul2 : 4 * 2 ^ n * (3 * k + 2) = 12 * (2 ^ n * k) + 8 * 2 ^ n := by
      rw [Nat.mul_add, Nat.mul_assoc 4 (2 ^ n) (3 * k)]
      have e1 : 2 ^ n * (3 * k) = 3 * (2 ^ n * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ n) 3, Nat.mul_assoc]
      rw [e1]
      omega
    rw [hmul1, hmul2]
    omega
  · have hpar_next : (n + 1) % 2 = 1 := by omega
    simp only [hpar, hpar_next, ↓reduceIte, h2np3, h2np2, h2np1]
    -- `3 * (8 * 2^n * k + (2 * 2^n - 1)) + 1 = 2 * (4 * 2^n * (3 * k) + (3 * 2^n - 1))`
    have hmul1 : 8 * 2 ^ n * k = 8 * (2 ^ n * k) := Nat.mul_assoc 8 (2 ^ n) k
    have hmul2 : 4 * 2 ^ n * (3 * k) = 12 * (2 ^ n * k) := by
      rw [Nat.mul_assoc 4 (2 ^ n) (3 * k)]
      have e1 : 2 ^ n * (3 * k) = 3 * (2 ^ n * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ n) 3, Nat.mul_assoc]
      rw [e1]
      omega
    rw [hmul1, hmul2]
    omega

/-- **Proposition 2.3(b) (Principal Descent)**:
    For all `n ≥ 1` and `k ∈ ℕ`, `C(L_{n+1}(k)₀) = Lₙ(nextLayerK n k)₀`. -/
theorem layer_step_principal {n : Nat} (hn : n ≥ 1) (k : Nat) :
    collatzOdd (layerPrincipal (n + 1) k) = layerPrincipal n (nextLayerK n k) := by
  unfold collatzOdd
  rw [layerPrincipal_three_mul_add_one hn k, oddPart_two_mul]
  exact oddPart_of_odd (layerPrincipal_odd hn (nextLayerK n k))

/-- **Proposition 2.3(b) (Dual Descent)**:
    For all `n ≥ 1` and `k ∈ ℕ`, `C(L_{n+1}(k)₁) = Lₙ(nextLayerK n k)₁`. -/
theorem layer_step_dual {n : Nat} (hn : n ≥ 1) (k : Nat) :
    collatzOdd (layerDual (n + 1) k) = layerDual n (nextLayerK n k) := by
  unfold collatzOdd layerDual
  have h1 := layerPrincipal_three_mul_add_one hn k
  have h2 : 3 * (2 * layerPrincipal (n + 1) k + 1) + 1 =
      2 * (2 * layerPrincipal n (nextLayerK n k) + 1) := by omega
  rw [h2, oddPart_two_mul]
  exact oddPart_of_odd (by omega)

/-- **Proposition 2.3(b) (Preservation of Duality)**:
    For all `n ≥ 1` and `k ∈ ℕ`, `C(L_{n+1}(k)₁) = 2 * C(L_{n+1}(k)₀) + 1`. -/
theorem layer_step_preserves_duality {n : Nat} (hn : n ≥ 1) (k : Nat) :
    collatzOdd (layerDual (n + 1) k) = 2 * collatzOdd (layerPrincipal (n + 1) k) + 1 := by
  rw [layer_step_dual hn k, layer_step_principal hn k]
  rfl

/-- Every `f₄`-generated node `L_{n+1}(k)_{i+2}` has the same 1-step Collatz image
    as `L_{n+1}(k)ᵢ`, so the entire layer `L_{n+1}(k)` descends into `Lₙ(nextLayerK n k)`. -/
theorem layer_step_node_f4 (n k i : Nat) :
    collatzOdd (layerNode n k (i + 2)) = collatzOdd (layerNode n k i) :=
  collatzOdd_f4 (layerNode n k i)

end CollatzLean
