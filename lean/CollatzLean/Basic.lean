/-!
# CollatzLean.Basic

Foundational definitions for the odd Collatz map and the layer-induced reduction,
formalizing **Lemma 2.1** (elementary coalescences) from `paper/layer_induced_collatz.tex`.

## Lean 4 Reading Guide (for newcomers)
- `def` introduces a computable function or value.
- `theorem` states a mathematical claim followed by `:= by ...` (a tactic proof).
- `omega` automatically solves linear arithmetic over `Nat` and `Int`.
- `rw [h]` rewrites the goal using an equation `h` (use `← h` to rewrite right-to-left).
- `simp [f]` simplifies the goal using definitions and lemmas.
- `calc` writes a readable step-by-step chain of equalities/inequalities.
-/

namespace CollatzLean

/-- Strip all factors of 2 from a natural number `n` (returning `0` for `n = 0`).
    For any `n > 0`, `oddPart n` is the unique odd integer `m` with `n = 2^v * m`. -/
def oddPart (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then
    oddPart (n / 2)
  else
    n
termination_by n
decreasing_by
  -- Lean requires a proof that recursive calls strictly decrease `n`.
  omega

/-- If `n` is odd (`n % 2 = 1`), stripping factors of 2 leaves `n` unchanged. -/
theorem oddPart_of_odd {n : Nat} (h : n % 2 = 1) : oddPart n = n := by
  unfold oddPart
  -- The `if` condition `n > 0 ∧ n % 2 = 0` is false because `n % 2 = 1`.
  split
  · omega
  · rfl

/-- Stripping factors of 2 from `2 * n` gives the same result as from `n`. -/
theorem oddPart_two_mul (n : Nat) : oddPart (2 * n) = oddPart n := by
  cases n with
  | zero =>
    -- When `n = 0`, both sides are `oddPart 0`.
    rfl
  | succ k =>
    -- When `n = k + 1 > 0`, `2 * (k + 1)` is positive and even, so `oddPart` divides by 2.
    rw [oddPart]
    split
    · have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
      rw [hdiv]
    · omega

/-- Stripping factors of 2 from `4 * n` gives the same result as from `n`. -/
theorem oddPart_four_mul (n : Nat) : oddPart (4 * n) = oddPart n := by
  calc
    oddPart (4 * n) = oddPart (2 * (2 * n)) := by congr 1; omega
    _               = oddPart (2 * n)       := oddPart_two_mul (2 * n)
    _               = oddPart n             := oddPart_two_mul n

/-- The odd Collatz map: `C(x) = (3x + 1) / 2^{ν₂(3x + 1)}`. -/
def collatzOdd (x : Nat) : Nat :=
  oddPart (3 * x + 1)

/-- The `f₄` generator: `f₄(x) = 4x + 1`. -/
def f4 (x : Nat) : Nat :=
  4 * x + 1

/-- **Lemma 2.1(a)**: `C(4x + 1) = C(x)` for all `x ∈ ℕ`. -/
theorem collatzOdd_f4 (x : Nat) : collatzOdd (f4 x) = collatzOdd x := by
  unfold collatzOdd f4
  -- Observe `3 * (4 * x + 1) + 1 = 4 * (3 * x + 1)`.
  have h : 3 * (4 * x + 1) + 1 = 4 * (3 * x + 1) := by omega
  rw [h]
  exact oddPart_four_mul (3 * x + 1)

/-- One odd step from the principal `L₁(k)` node `8k + 1` lands at `6k + 1`. -/
theorem collatzOdd_8k1 (k : Nat) : collatzOdd (8 * k + 1) = 6 * k + 1 := by
  unfold collatzOdd
  have h1 : 3 * (8 * k + 1) + 1 = 4 * (6 * k + 1) := by omega
  rw [h1, oddPart_four_mul]
  exact oddPart_of_odd (by omega)

/-- One odd step from the dual `L₁(k)` node `16k + 3` lands at `f₄(6k + 1) = 24k + 5`. -/
theorem collatzOdd_16k3 (k : Nat) : collatzOdd (16 * k + 3) = f4 (6 * k + 1) := by
  unfold collatzOdd f4
  have h1 : 3 * (16 * k + 3) + 1 = 2 * (4 * (6 * k + 1) + 1) := by omega
  rw [h1, oddPart_two_mul]
  exact oddPart_of_odd (by omega)

/-- **Lemma 2.1(b)**: Principal and dual nodes of `L₁(k)` coalesce in 2 odd steps:
    `C²(16k + 3) = C²(8k + 1)` for all `k ∈ ℕ`. -/
theorem collatzOdd_coalesce_8k1 (k : Nat) :
    collatzOdd (collatzOdd (16 * k + 3)) = collatzOdd (collatzOdd (8 * k + 1)) := by
  rw [collatzOdd_16k3, collatzOdd_8k1]
  exact collatzOdd_f4 (6 * k + 1)

end CollatzLean
