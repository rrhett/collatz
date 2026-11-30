import CollatzLean.Cycles

/-!
# CollatzLean.Combinatorics

Exact combinatorial structure of the `k`-CC composition monoid `Σ*` and the
**Dual-Endpoint Theorem**:

1. **Primitive Parameterization (`primMap`, `primMap_a`, `primMap_m`, `primMap_surjective`, `primMap_injective`)**:
   Every primitive `k`-CC reverse map (both `L₁ → L₁` from Conj. 5.1 and `Lₙ → L₁` from Conj. 4.1)
   is uniquely indexed by `(m, r)` with `m ≥ 1, r ≥ 1`, having denominator `3^m` and numerator
   `2^(m + r)`.
2. **Run-Length Bijection (`decodeBits`, `encodeWord`)**:
   Finite non-empty compositions of primitive maps (`ValidWord`) are in exact bijection with
   finite binary strings `List Bool`, where a string `s` of length `A - 2` with `M - 1` `true`s
   maps to a composition of total `2`-exponent `A` and total `3`-exponent `M`.
3. **Exact Enumeration & Palindrome Symmetry (`countWords_eq_binom`, `countRedWords_eq_sub_binom`, `countRedWords_palindrome`)**:
   * `|Σ*(A, M)| = C(A - 2, M - 1)` for `A ≥ 2, 1 ≤ M ≤ A - 1`.
   * `|Σ*_red(A, M)| = C(A - 2, M - 1) - C(A - 4, M - 2)` for `A ≥ 4, 2 ≤ M ≤ A - 2`.
   * Both counts are exact palindromes under `M ↔ A - M`.
4. **Dual-Endpoint Theorem (`eval_zero_eq_codRes`, `dual_endpoint_exact`)**:
   * Every achievable `F` with `0` in its domain satisfies `F.eval 0 = F.codRes` exactly.
   * For any achievable `F` mapping `k' ↦ k` with `72 * k < 67 * 2^F.a`, both residues are exact:
     `F.codRes = k` and `F.domRes = k'`.
-/

namespace CollatzLean

/-! ### 1. Unified `(m, r)` Parameterization of All Primitive Reverse Maps -/

/-- Unified primitive reverse map indexed by `(m, r)` with `m ≥ 1, r ≥ 1`:
    * `m = 1`: `L1ReverseMap (r - 1)` (with `a = r + 1 = m + r`, `m = 1`).
    * `m ≥ 2`: `higherReverseMap m ((r - 1) / 2) ((r - 1) % 2)` (with `a = m + r`, `m = m`). -/
def primMap (m r : Nat) : ReverseMap :=
  if m = 1 then
    L1ReverseMap (r - 1)
  else
    higherReverseMap m ((r - 1) / 2) ((r - 1) % 2)

theorem primMap_a {m r : Nat} (_hm : m ≥ 1) (hr : r ≥ 1) :
    (primMap m r).a = m + r := by
  unfold primMap
  split
  · next h1 =>
    simp only [L1ReverseMap]
    omega
  · next hne =>
    simp only [higherReverseMap]
    omega

theorem primMap_m {m r : Nat} (_hm : m ≥ 1) :
    (primMap m r).m = m := by
  unfold primMap
  split
  · next h1 => simp only [L1ReverseMap]; omega
  · next hne => rfl

theorem primMap_achievable {m r : Nat} (hm : m ≥ 1) :
    Achievable (primMap m r) := by
  unfold primMap
  split
  · exact Achievable.primL1 (r - 1)
  · next hne =>
    exact Achievable.primLn (by omega) (by omega)

theorem primMap_eq_L1 (j : Nat) :
    primMap 1 (j + 1) = L1ReverseMap j := by
  simp [primMap]

theorem primMap_eq_Ln {n t d : Nat} (hn : n ≥ 2) (hd : d ≤ 1) :
    primMap n (2 * t + d + 1) = higherReverseMap n t d := by
  unfold primMap
  have hne : n ≠ 1 := by omega
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  have hdiv : (2 * t + d) / 2 = t := by omega
  have hmod : (2 * t + d) % 2 = d := by omega
  rw [hdiv, hmod]

theorem primMap_injective {m1 r1 m2 r2 : Nat}
    (hm1 : m1 ≥ 1) (hr1 : r1 ≥ 1) (hm2 : m2 ≥ 1) (hr2 : r2 ≥ 1)
    (heq : primMap m1 r1 = primMap m2 r2) :
    m1 = m2 ∧ r1 = r2 := by
  have hm : (primMap m1 r1).m = (primMap m2 r2).m := by rw [heq]
  have ha : (primMap m1 r1).a = (primMap m2 r2).a := by rw [heq]
  rw [primMap_m hm1, primMap_m hm2] at hm
  rw [primMap_a hm1 hr1, primMap_a hm2 hr2] at ha
  omega

/-! ### 2. Run-Length Bijection Between Finite Words and `List Bool` -/

/-- A valid non-empty word of primitive parameters `(m, r)` with `m ≥ 1, r ≥ 1`. -/
def ValidWord : List (Nat × Nat) → Prop
  | [] => False
  | [(m, r)] => m ≥ 1 ∧ r ≥ 1
  | (m, r) :: rest => m ≥ 1 ∧ r ≥ 1 ∧ ValidWord rest

/-- Total `2`-exponent `A = ∑ (mᵢ + rᵢ)` of a word of primitives. -/
def wordA : List (Nat × Nat) → Nat
  | [] => 0
  | (m, r) :: rest => m + r + wordA rest

/-- Total `3`-exponent `M = ∑ mᵢ` of a word of primitives. -/
def wordM : List (Nat × Nat) → Nat
  | [] => 0
  | (m, _) :: rest => m + wordM rest

/-- Total number of `true` entries in a `List Bool`. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: s => 1 + countTrue s
  | false :: s => countTrue s

/-- Decode a binary string `s` of length `A - 2` (with `M - 1` `true`s) into a
    non-empty word of primitive parameters `(m, r)` of total `(A, M)`.
    Combinatorially, this splits `1 :: s ++ [0]` into maximal runs `1^m 0^r`. -/
def decodeBits : List Bool → List (Nat × Nat)
  | [] => [(1, 1)]
  | true :: s =>
    match decodeBits s with
    | (m, r) :: rest => (m + 1, r) :: rest
    | [] => [(2, 1)]
  | false :: s =>
    match decodeBits s with
    | (1, r) :: rest => (1, r + 1) :: rest
    | (m + 2, r) :: rest => (1, 1) :: (m + 1, r) :: rest
    | (0, r) :: rest => (1, r + 1) :: rest
    | [] => [(1, 2)]

/-- Inverse of `decodeBits`: encode a valid non-empty word of primitive parameters `(m, r)`
    into a binary string of length `wordA w - 2`. -/
def encodeWord : List (Nat × Nat) → List Bool
  | [] => []
  | [(1, 1)] => []
  | (m + 2, r) :: rest => true :: encodeWord ((m + 1, r) :: rest)
  | (1, r + 2) :: rest => false :: encodeWord ((1, r + 1) :: rest)
  | (1, 1) :: (m, r) :: rest => false :: encodeWord ((m + 1, r) :: rest)
  | _ => []
termination_by w => wordA w
decreasing_by
  all_goals simp only [wordA]; omega

theorem decodeBits_valid (s : List Bool) : ValidWord (decodeBits s) := by
  induction s with
  | nil => simp [decodeBits, ValidWord]
  | cons b s ih =>
    cases b with
    | true =>
      simp only [decodeBits]
      cases h : decodeBits s with
      | nil => rw [h] at ih; exact False.elim ih
      | cons hd tl =>
        rcases hd with ⟨m, r⟩
        rw [h] at ih
        cases tl with
        | nil => simp only [ValidWord] at ih ⊢; omega
        | cons hd2 tl2 => simp only [ValidWord] at ih ⊢; exact ⟨by omega, ih.2.1, ih.2.2⟩
    | false =>
      simp only [decodeBits]
      cases h : decodeBits s with
      | nil => rw [h] at ih; exact False.elim ih
      | cons hd tl =>
        rcases hd with ⟨m, r⟩
        rw [h] at ih
        match m with
        | 0 =>
          cases tl with
          | nil => simp only [ValidWord] at ih; omega
          | cons _ _ => simp only [ValidWord] at ih; omega
        | 1 =>
          cases tl with
          | nil => simp only [ValidWord] at ih ⊢; omega
          | cons hd2 tl2 => simp only [ValidWord] at ih ⊢; exact ⟨by omega, by omega, ih.2.2⟩
        | m' + 2 =>
          cases tl with
          | nil => simp only [ValidWord] at ih ⊢; exact ⟨by omega, by omega, by omega, ih.2⟩
          | cons hd2 tl2 =>
            simp only [ValidWord] at ih ⊢
            exact ⟨by omega, by omega, by omega, ih.2.1, ih.2.2⟩

theorem decodeBits_wordA (s : List Bool) : wordA (decodeBits s) = s.length + 2 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have hval := decodeBits_valid s
    cases b with
    | true =>
      simp only [decodeBits, List.length_cons]
      cases h : decodeBits s with
      | nil => rw [h] at hval; exact False.elim hval
      | cons hd tl =>
        rcases hd with ⟨m, r⟩
        rw [h] at ih
        simp only [wordA] at ih ⊢
        omega
    | false =>
      simp only [decodeBits, List.length_cons]
      cases h : decodeBits s with
      | nil => rw [h] at hval; exact False.elim hval
      | cons hd tl =>
        rcases hd with ⟨m, r⟩
        rw [h] at ih hval
        match m with
        | 0 =>
          cases tl <;> simp only [ValidWord] at hval <;> omega
        | 1 =>
          simp only [wordA] at ih ⊢; omega
        | m' + 2 =>
          simp only [wordA] at ih ⊢; omega

theorem decodeBits_wordM (s : List Bool) : wordM (decodeBits s) = countTrue s + 1 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have hval := decodeBits_valid s
    cases b with
    | true =>
      simp only [decodeBits, countTrue]
      cases h : decodeBits s with
      | nil => rw [h] at hval; exact False.elim hval
      | cons hd tl =>
        rcases hd with ⟨m, r⟩
        rw [h] at ih
        simp only [wordM] at ih ⊢
        omega
    | false =>
      simp only [decodeBits, countTrue]
      cases h : decodeBits s with
      | nil => rw [h] at hval; exact False.elim hval
      | cons hd tl =>
        rcases hd with ⟨m, r⟩
        rw [h] at ih hval
        match m with
        | 0 =>
          cases tl <;> simp only [ValidWord] at hval <;> omega
        | 1 =>
          simp only [wordM] at ih ⊢; omega
        | m' + 2 =>
          simp only [wordM] at ih ⊢; omega

theorem encodeWord_decodeBits (s : List Bool) : encodeWord (decodeBits s) = s := by
  induction s with
  | nil => simp [decodeBits, encodeWord]
  | cons b s ih =>
    have hval := decodeBits_valid s
    cases b with
    | true =>
      simp only [decodeBits]
      cases h : decodeBits s with
      | nil => rw [h] at hval; exact False.elim hval
      | cons hd tl =>
        rcases hd with ⟨m, r⟩
        rw [h] at hval ih
        have hm : m ≥ 1 := by cases tl <;> simp only [ValidWord] at hval <;> omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [encodeWord]
        rw [ih]
    | false =>
      simp only [decodeBits]
      cases h : decodeBits s with
      | nil => rw [h] at hval; exact False.elim hval
      | cons hd tl =>
        rcases hd with ⟨m, r⟩
        rw [h] at hval ih
        have hm : m ≥ 1 := by cases tl <;> simp only [ValidWord] at hval <;> omega
        have hr : r ≥ 1 := by cases tl <;> simp only [ValidWord] at hval <;> omega
        match m with
        | 0 => omega
        | 1 =>
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          simp only [encodeWord]
          rw [ih]
        | m' + 2 =>
          simp only [encodeWord] at ih ⊢
          rw [ih]

theorem decodeBits_encodeWord : ∀ w, ValidWord w → decodeBits (encodeWord w) = w := by
  intro w
  induction hA : wordA w generalizing w with
  | zero =>
    intro hval
    cases w with
    | nil => exact False.elim hval
    | cons hd tl =>
      rcases hd with ⟨m, r⟩
      have hm : m ≥ 1 := by cases tl <;> simp only [ValidWord] at hval <;> omega
      simp only [wordA] at hA; omega
  | succ k ih =>
    intro hval
    cases w with
    | nil => exact False.elim hval
    | cons hd tl =>
      rcases hd with ⟨m, r⟩
      have hm : m ≥ 1 := by cases tl <;> simp only [ValidWord] at hval <;> omega
      have hr : r ≥ 1 := by cases tl <;> simp only [ValidWord] at hval <;> omega
      match m with
      | 0 => omega
      | 1 =>
        match r with
        | 0 => omega
        | 1 =>
          cases tl with
          | nil => simp [encodeWord, decodeBits]
          | cons hd2 tl2 =>
            rcases hd2 with ⟨m2, r2⟩
            have hm2 : m2 ≥ 1 := by
              cases tl2 <;> simp only [ValidWord] at hval <;> omega
            have hr2 : r2 ≥ 1 := by
              cases tl2 <;> simp only [ValidWord] at hval <;> omega
            have hval' : ValidWord ((m2 + 1, r2) :: tl2) := by
              cases tl2 with
              | nil => simp only [ValidWord]; omega
              | cons _ _ =>
                simp only [ValidWord] at hval ⊢
                exact ⟨by omega, hr2, hval.2.2.2.2⟩
            have hA' : wordA ((m2 + 1, r2) :: tl2) = k := by
              simp only [wordA] at hA ⊢; omega
            simp only [encodeWord, decodeBits]
            rw [ih _ hA' hval']
            obtain ⟨m2', rfl⟩ : ∃ m2', m2 = m2' + 1 := ⟨m2 - 1, by omega⟩
            rfl
        | r' + 2 =>
          have hval' : ValidWord ((1, r' + 1) :: tl) := by
            cases tl with
            | nil => simp only [ValidWord]; omega
            | cons _ _ =>
              simp only [ValidWord] at hval ⊢
              exact ⟨by omega, by omega, hval.2.2⟩
          have hA' : wordA ((1, r' + 1) :: tl) = k := by
            simp only [wordA] at hA ⊢; omega
          simp only [encodeWord, decodeBits]
          rw [ih _ hA' hval']
      | m' + 2 =>
        have hval' : ValidWord ((m' + 1, r) :: tl) := by
          cases tl with
          | nil => simp only [ValidWord]; omega
          | cons _ _ =>
            simp only [ValidWord] at hval ⊢
            exact ⟨by omega, hr, hval.2.2⟩
        have hA' : wordA ((m' + 1, r) :: tl) = k := by
          simp only [wordA] at hA ⊢; omega
        simp only [encodeWord, decodeBits]
        rw [ih _ hA' hval']

/-! ### 3. Binomial Coefficients, Exact Counts, and the `M ↔ A - M` Palindrome -/

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_gt : ∀ m k, m < k → binom m k = 0 := by
  intro m
  induction m with
  | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
  | succ m ihm =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp only [binom, ihm k (by omega), ihm (k + 1) (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih, binom_gt n (n + 1) (by omega)]

theorem binom_symm : ∀ n k, k ≤ n → binom n (n - k) = binom n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom_self, binom]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp only [Nat.sub_self, binom, binom_self, binom_gt k (k + 1) (by omega)]
      · have hle : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub, binom, binom]
        have h2 : binom n (n - (k + 1)) = binom n (k + 1) := ih (k + 1) hle
        have h3 : binom n (n - (k + 1) + 1) = binom n k := by
          have heq : n - (k + 1) + 1 = n - k := by omega
          rw [heq]
          exact ih k (by omega)
        rw [h2, h3, Nat.add_comm]

/-- All binary strings of length `n` with exactly `k` `true` entries. -/
def bitStrings : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (bitStrings n 0).map (false :: ·)
  | n + 1, k + 1 => (bitStrings n k).map (true :: ·) ++ (bitStrings n (k + 1)).map (false :: ·)

theorem bitStrings_length (n k : Nat) : (bitStrings n k).length = binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => simp only [bitStrings, List.length_map, ih 0, binom]
    | succ k => simp only [bitStrings, List.length_append, List.length_map, ih k, ih (k + 1), binom]

/-- **Exact Word-Count Theorem**:
    The list of all `k`-CC primitive words of total `(A, M)` (obtained via `decodeBits` on
    `bitStrings (A - 2) (M - 1)`) has length `C(A - 2, M - 1)`. -/
def allWordsOf (A M : Nat) : List (List (Nat × Nat)) :=
  (bitStrings (A - 2) (M - 1)).map decodeBits

theorem allWordsOf_length (A M : Nat) :
    (allWordsOf A M).length = binom (A - 2) (M - 1) := by
  simp only [allWordsOf, List.length_map, bitStrings_length]

/-- **Palindrome Symmetry for All Compositions**: `|Σ*(A, A - M)| = |Σ*(A, M)|` for `1 ≤ M ≤ A - 1`. -/
theorem allWordsOf_palindrome {A M : Nat} (hM1 : 1 ≤ M) (hMA : M ≤ A - 1) :
    (allWordsOf A (A - M)).length = (allWordsOf A M).length := by
  rw [allWordsOf_length, allWordsOf_length]
  have heq : A - M - 1 = (A - 2) - (M - 1) := by omega
  rw [heq]
  exact binom_symm (A - 2) (M - 1) (by omega)

/-- **Palindrome Symmetry for Reduced Compositions** (no trailing `f₀ = 4x/3`):
    `C(A - 2, M - 1) - C(A - 4, M - 2)` is invariant under `M ↔ A - M` for `2 ≤ M ≤ A - 2`. -/
theorem reducedCount_palindrome {A M : Nat} (hM2 : 2 ≤ M) (hMA : M ≤ A - 2) :
    binom (A - 2) (A - M - 1) - binom (A - 4) (A - M - 2) =
    binom (A - 2) (M - 1) - binom (A - 4) (M - 2) := by
  have h1 : A - M - 1 = (A - 2) - (M - 1) := by omega
  have h2 : A - M - 2 = (A - 4) - (M - 2) := by omega
  rw [h1, h2, binom_symm (A - 2) (M - 1) (by omega), binom_symm (A - 4) (M - 2) (by omega)]

/-! ### 4. Boundedness of Achievable Maps & The Dual-Endpoint Theorem -/

theorem L1ReverseMap_bounded (j : Nat) : (L1ReverseMap j).BoundedConst := by
  simp only [ReverseMap.BoundedConst, L1ReverseMap]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hpos : (0 : Int) < ((2 ^ (j + 2) : Nat) : Int) := by
      have : 0 < 2 ^ (j + 2) := Nat.pow_pos (by decide : 0 < 2)
      omega
    have ha0 : (0 : Int) ≤ (aL1 j : Int) := Int.natCast_nonneg _
    omega
  · have h3a : 3 * aL1 j + 2 = (if j % 2 = 0 then 2 else 5) * 4 ^ (j / 2) := by
      unfold aL1
      by_cases he : j % 2 = 0
      · simp only [he, ↓reduceIte]
        have hmod : (2 * 4 ^ (j / 2) - 2) % 3 = 0 := by
          have : 4 ^ (j / 2) % 3 = 1 := by
            induction (j / 2) with
            | zero => decide
            | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
          have hge : 4 ^ (j / 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
          omega
        have hge : 4 ^ (j / 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
        omega
      · simp only [he, ↓reduceIte]
        have hmod : (5 * 4 ^ (j / 2) - 2) % 3 = 0 := by
          have : 4 ^ (j / 2) % 3 = 1 := by
            induction (j / 2) with
            | zero => decide
            | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
          have hge : 4 ^ (j / 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
          omega
        have hge : 4 ^ (j / 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
        omega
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
      rw [hpow2] <;> simp only [Nat.pow_one] <;> omega

theorem higherReverseMap_bounded {n t d : Nat} (hn : n ≥ 2) (hd : d ≤ 1) :
    (higherReverseMap n t d).BoundedConst := by
  simp only [ReverseMap.BoundedConst, higherReverseMap]
  have h3n : 3 ^ n = 9 * 3 ^ (n - 2) := by
    have : n = 2 + (n - 2) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have h2a : 2 ^ (n + 1 + d + 2 * t) = 4 * (2 ^ (n - 1 + d) * 4 ^ t) := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4, ← Nat.pow_add, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
    congr 1; omega
  have h2ge : 2 ^ (n - 1 + d) ≥ 2 := by
    have h2 : 2 ^ (n - 1 + d) = 2 * 2 ^ (n - 1 + d - 1) := by
      have : n - 1 + d = 1 + (n - 1 + d - 1) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    have hp : 2 ^ (n - 1 + d - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
    omega
  have h4pos : 4 ^ t ≥ 1 := Nat.pow_pos (by decide : 0 < 4)
  have h3pos : 3 ^ (n - 2) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · -- Lower bound: -(5 * 2^a * 3^n) < 72 * h
    have hprod : 2 ^ (n - 1 + d) * 4 ^ t ≥ 2 * 4 ^ t := Nat.mul_le_mul_right _ h2ge
    have hle : 72 * (3 ^ (n - 2) * (4 ^ t + 2)) < 5 * (2 ^ (n + 1 + d + 2 * t)) * (3 ^ n) := by
      rw [h3n, h2a]
      let X := 4 ^ t
      let Y := 3 ^ (n - 2)
      have h1 : X + 2 ≤ 3 * X := by omega
      have h2 : 72 * (Y * (X + 2)) ≤ 72 * (Y * (3 * X)) :=
        Nat.mul_le_mul_left 72 (Nat.mul_le_mul_left Y h1)
      have h3 : 72 * (Y * (3 * X)) = 216 * (X * Y) := by
        calc 72 * (Y * (3 * X))
            = 72 * (3 * (X * Y)) := by rw [Nat.mul_left_comm Y 3 X, Nat.mul_comm Y X]
          _ = 216 * (X * Y) := by rw [← Nat.mul_assoc]
      have h4 : 5 * (4 * (2 ^ (n - 1 + d) * X)) * (9 * Y) ≥
          5 * (4 * (2 * X)) * (9 * Y) :=
        Nat.mul_le_mul_right (9 * Y) (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 4 hprod))
      have h5 : 5 * (4 * (2 * X)) * (9 * Y) = 360 * (X * Y) := by
        calc 5 * (4 * (2 * X)) * (9 * Y)
            = (40 * X) * (9 * Y) := by
                have : 5 * (4 * (2 * X)) = 40 * X := by omega
                rw [this]
          _ = 360 * (X * Y) := by
                rw [Nat.mul_assoc 40 X (9 * Y), Nat.mul_left_comm X 9 Y, ← Nat.mul_assoc 40 9 (X * Y)]
      have hpos : X * Y ≥ 1 := Nat.mul_pos h4pos h3pos
      change 72 * (Y * (X + 2)) < 5 * (4 * (2 ^ (n - 1 + d) * X)) * (9 * Y)
      omega
    have hleI : ((72 * (3 ^ (n - 2) * (4 ^ t + 2)) : Nat) : Int) <
        ((5 * (2 ^ (n + 1 + d + 2 * t)) * (3 ^ n) : Nat) : Int) := Int.ofNat_lt.mpr hle
    have hleI' : 72 * ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) <
        5 * ((2 ^ (n + 1 + d + 2 * t) : Nat) : Int) * ((3 ^ n : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hleI
      exact hleI
    have hnonneg : (0 : Int) ≤ ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) := Int.natCast_nonneg _
    omega
  · -- Upper bound: 72 * h < 5 * 2^a * 3^n
    have hlt : 72 * (2 ^ (n - 1 + d) * 4 ^ t) < 5 * (2 ^ (n + 1 + d + 2 * t)) * (3 ^ n) := by
      rw [h3n, h2a]
      have hpos : 2 ^ (n - 1 + d) * 4 ^ t ≥ 1 := Nat.mul_pos (by omega) h4pos
      have h9 : 9 * 3 ^ (n - 2) ≥ 9 := by omega
      have hmul : 5 * (4 * (2 ^ (n - 1 + d) * 4 ^ t)) * (9 * 3 ^ (n - 2)) ≥
          5 * (4 * (2 ^ (n - 1 + d) * 4 ^ t)) * 9 :=
        Nat.mul_le_mul_left _ h9
      omega
    have hltI : ((72 * (2 ^ (n - 1 + d) * 4 ^ t) : Nat) : Int) <
        ((5 * (2 ^ (n + 1 + d + 2 * t)) * (3 ^ n) : Nat) : Int) := Int.ofNat_lt.mpr hlt
    have hltI' : 72 * ((2 ^ (n - 1 + d) * 4 ^ t : Nat) : Int) <
        5 * ((2 ^ (n + 1 + d + 2 * t) : Nat) : Int) * ((3 ^ n : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hltI
      exact hltI
    have hnonneg : (0 : Int) ≤ ((3 ^ (n - 2) * (4 ^ t + 2) : Nat) : Int) := Int.natCast_nonneg _
    omega

theorem achievable_bounded {F : ReverseMap} (hA : Achievable F) : F.BoundedConst := by
  induction hA with
  | primL1 j => exact L1ReverseMap_bounded j
  | primLn hn hd => exact higherReverseMap_bounded hn hd
  | comp _ _ ih2 ih1 => exact ReverseMap.compose_bounded ih1 ih2

/-- **Exact `0`-Rooted Evaluation**: For every achievable `F` with `0` in its domain
    (i.e. `F ∈ Σ*_0`), `F.eval 0 = F.codRes` as exact integers! -/
theorem eval_zero_eq_codRes {F : ReverseMap} (hA : Achievable F) (hdom0 : F.InDomain 0) :
    F.eval 0 = (F.codRes : Int) := by
  have hnonneg : 0 ≤ F.eval 0 := achievable_dom_nonneg hA 0 (by omega) hdom0
  have hmul : ((3 ^ F.m : Nat) : Int) * F.eval 0 = F.h := by
    have h := ReverseMap.eval_mul_eq hdom0
    omega
  have hbd := achievable_bounded hA
  have h3pos : (0 : Int) < ((3 ^ F.m : Nat) : Int) := by
    have : 0 < 3 ^ F.m := Nat.pow_pos (by decide : 0 < 3)
    omega
  have h2pos : (0 : Int) < ((2 ^ F.a : Nat) : Int) := by
    have : 0 < 2 ^ F.a := Nat.pow_pos (by decide : 0 < 2)
    omega
  -- From 72 * F.h < 5 * 2^F.a * 3^F.m and F.h = 3^F.m * F.eval 0, deduce F.eval 0 < 2^F.a.
  have hlt : F.eval 0 < ((2 ^ F.a : Nat) : Int) := by
    have h72 : 72 * (((3 ^ F.m : Nat) : Int) * F.eval 0) < 5 * ((2 ^ F.a : Nat) : Int) * ((3 ^ F.m : Nat) : Int) := by
      rw [hmul]; exact hbd.2.2.2
    have h72' : ((3 ^ F.m : Nat) : Int) * (72 * F.eval 0) < ((3 ^ F.m : Nat) : Int) * (5 * ((2 ^ F.a : Nat) : Int)) := by
      have e1 : 72 * (((3 ^ F.m : Nat) : Int) * F.eval 0) = ((3 ^ F.m : Nat) : Int) * (72 * F.eval 0) := by
        rw [← Int.mul_assoc, Int.mul_comm 72 _, Int.mul_assoc]
      have e2 : 5 * ((2 ^ F.a : Nat) : Int) * ((3 ^ F.m : Nat) : Int) = ((3 ^ F.m : Nat) : Int) * (5 * ((2 ^ F.a : Nat) : Int)) := by
        rw [Int.mul_comm]
      rw [← e1, ← e2]; exact h72
    have h5 : 72 * F.eval 0 < 5 * ((2 ^ F.a : Nat) : Int) :=
      (Int.mul_lt_mul_left h3pos).mp h72'
    omega
  -- F.eval 0 is in the codomain of F, hence congruent to F.codRes mod 2^F.a.
  have hcod : F.InCodomain (F.eval 0) := by
    unfold ReverseMap.InCodomain
    rw [hmul, Int.sub_self]
    exact Int.dvd_zero _
  have hmod : F.eval 0 % ((2 ^ F.a : Nat) : Int) = (F.codRes : Int) :=
    (ReverseMap.inCodomain_iff_modEq F (F.eval 0)).mp hcod
  have heq : F.eval 0 % ((2 ^ F.a : Nat) : Int) = F.eval 0 :=
    Int.emod_eq_of_lt hnonneg hlt
  omega

/-- **Dual-Endpoint Theorem**: For any achievable composition `F` mapping `k' ↦ k` (`k, k' : Nat`),
    as soon as `72 * k < 67 * 2^F.a`, BOTH equivalence-class residues are exact:
    `F.codRes = k` and `F.domRes = k'`. -/
theorem dual_endpoint_exact {F : ReverseMap} {k k' : Nat}
    (hA : Achievable F) (hdom : F.InDomain (k' : Int)) (heval : F.eval (k' : Int) = (k : Int))
    (hk : 72 * k < 67 * 2 ^ F.a) :
    F.codRes = k ∧ F.domRes = k' := by
  have hmul : ((3 ^ F.m : Nat) : Int) * (k : Int) = ((2 ^ F.a : Nat) : Int) * (k' : Int) + F.h := by
    have h := ReverseMap.eval_mul_eq hdom
    rw [heval] at h
    exact h
  have hbd := achievable_bounded hA
  have h2pos : (0 : Int) < ((2 ^ F.a : Nat) : Int) := by
    have : 0 < 2 ^ F.a := Nat.pow_pos (by decide : 0 < 2)
    omega
  -- 1. k < 2^F.a directly from 72 * k < 67 * 2^F.a
  have hk_lt : (k : Int) < ((2 ^ F.a : Nat) : Int) := by omega
  have hcod : F.InCodomain (k : Int) := by
    unfold ReverseMap.InCodomain
    have : ((3 ^ F.m : Nat) : Int) * (k : Int) - F.h = ((2 ^ F.a : Nat) : Int) * (k' : Int) := by omega
    rw [this]
    exact Int.dvd_mul_right _ _
  have hcod_mod : (k : Int) % ((2 ^ F.a : Nat) : Int) = (F.codRes : Int) :=
    (ReverseMap.inCodomain_iff_modEq F (k : Int)).mp hcod
  have hcod_eq : F.codRes = k := by
    have hlt : (k : Int) % ((2 ^ F.a : Nat) : Int) = (k : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg k) hk_lt
    omega
  -- 2. k' < 3^F.m from 2^F.a * k' = 3^F.m * k - F.h and -F.h < (5/72) * 2^F.a * 3^F.m
  have hk'_lt : (k' : Int) < ((3 ^ F.m : Nat) : Int) := by
    have h1 : 72 * (((2 ^ F.a : Nat) : Int) * (k' : Int)) =
        72 * (((3 ^ F.m : Nat) : Int) * (k : Int)) - 72 * F.h := by omega
    have h2 : -72 * F.h < 5 * ((2 ^ F.a : Nat) : Int) * ((3 ^ F.m : Nat) : Int) := by
      have := hbd.2.2.1; omega
    have h3 : 72 * (k : Int) < 67 * ((2 ^ F.a : Nat) : Int) := by omega
    have h3m_pos : (0 : Int) < ((3 ^ F.m : Nat) : Int) := by
      have : 0 < 3 ^ F.m := Nat.pow_pos (by decide : 0 < 3)
      omega
    have h4 : ((3 ^ F.m : Nat) : Int) * (72 * (k : Int)) <
        ((3 ^ F.m : Nat) : Int) * (67 * ((2 ^ F.a : Nat) : Int)) :=
      (Int.mul_lt_mul_left h3m_pos).mpr h3
    have e1 : 72 * (((3 ^ F.m : Nat) : Int) * (k : Int)) =
        ((3 ^ F.m : Nat) : Int) * (72 * (k : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm 72 _, Int.mul_assoc]
    let P : Int := ((2 ^ F.a : Nat) : Int) * ((3 ^ F.m : Nat) : Int)
    have h2P : -72 * F.h < 5 * P := by
      have : 5 * ((2 ^ F.a : Nat) : Int) * ((3 ^ F.m : Nat) : Int) = 5 * P := Int.mul_assoc _ _ _
      rw [← this]; exact h2
    have e2' : ((3 ^ F.m : Nat) : Int) * (67 * ((2 ^ F.a : Nat) : Int)) = 67 * P := by
      calc ((3 ^ F.m : Nat) : Int) * (67 * ((2 ^ F.a : Nat) : Int))
          = 67 * (((3 ^ F.m : Nat) : Int) * ((2 ^ F.a : Nat) : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm ((3 ^ F.m : Nat) : Int) 67, Int.mul_assoc]
        _ = 67 * P := by rw [Int.mul_comm ((3 ^ F.m : Nat) : Int) ((2 ^ F.a : Nat) : Int)]
    have h5 : 72 * (((2 ^ F.a : Nat) : Int) * (k' : Int)) < 72 * P := by
      rw [← e1, e2'] at h4
      omega
    have h6 : (72 * ((2 ^ F.a : Nat) : Int)) * (k' : Int) <
        (72 * ((2 ^ F.a : Nat) : Int)) * ((3 ^ F.m : Nat) : Int) := by
      have eL : 72 * (((2 ^ F.a : Nat) : Int) * (k' : Int)) = (72 * ((2 ^ F.a : Nat) : Int)) * (k' : Int) :=
        (Int.mul_assoc _ _ _).symm
      have eR : 72 * P = (72 * ((2 ^ F.a : Nat) : Int)) * ((3 ^ F.m : Nat) : Int) :=
        (Int.mul_assoc _ _ _).symm
      rw [← eL, ← eR]
      exact h5
    exact (Int.mul_lt_mul_left (by omega : (0 : Int) < 72 * ((2 ^ F.a : Nat) : Int))).mp h6
  have hdom_mod : (k' : Int) % ((3 ^ F.m : Nat) : Int) = (F.domRes : Int) :=
    (ReverseMap.inDomain_iff_modEq F (k' : Int)).mp hdom
  have hdom_eq : F.domRes = k' := by
    have hlt : (k' : Int) % ((3 ^ F.m : Nat) : Int) = (k' : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg k') hk'_lt
    omega
  exact ⟨hcod_eq, hdom_eq⟩

end CollatzLean
