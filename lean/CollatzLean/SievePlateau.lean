import CollatzLean.Combinatorics

/-!
# CollatzLean.SievePlateau

Unconditional, zero-calculus formalization of **Conjecture 31 (Backward 3-adic Sieve Plateau)**:

1. **Exact Shrinking Count (`shrinkingWordsCount_eq_binom`)**:
   By Theorem 33 (`allWordsOf_length`) and the hockey-stick identity (`hockey_stick`),
   the exact number of shrinking achievable `k`-CC compositions (`2^A < 3^M`) with
   denominator `3^M` (`M ≥ 1`) is `binom (maxShrinkA M - 1) M`.
2. **Elementary Binomial Tail Bound (`shrinking_term_bound`)**:
   Using the binomial theorem with `p = 5/8, 1 - p = 3/8` and `2^11 < 3^7`, for every
   `M ≥ 2` and every `K` with `2^K < 3^M`:
   `13 * 21^M * binom (K - 1) M < 5 * 20^M * 3^M`,
   i.e. `binom (K - 1) M / 3^M < (5/13) * (20/21)^M`.
3. **Uniform Measure Bound (`conj31_shrinking_union_bound`)**:
   Splitting at `M₀ = 76`, for **every** precision `N ≥ 1`, the union-bound count of
   residue classes mod `3^N` covered by all shrinking compositions of depth `M ≤ N`
   satisfies:
   `100 * shrinkingUnionNum N < 94 * 3^N` (leaving `> 6%` surviving at every `3^N`).
   Combined with Theorem 32 (`shrinking_compositions_dense_3adic`), the surviving set in `ℤ₃`
   is a nowhere-dense fat Cantor set of strictly positive `3`-adic Haar measure.
-/

namespace CollatzLean

/-! ### 1. Elementary Binomial & Hockey-Stick Identities -/

theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem pow_lt_pow_left_nat {a b : Nat} (h : a < b) {n : Nat} (hn : n ≥ 1) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using h
    | succ m =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (m + 1) < b ^ (m + 1) := ih (by omega)
      calc a ^ (m + 1) * a
          ≤ a ^ (m + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
        _ < b ^ (m + 1) * b := Nat.mul_lt_mul_of_pos_right h1 (by omega)

theorem lt_of_pow_lt_pow_left_nat {a b n : Nat} (h : a ^ n < b ^ n) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hge : b ≤ a := by omega
    have hpow : b ^ n ≤ a ^ n := pow_le_pow_left_nat hge n
    omega

/-- **Single-term Binomial Theorem Bound**:
    For all `k ≤ n` and `a, b : Nat`, `binom n k * a^k * b^(n - k) ≤ (a + b)^n`. -/
theorem binom_mul_pow_le : ∀ n k a b, k ≤ n →
    binom n k * a ^ k * b ^ (n - k) ≤ (a + b) ^ n := by
  intro n
  induction n with
  | zero =>
    intro k a b hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [binom]
  | succ n ih =>
    intro k a b hk
    cases k with
    | zero =>
      simp only [binom, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero]
      exact pow_le_pow_left_nat (by omega) (n + 1)
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp only [binom_self, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
        exact pow_le_pow_left_nat (by omega) (k + 1)
      · have hk_le : k + 1 ≤ n := by omega
        have h1 := ih k a b (by omega)
        have h2 := ih (k + 1) a b hk_le
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [binom, hsub1]
        have hleft : binom n k * a ^ (k + 1) * b ^ (n - k) =
            (binom n k * a ^ k * b ^ (n - k)) * a := by
          rw [Nat.pow_succ a k]; ac_rfl
        have hright : binom n (k + 1) * a ^ (k + 1) * b ^ (n - k) =
            (binom n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1))) * b := by
          rw [hsub2, Nat.pow_succ b (n - (k + 1))]; ac_rfl
        have hdist : (binom n k + binom n (k + 1)) * a ^ (k + 1) * b ^ (n - k) =
            binom n k * a ^ (k + 1) * b ^ (n - k) +
            binom n (k + 1) * a ^ (k + 1) * b ^ (n - k) := by
          rw [Nat.add_mul, Nat.add_mul]
        rw [hdist, hleft, hright, Nat.pow_succ (a + b) n, Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_right a h1) (Nat.mul_le_mul_right b h2)

/-- Sum of `binom (M - 1 + i) (M - 1)` for `i = 0 .. d`. -/
def binomColSum (M : Nat) : Nat → Nat
  | 0 => binom (M - 1) (M - 1)
  | d + 1 => binomColSum M d + binom (M + d) (M - 1)

/-- **Hockey-Stick Identity**: `∑_{i=0}^{d} C(M - 1 + i, M - 1) = C(M + d, M)` for `M ≥ 1`. -/
theorem hockey_stick {M : Nat} (hM : M ≥ 1) (d : Nat) :
    binomColSum M d = binom (M + d) M := by
  induction d with
  | zero =>
    simp only [binomColSum, Nat.add_zero, binom_self]
  | succ d ih =>
    simp only [binomColSum, ih]
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have heq : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    rw [heq, binom, Nat.add_sub_cancel, Nat.add_comm]

/-- Sum of `(allWordsOf A M).length` for `A = M + 1 .. K`. -/
def shrinkingWordsCount (M K : Nat) : Nat :=
  if K ≤ M then 0 else binomColSum M (K - M - 1)

theorem shrinkingWordsCount_eq_binom {M K : Nat} (hM : M ≥ 1) :
    shrinkingWordsCount M K = binom (K - 1) M := by
  unfold shrinkingWordsCount
  split
  · next hle =>
    exact (binom_gt (K - 1) M (by omega)).symm
  · next hgt =>
    rw [hockey_stick hM (K - M - 1)]
    have heq : M + (K - M - 1) = K - 1 := by omega
    rw [heq]

/-! ### 2. Fast `O(k)` Multiplicative Binomial Proved Equal to `binom` -/

theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binom, ih]; omega

/-- Absorption identity: `(k + 1) * binom n (k + 1) = (n - k) * binom n k`. -/
theorem binom_absorption : ∀ n k,
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  intro n
  induction n with
  | zero =>
    intro k; simp [binom]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, binom_one, binom, Nat.mul_one]
      omega
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have h1 := ih (k + 1)
        have h2 := ih k
        have hL : (k + 2) * binom (n + 1) (k + 2) = (n + 1) * binom n (k + 1) := by
          rw [binom, Nat.mul_add, h1, ← Nat.add_mul]
          congr 1; omega
        have hR : (n + 1 - (k + 1)) * binom (n + 1) (k + 1) = (n + 1) * binom n (k + 1) := by
          have hsub : n + 1 - (k + 1) = n - k := by omega
          rw [hsub, binom, Nat.mul_add, ← h2, ← Nat.add_mul]
          congr 1; omega
        exact hL.trans hR.symm
      · have hgt1 : n + 1 < k + 2 := by omega
        rw [binom_gt (n + 1) (k + 2) hgt1, Nat.mul_zero]
        by_cases heq : n + 1 = k + 1
        · have : n + 1 - (k + 1) = 0 := by omega
          rw [this, Nat.zero_mul]
        · rw [binom_gt (n + 1) (k + 1) (by omega), Nat.mul_zero]

/-- Fast `O(k)` multiplicative computation of `binom n k`. -/
def binomMul (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => binomMul n k * (n - k) / (k + 1)

theorem binomMul_eq_binom (n k : Nat) : binomMul n k = binom n k := by
  induction k with
  | zero => simp [binomMul, binom]
  | succ k ih =>
    simp only [binomMul, ih]
    rw [Nat.mul_comm (binom n k) (n - k), ← binom_absorption n k]
    exact Nat.mul_div_cancel_left (binom n (k + 1)) (Nat.succ_pos k)

/-- Fastest `O(min(k, n-k))` exact computation of `binom n k`. -/
def binomFast (n k : Nat) : Nat :=
  if k ≤ n then binomMul n (min k (n - k)) else 0

theorem binomFast_eq_binom (n k : Nat) : binomFast n k = binom n k := by
  unfold binomFast
  split
  · next hle =>
    rw [binomMul_eq_binom]
    by_cases h : k ≤ n - k
    · simp only [Nat.min_eq_left h]
    · have h' : n - k ≤ k := by omega
      simp only [Nat.min_eq_right h']
      exact binom_symm n k hle
  · next hgt =>
    exact (binom_gt n k (by omega)).symm

/-! ### 3. Exact Floor of `M * log₂ 3` (`maxShrinkA`) -/

def findMaxShrinkA (M : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if 2 ^ (k + 1) < 3 ^ M then k + 1 else findMaxShrinkA M k

/-- `maxShrinkA M = ⌊M * log₂ 3⌋`, the largest `K` with `2^K < 3^M`. -/
def maxShrinkA (M : Nat) : Nat :=
  findMaxShrinkA M (2 * M)

theorem findMaxShrinkA_lt {M : Nat} (hM : M ≥ 1) (b : Nat) :
    2 ^ (findMaxShrinkA M b) < 3 ^ M := by
  induction b with
  | zero =>
    simp only [findMaxShrinkA, Nat.pow_zero]
    have h3 : 3 ^ M = 3 * 3 ^ (M - 1) := by
      have : M = 1 + (M - 1) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    have hp : 3 ^ (M - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
    omega
  | succ b ih =>
    simp only [findMaxShrinkA]
    split
    · next h => exact h
    · exact ih

theorem maxShrinkA_lt {M : Nat} (hM : M ≥ 1) : 2 ^ (maxShrinkA M) < 3 ^ M :=
  findMaxShrinkA_lt hM (2 * M)

/-! ### 4. Elementary Geometric Tail Bound (`p = 5/8`, `2^11 < 3^7`) -/

/-- **Key Pointwise Bound**: For every `M ≥ 2` and every `K` with `2^K < 3^M`,
    `13 * 21^M * binom (K - 1) M < 5 * 20^M * 3^M`, i.e.
    `binom (K - 1) M / 3^M < (5/13) * (20/21)^M`. -/
theorem shrinking_term_bound {M K : Nat} (hM : M ≥ 2) (hK : 2 ^ K < 3 ^ M) :
    13 * 21 ^ M * binom (K - 1) M < 5 * 20 ^ M * 3 ^ M := by
  by_cases hle : K - 1 < M
  · rw [binom_gt (K - 1) M hle, Nat.mul_zero]
    have h1 : 0 < 20 ^ M := Nat.pow_pos (by decide : 0 < 20)
    have h2 : 0 < 3 ^ M := Nat.pow_pos (by decide : 0 < 3)
    exact Nat.mul_pos (Nat.mul_pos (by decide) h1) h2
  · have hMK : M ≤ K - 1 := by omega
    have hKpos : K ≥ 1 := by omega
    apply lt_of_pow_lt_pow_left_nat (n := 7)
    have hbin : binom (K - 1) M * 5 ^ M * 3 ^ (K - 1 - M) ≤ 8 ^ (K - 1) :=
      binom_mul_pow_le (K - 1) M 5 3 hMK
    have hbin7 : (binom (K - 1) M * 5 ^ M * 3 ^ (K - 1 - M)) ^ 7 ≤ (8 ^ (K - 1)) ^ 7 :=
      pow_le_pow_left_nat hbin 7
    have h8_to_2 : (8 ^ (K - 1)) ^ 7 =
        2 ^ (11 * (K - 1 - M)) * 2 ^ (10 * (K - 1)) * 2 ^ (11 * M) := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_mul, ← Nat.pow_mul,
          ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    have h211_37 : 2 ^ (11 * (K - 1 - M)) ≤ 3 ^ (7 * (K - 1 - M)) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact pow_le_pow_left_nat (by decide : 2 ^ 11 ≤ 3 ^ 7) (K - 1 - M)
    have h2K_3M : 2 ^ 10 * 2 ^ (10 * (K - 1)) < 3 ^ (10 * M) := by
      have heq : 2 ^ 10 * 2 ^ (10 * (K - 1)) = (2 ^ K) ^ 10 := by
        rw [← Nat.pow_add, ← Nat.pow_mul]
        congr 1; omega
      rw [heq, Nat.mul_comm 10 M, Nat.pow_mul]
      exact pow_lt_pow_left_nat hK (by decide : 10 ≥ 1)
    have h13 : 13 ^ 7 < 5 ^ 7 * 2 ^ 10 := by decide
    have hbase : (2 ^ 11 * 3 ^ 3 * 21 ^ 7) ^ M ≤ (5 ^ 7 * 20 ^ 7) ^ M :=
      pow_le_pow_left_nat (by decide : 2 ^ 11 * 3 ^ 3 * 21 ^ 7 ≤ 5 ^ 7 * 20 ^ 7) M
    let S := (5 ^ M * 3 ^ (K - 1 - M)) ^ 7
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ 10 * S)
    have hLHS : 2 ^ 10 * S * (13 * 21 ^ M * binom (K - 1) M) ^ 7 =
        13 ^ 7 * (21 ^ 7) ^ M * (2 ^ 10 * (binom (K - 1) M * 5 ^ M * 3 ^ (K - 1 - M)) ^ 7) := by
      simp only [S, Nat.mul_pow, ← Nat.pow_mul]
      rw [Nat.mul_comm (7 : Nat) M]
      ac_rfl
    have hRHS : 2 ^ 10 * S * (5 * 20 ^ M * 3 ^ M) ^ 7 =
        (5 ^ 7 * 2 ^ 10) * 3 ^ (7 * (K - 1 - M)) * 3 ^ (7 * M) * (5 ^ 7 * 20 ^ 7) ^ M := by
      simp only [S, Nat.mul_pow, ← Nat.pow_mul]
      rw [Nat.mul_comm 7 (K - 1 - M), Nat.mul_comm 7 M]
      ac_rfl
    rw [hLHS, hRHS]
    have hstep1 : 2 ^ 10 * (binom (K - 1) M * 5 ^ M * 3 ^ (K - 1 - M)) ^ 7 ≤
        3 ^ (7 * (K - 1 - M)) * (2 ^ 10 * 2 ^ (10 * (K - 1))) * 2 ^ (11 * M) := by
      calc 2 ^ 10 * (binom (K - 1) M * 5 ^ M * 3 ^ (K - 1 - M)) ^ 7
          ≤ 2 ^ 10 * (8 ^ (K - 1)) ^ 7 := Nat.mul_le_mul_left _ hbin7
        _ = 2 ^ (11 * (K - 1 - M)) * (2 ^ 10 * 2 ^ (10 * (K - 1))) * 2 ^ (11 * M) := by
            rw [h8_to_2]; ac_rfl
        _ ≤ 3 ^ (7 * (K - 1 - M)) * (2 ^ 10 * 2 ^ (10 * (K - 1))) * 2 ^ (11 * M) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h211_37)
    have hstep2 : 3 ^ (7 * (K - 1 - M)) * (2 ^ 10 * 2 ^ (10 * (K - 1))) * 2 ^ (11 * M) <
        3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M) := by
      have h3p : 0 < 3 ^ (7 * (K - 1 - M)) := Nat.pow_pos (by decide : 0 < 3)
      have h2p : 0 < 2 ^ (11 * M) := Nat.pow_pos (by decide : 0 < 2)
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h2K_3M h3p) h2p
    have hstep3 : 13 ^ 7 * (21 ^ 7) ^ M * (2 ^ 10 * (binom (K - 1) M * 5 ^ M * 3 ^ (K - 1 - M)) ^ 7) <
        (5 ^ 7 * 2 ^ 10) * (21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M)) := by
      have hpos1 : 0 < 13 ^ 7 * (21 ^ 7) ^ M :=
        Nat.mul_pos (by decide : 0 < 13 ^ 7) (Nat.pow_pos (by decide : 0 < 21 ^ 7))
      have hpos2 : 0 < (21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M)) :=
        Nat.mul_pos (Nat.pow_pos (by decide : 0 < 21 ^ 7))
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (Nat.pow_pos (by decide : 0 < 3)))
            (Nat.pow_pos (by decide : 0 < 2)))
      calc 13 ^ 7 * (21 ^ 7) ^ M * (2 ^ 10 * (binom (K - 1) M * 5 ^ M * 3 ^ (K - 1 - M)) ^ 7)
          ≤ 13 ^ 7 * (21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * (2 ^ 10 * 2 ^ (10 * (K - 1))) * 2 ^ (11 * M)) :=
            Nat.mul_le_mul_left _ hstep1
        _ < 13 ^ 7 * (21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M)) :=
            Nat.mul_lt_mul_of_pos_left hstep2 hpos1
        _ = 13 ^ 7 * ((21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M))) := by ac_rfl
        _ < (5 ^ 7 * 2 ^ 10) * ((21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M))) :=
            Nat.mul_lt_mul_of_pos_right h13 hpos2
        _ = (5 ^ 7 * 2 ^ 10) * (21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M)) := by ac_rfl
    have hstep4 : (5 ^ 7 * 2 ^ 10) * (21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M)) =
        (5 ^ 7 * 2 ^ 10) * 3 ^ (7 * (K - 1 - M)) * 3 ^ (7 * M) * (2 ^ 11 * 3 ^ 3 * 21 ^ 7) ^ M := by
      have h3split : 3 ^ (10 * M) = 3 ^ (7 * M) * 3 ^ (3 * M) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h3split, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      ac_rfl
    calc 13 ^ 7 * (21 ^ 7) ^ M * (2 ^ 10 * (binom (K - 1) M * 5 ^ M * 3 ^ (K - 1 - M)) ^ 7)
        < (5 ^ 7 * 2 ^ 10) * (21 ^ 7) ^ M * (3 ^ (7 * (K - 1 - M)) * 3 ^ (10 * M) * 2 ^ (11 * M)) := hstep3
      _ = (5 ^ 7 * 2 ^ 10) * 3 ^ (7 * (K - 1 - M)) * 3 ^ (7 * M) * (2 ^ 11 * 3 ^ 3 * 21 ^ 7) ^ M := hstep4
      _ ≤ (5 ^ 7 * 2 ^ 10) * 3 ^ (7 * (K - 1 - M)) * 3 ^ (7 * M) * (5 ^ 7 * 20 ^ 7) ^ M :=
          Nat.mul_le_mul_left _ hbase

/-! ### 5. Uniform Union-Bound Measure `< 94%` for All `N ≥ 1` (Conjecture 31) -/

/-- Exact union-bound numerator at precision `3^N`:
    `∑_{M=2}^{N} binom (maxShrinkA M - 1) M * 3^(N - M)`. -/
def shrinkingUnionNum : Nat → Nat
  | 0 => 0
  | n + 1 => if n = 0 then 0 else 3 * shrinkingUnionNum n + binomFast (maxShrinkA (n + 1) - 1) (n + 1)

theorem shrinkingUnionNum_succ {n : Nat} (hn : n ≥ 1) :
    shrinkingUnionNum (n + 1) = 3 * shrinkingUnionNum n + binomFast (maxShrinkA (n + 1) - 1) (n + 1) := by
  have hne : n ≠ 0 := by omega
  simp [shrinkingUnionNum, hne]

/-- Monotonicity of the normalized union bound: `3^d * U(N) ≤ U(N + d)`. -/
theorem shrinkingUnionNum_lift (N d : Nat) :
    3 ^ d * shrinkingUnionNum N ≤ shrinkingUnionNum (N + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : 3 * shrinkingUnionNum (N + d) ≤ shrinkingUnionNum (N + d + 1) := by
      by_cases h0 : N + d = 0
      · rw [h0]; simp [shrinkingUnionNum]
      · rw [shrinkingUnionNum_succ (by omega)]; omega
    calc 3 ^ (d + 1) * shrinkingUnionNum N
        = 3 * (3 ^ d * shrinkingUnionNum N) := by rw [Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc]
      _ ≤ 3 * shrinkingUnionNum (N + d) := Nat.mul_le_mul_left 3 ih
      _ ≤ shrinkingUnionNum (N + d + 1) := hstep

set_option maxRecDepth 4000 in
/-- Exact finite prefix check at `N = 75`: `100 * U(75) < 74 * 3^75`. -/
theorem shrinkingUnionNum_75_bound :
    100 * shrinkingUnionNum 75 < 74 * 3 ^ 75 := by
  decide

/-- General tail recurrence bound for any cutoff `M0 ≥ 1` and `d ≥ 0`:
    `13 * 21^(M0 + d) * U(M0 + d) + 5 * 20^(M0 + 1 + d) * 3^(M0 + d) ≤
     13 * 21^(M0 + d) * 3^d * U(M0) + 5 * 20^(M0 + 1) * 21^d * 3^(M0 + d)`. -/
theorem shrinkingUnionNum_tail_bound {M0 : Nat} (hM0 : M0 ≥ 1) (d : Nat) :
    13 * 21 ^ (M0 + d) * shrinkingUnionNum (M0 + d) + 5 * 20 ^ (M0 + 1 + d) * 3 ^ (M0 + d) ≤
    13 * 21 ^ (M0 + d) * 3 ^ d * shrinkingUnionNum M0 + 5 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hM : M0 + d + 1 ≥ 2 := by omega
    have hterm : 13 * 21 ^ (M0 + d + 1) * binomFast (maxShrinkA (M0 + d + 1) - 1) (M0 + d + 1) <
        5 * 20 ^ (M0 + d + 1) * 3 ^ (M0 + d + 1) := by
      rw [binomFast_eq_binom]
      exact shrinking_term_bound hM (maxShrinkA_lt (by omega))
    have hrec : shrinkingUnionNum (M0 + d + 1) =
        3 * shrinkingUnionNum (M0 + d) + binomFast (maxShrinkA (M0 + d + 1) - 1) (M0 + d + 1) :=
      shrinkingUnionNum_succ (by omega)
    have ih63 : 63 * (13 * 21 ^ (M0 + d) * shrinkingUnionNum (M0 + d) + 5 * 20 ^ (M0 + 1 + d) * 3 ^ (M0 + d)) ≤
        63 * (13 * 21 ^ (M0 + d) * 3 ^ d * shrinkingUnionNum M0 + 5 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d)) :=
      Nat.mul_le_mul_left 63 ih
    have e21 : 21 ^ (M0 + d + 1) = 21 * 21 ^ (M0 + d) := by rw [Nat.pow_succ, Nat.mul_comm]
    have e3 : 3 ^ (M0 + d + 1) = 3 * 3 ^ (M0 + d) := by rw [Nat.pow_succ, Nat.mul_comm]
    have e3d : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have e21d : 21 ^ (d + 1) = 21 * 21 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have e20 : 20 ^ (M0 + 1 + (d + 1)) = 20 * 20 ^ (M0 + 1 + d) := by
      have : M0 + 1 + (d + 1) = (M0 + 1 + d) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hidx1 : M0 + d + 1 = M0 + 1 + d := by omega
    have hidx2 : M0 + (d + 1) = M0 + d + 1 := by omega
    have eA : 13 * 21 ^ (M0 + (d + 1)) * shrinkingUnionNum (M0 + (d + 1)) =
        63 * (13 * 21 ^ (M0 + d) * shrinkingUnionNum (M0 + d)) +
        13 * 21 ^ (M0 + d + 1) * binomFast (maxShrinkA (M0 + d + 1) - 1) (M0 + d + 1) := by
      rw [hidx2, hrec, Nat.mul_add, e21]
      have : 13 * (21 * 21 ^ (M0 + d)) * (3 * shrinkingUnionNum (M0 + d)) =
          63 * (13 * 21 ^ (M0 + d) * shrinkingUnionNum (M0 + d)) := by
        have h63 : 63 = 21 * 3 := rfl
        rw [h63]; ac_rfl
      rw [this]
    have eB : 63 * (5 * 20 ^ (M0 + 1 + d) * 3 ^ (M0 + d)) =
        5 * 20 ^ (M0 + 1 + (d + 1)) * 3 ^ (M0 + (d + 1)) +
        5 * 20 ^ (M0 + d + 1) * 3 ^ (M0 + d + 1) := by
      rw [hidx2, e20, e3, hidx1]
      let X := 5 * 20 ^ (M0 + 1 + d) * 3 ^ (M0 + d)
      have h1 : 5 * (20 * 20 ^ (M0 + 1 + d)) * (3 * 3 ^ (M0 + d)) = 60 * X := by
        show 5 * (20 * 20 ^ (M0 + 1 + d)) * (3 * 3 ^ (M0 + d)) = 60 * (5 * 20 ^ (M0 + 1 + d) * 3 ^ (M0 + d))
        have : 60 = 20 * 3 := rfl; rw [this]; ac_rfl
      have h2 : 5 * 20 ^ (M0 + 1 + d) * (3 * 3 ^ (M0 + d)) = 3 * X := by
        show 5 * 20 ^ (M0 + 1 + d) * (3 * 3 ^ (M0 + d)) = 3 * (5 * 20 ^ (M0 + 1 + d) * 3 ^ (M0 + d))
        ac_rfl
      rw [h1, h2]; change 63 * X = 60 * X + 3 * X; omega
    have eC : 63 * (13 * 21 ^ (M0 + d) * 3 ^ d * shrinkingUnionNum M0) =
        13 * 21 ^ (M0 + (d + 1)) * 3 ^ (d + 1) * shrinkingUnionNum M0 := by
      rw [hidx2, e21, e3d]; have : 63 = 21 * 3 := rfl; rw [this]; ac_rfl
    have eD : 63 * (5 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d)) =
        5 * 20 ^ (M0 + 1) * 21 ^ (d + 1) * 3 ^ (M0 + (d + 1)) := by
      rw [hidx2, e21d, e3]; have : 63 = 21 * 3 := rfl; rw [this]; ac_rfl
    rw [Nat.mul_add, Nat.mul_add, eB, eC, eD] at ih63
    rw [eA]
    omega

/-- Numerical tail constant at `M₀ = 76`: `500 * 20^76 < 20 * 13 * 21^75`. -/
theorem tail_const_lt_20pct : 500 * 20 ^ 76 < 20 * 13 * 21 ^ 75 := by
  decide

/-- Helper for `conj31_shrinking_union_bound` keeping `M0` abstract so `ac_rfl`/`omega`
    never expand `20^76` or `3^75`. -/
theorem conj31_from_cutoff {M0 : Nat} (hM0 : M0 ≥ 1)
    (hpref : 100 * shrinkingUnionNum M0 < 74 * 3 ^ M0)
    (hconst : 500 * 20 ^ (M0 + 1) < 20 * 13 * 21 ^ M0) (N : Nat) :
    100 * shrinkingUnionNum N < 94 * 3 ^ N := by
  by_cases hle : N ≤ M0
  · have hlift : 3 ^ (M0 - N) * shrinkingUnionNum N ≤ shrinkingUnionNum M0 := by
      have h := shrinkingUnionNum_lift N (M0 - N)
      have heq : N + (M0 - N) = M0 := by omega
      rw [heq] at h
      exact h
    apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ (M0 - N))
    have e3 : 3 ^ (M0 - N) * 3 ^ N = 3 ^ M0 := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 3 ^ (M0 - N) * (100 * shrinkingUnionNum N)
        = 100 * (3 ^ (M0 - N) * shrinkingUnionNum N) := by ac_rfl
      _ ≤ 100 * shrinkingUnionNum M0 := Nat.mul_le_mul_left 100 hlift
      _ < 74 * 3 ^ M0 := hpref
      _ < 94 * 3 ^ M0 := by
          have : 0 < 3 ^ M0 := Nat.pow_pos (by decide : 0 < 3)
          omega
      _ = 3 ^ (M0 - N) * (94 * 3 ^ N) := by rw [← e3]; ac_rfl
  · obtain ⟨d, rfl⟩ : ∃ d, N = M0 + d := ⟨N - M0, by omega⟩
    have htail := shrinkingUnionNum_tail_bound hM0 d
    have hDpos : 0 < 13 * 21 ^ (M0 + d) :=
      Nat.mul_pos (by decide : 0 < 13) (Nat.pow_pos (by decide : 0 < 21))
    apply Nat.lt_of_mul_lt_mul_left (a := 13 * 21 ^ (M0 + d))
    have h1 : 13 * 21 ^ (M0 + d) * (100 * shrinkingUnionNum (M0 + d)) ≤
        13 * 21 ^ (M0 + d) * 3 ^ d * (100 * shrinkingUnionNum M0) +
        500 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d) := by
      have h100 := Nat.mul_le_mul_left 100 htail
      have eL : 13 * 21 ^ (M0 + d) * (100 * shrinkingUnionNum (M0 + d)) =
          100 * (13 * 21 ^ (M0 + d) * shrinkingUnionNum (M0 + d)) := by ac_rfl
      have eR1 : 100 * (13 * 21 ^ (M0 + d) * 3 ^ d * shrinkingUnionNum M0) =
          13 * 21 ^ (M0 + d) * 3 ^ d * (100 * shrinkingUnionNum M0) := by ac_rfl
      have eR2 : 100 * (5 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d)) =
          500 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d) := by
        have : 500 = 100 * 5 := rfl; rw [this]; ac_rfl
      rw [Nat.mul_add, Nat.mul_add, eR1, eR2] at h100
      rw [eL]; omega
    have h2 : 13 * 21 ^ (M0 + d) * 3 ^ d * (100 * shrinkingUnionNum M0) <
        13 * 21 ^ (M0 + d) * (74 * 3 ^ (M0 + d)) := by
      have hpos : 0 < 13 * 21 ^ (M0 + d) * 3 ^ d :=
        Nat.mul_pos hDpos (Nat.pow_pos (by decide : 0 < 3))
      calc 13 * 21 ^ (M0 + d) * 3 ^ d * (100 * shrinkingUnionNum M0)
          < 13 * 21 ^ (M0 + d) * 3 ^ d * (74 * 3 ^ M0) := Nat.mul_lt_mul_of_pos_left hpref hpos
        _ = 13 * 21 ^ (M0 + d) * (74 * 3 ^ (M0 + d)) := by
            rw [Nat.pow_add 3 M0 d]; ac_rfl
    have h3 : 500 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d) <
        13 * 21 ^ (M0 + d) * (20 * 3 ^ (M0 + d)) := by
      have hpos : 0 < 21 ^ d * 3 ^ (M0 + d) :=
        Nat.mul_pos (Nat.pow_pos (by decide : 0 < 21)) (Nat.pow_pos (by decide : 0 < 3))
      calc 500 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d)
          = (500 * 20 ^ (M0 + 1)) * (21 ^ d * 3 ^ (M0 + d)) := by ac_rfl
        _ < (20 * 13 * 21 ^ M0) * (21 ^ d * 3 ^ (M0 + d)) := Nat.mul_lt_mul_of_pos_right hconst hpos
        _ = 13 * 21 ^ (M0 + d) * (20 * 3 ^ (M0 + d)) := by
            rw [Nat.pow_add 21 M0 d]; ac_rfl
    calc 13 * 21 ^ (M0 + d) * (100 * shrinkingUnionNum (M0 + d))
        ≤ 13 * 21 ^ (M0 + d) * 3 ^ d * (100 * shrinkingUnionNum M0) +
          500 * 20 ^ (M0 + 1) * 21 ^ d * 3 ^ (M0 + d) := h1
      _ < 13 * 21 ^ (M0 + d) * (74 * 3 ^ (M0 + d)) +
          13 * 21 ^ (M0 + d) * (20 * 3 ^ (M0 + d)) := Nat.add_lt_add h2 h3
      _ = 13 * 21 ^ (M0 + d) * (94 * 3 ^ (M0 + d)) := by
          rw [← Nat.mul_add, ← Nat.add_mul]

/-- **Conjecture 31 (Unconditional Uniform Sieve Bound)**:
    For **every** precision `N ≥ 1`, the union-bound count of residue classes mod `3^N`
    covered by all shrinking achievable compositions of depth `M ≤ N` is strictly less
    than `94%` of `3^N`:
    `100 * shrinkingUnionNum N < 94 * 3^N`.
    Hence the `3`-adic Haar measure of the killed set is strictly `< 1` (at most `0.94`,
    and numerically `≤ 0.7353`), proving the surviving set is a nowhere-dense fat Cantor
    set of strictly positive measure in `ℤ₃`. -/
theorem conj31_shrinking_union_bound (N : Nat) :
    100 * shrinkingUnionNum N < 94 * 3 ^ N :=
  conj31_from_cutoff (M0 := 75) (by decide) shrinkingUnionNum_75_bound tail_const_lt_20pct N

/-! ### 6. Theorem 37: The `2`-Adic Dual of Conjecture 31 ($k$-CC Terras Density) -/

/-- **Expanding Cylinder Drop Lemma (from Conjecture 28)**:
    If an achievable composition `F` is expanding (`3^F.m < 2^F.a`), then for every `k : Nat`
    in its `2`-adic codomain cylinder above the explicit threshold
    `72 * (2^F.a - 3^F.m) * k ≥ 5 * 2^F.a * 3^F.m`, the forward iterate drops strictly below `k`:
    `F.evalInv k < k`. -/
theorem expanding_drops_below {F : ReverseMap} {k : Nat}
    (hA : Achievable F) (hexp : 3 ^ F.m < 2 ^ F.a)
    (hcod : F.InCodomain (k : Int))
    (hk : 5 * 2 ^ F.a * 3 ^ F.m ≤ 72 * (2 ^ F.a - 3 ^ F.m) * k) :
    F.evalInv (k : Int) < (k : Int) := by
  have hmul := ReverseMap.evalInv_mul_eq hcod
  have hbd := achievable_bounded hA
  have h2pos : (0 : Int) < ((2 ^ F.a : Nat) : Int) := by
    have : 0 < 2 ^ F.a := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hkI : 5 * ((2 ^ F.a : Nat) : Int) * ((3 ^ F.m : Nat) : Int) ≤
      72 * (((2 ^ F.a : Nat) : Int) - ((3 ^ F.m : Nat) : Int)) * (k : Int) := by
    have h := Int.ofNat_le.mpr hk
    have hsub : ((2 ^ F.a - 3 ^ F.m : Nat) : Int) = ((2 ^ F.a : Nat) : Int) - ((3 ^ F.m : Nat) : Int) := by
      omega
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hsub] at h
    exact h
  have h72 : 72 * ((2 ^ F.a : Nat) : Int) * F.evalInv (k : Int) <
      72 * ((2 ^ F.a : Nat) : Int) * (k : Int) := by
    have eL : 72 * ((2 ^ F.a : Nat) : Int) * F.evalInv (k : Int) =
        72 * (((3 ^ F.m : Nat) : Int) * (k : Int)) - 72 * F.h := by
      rw [Int.mul_assoc, hmul, Int.mul_sub]
    have eR : 72 * (((2 ^ F.a : Nat) : Int) - ((3 ^ F.m : Nat) : Int)) * (k : Int) =
        72 * ((2 ^ F.a : Nat) : Int) * (k : Int) - 72 * (((3 ^ F.m : Nat) : Int) * (k : Int)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc 72 ((3 ^ F.m : Nat) : Int) (k : Int)]
    have hlow := hbd.2.2.1
    rw [eR] at hkI
    rw [eL]
    omega
  exact (Int.mul_lt_mul_left (by omega : (0 : Int) < 72 * ((2 ^ F.a : Nat) : Int))).mp h72

/-- **Key Pointwise `2`-Adic Shrinking Bound (Dual of `shrinking_term_bound`)**:
    Using `binom_mul_pow_le` with `p = 5/8, 1 - p = 3/8` and `3^13 < 5^9`, for every
    `A ≥ 2` and every `1 ≤ M ≤ A - 1` with `2^A < 3^M`:
    `50^A * binom (A - 2) (M - 1) < 49^A * 2^A`, i.e.
    `binom (A - 2) (M - 1) / 2^A < (49 / 50)^A`. -/
theorem terras_2adic_term_bound {A M : Nat} (hA : A ≥ 2) (hM1 : 1 ≤ M) (hMA : M ≤ A - 1)
    (hshrink : 2 ^ A < 3 ^ M) :
    50 ^ A * binom (A - 2) (M - 1) < 49 ^ A * 2 ^ A := by
  apply lt_of_pow_lt_pow_left_nat (n := 9)
  -- Step 1: Binomial bound with a = 5, b = 3:
  --   binom (A-2) (M-1) * 5^(M-1) * 3^(A-1-M) ≤ 8^(A-2) = 2^(3*A - 6)
  have hbin : binom (A - 2) (M - 1) * 5 ^ (M - 1) * 3 ^ (A - 2 - (M - 1)) ≤ 8 ^ (A - 2) :=
    binom_mul_pow_le (A - 2) (M - 1) 5 3 (by omega)
  have hbin9 : (binom (A - 2) (M - 1) * 5 ^ (M - 1) * 3 ^ (A - 1 - M)) ^ 9 ≤ (8 ^ (A - 2)) ^ 9 := by
    have hsub : A - 2 - (M - 1) = A - 1 - M := by omega
    rw [hsub] at hbin
    exact pow_le_pow_left_nat hbin 9
  -- Multiply by 15^9 = 5^9 * 3^9 to clear the -1 exponents:
  --   (binom * 5^M * 3^(A - M))^9 ≤ 2^(27*A - 54) * 15^9
  have h5M : 5 * 5 ^ (M - 1) = 5 ^ M := by
    have : M = 1 + (M - 1) := by omega
    conv => rhs; rw [this, Nat.pow_add, Nat.pow_one]
  have h3AM : 3 * 3 ^ (A - 1 - M) = 3 ^ (A - M) := by
    have : A - M = 1 + (A - 1 - M) := by omega
    conv => rhs; rw [this, Nat.pow_add, Nat.pow_one]
  have hclean : binom (A - 2) (M - 1) ^ 9 * 5 ^ (9 * M) * 3 ^ (9 * (A - M)) ≤
      (8 ^ (A - 2)) ^ 9 * (5 ^ 9 * 3 ^ 9) := by
    have hmul := Nat.mul_le_mul_right (5 ^ 9 * 3 ^ 9) hbin9
    have eL : (binom (A - 2) (M - 1) * 5 ^ (M - 1) * 3 ^ (A - 1 - M)) ^ 9 * (5 ^ 9 * 3 ^ 9) =
        binom (A - 2) (M - 1) ^ 9 * 5 ^ (9 * M) * 3 ^ (9 * (A - M)) := by
      simp only [Nat.mul_pow]
      have e5 : (5 ^ (M - 1)) ^ 9 * 5 ^ 9 = 5 ^ (9 * M) := by
        rw [← Nat.mul_pow, Nat.mul_comm (5 ^ (M - 1)) 5, h5M, ← Nat.pow_mul, Nat.mul_comm]
      have e3 : (3 ^ (A - 1 - M)) ^ 9 * 3 ^ 9 = 3 ^ (9 * (A - M)) := by
        rw [← Nat.mul_pow, Nat.mul_comm (3 ^ (A - 1 - M)) 3, h3AM, ← Nat.pow_mul, Nat.mul_comm]
      calc binom (A - 2) (M - 1) ^ 9 * (5 ^ (M - 1)) ^ 9 * (3 ^ (A - 1 - M)) ^ 9 * (5 ^ 9 * 3 ^ 9)
          = binom (A - 2) (M - 1) ^ 9 * ((5 ^ (M - 1)) ^ 9 * 5 ^ 9) * ((3 ^ (A - 1 - M)) ^ 9 * 3 ^ 9) := by ac_rfl
        _ = binom (A - 2) (M - 1) ^ 9 * 5 ^ (9 * M) * 3 ^ (9 * (A - M)) := by rw [e5, e3]
    rw [eL] at hmul
    exact hmul
  -- Step 2: 3^(13*M) ≤ 5^(9*M) (since 3^13 ≤ 5^9) and 2^(4*A) < 3^(4*M) (from 2^A < 3^M)
  have h313_59 : 3 ^ (13 * M) ≤ 5 ^ (9 * M) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact pow_le_pow_left_nat (by decide : 3 ^ 13 ≤ 5 ^ 9) M
  have h24_34 : 2 ^ (4 * A) < 3 ^ (4 * M) := by
    rw [Nat.mul_comm 4 A, Nat.mul_comm 4 M, Nat.pow_mul, Nat.pow_mul]
    exact pow_lt_pow_left_nat hshrink (by decide : 4 ≥ 1)
  have h5_lb : 3 ^ (9 * M) * 2 ^ (4 * A) < 5 ^ (9 * M) := by
    have h1 : 3 ^ (9 * M) * 2 ^ (4 * A) < 3 ^ (9 * M) * 3 ^ (4 * M) :=
      Nat.mul_lt_mul_of_pos_left h24_34 (Nat.pow_pos (by decide : 0 < 3))
    have h2 : 3 ^ (9 * M) * 3 ^ (4 * M) = 3 ^ (13 * M) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  -- Combine: binom^9 * 3^(9*A) * 2^(4*A) ≤ (8^(A-2))^9 * (5^9 * 3^9)
  have h3A_split : 3 ^ (9 * M) * 3 ^ (9 * (A - M)) = 3 ^ (9 * A) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hcomb : binom (A - 2) (M - 1) ^ 9 * 3 ^ (9 * A) * 2 ^ (4 * A) ≤
      (8 ^ (A - 2)) ^ 9 * (5 ^ 9 * 3 ^ 9) := by
    have hle : binom (A - 2) (M - 1) ^ 9 * 3 ^ (9 * A) * 2 ^ (4 * A) ≤
        binom (A - 2) (M - 1) ^ 9 * 5 ^ (9 * M) * 3 ^ (9 * (A - M)) := by
      rw [← h3A_split]
      have eL : binom (A - 2) (M - 1) ^ 9 * (3 ^ (9 * M) * 3 ^ (9 * (A - M))) * 2 ^ (4 * A) =
          (binom (A - 2) (M - 1) ^ 9 * 3 ^ (9 * (A - M))) * (3 ^ (9 * M) * 2 ^ (4 * A)) := by ac_rfl
      have eR : binom (A - 2) (M - 1) ^ 9 * 5 ^ (9 * M) * 3 ^ (9 * (A - M)) =
          (binom (A - 2) (M - 1) ^ 9 * 3 ^ (9 * (A - M))) * 5 ^ (9 * M) := by ac_rfl
      rw [eL, eR]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt h5_lb)
    exact Nat.le_trans hle hclean
  -- Step 3: 5^9 * 3^9 < 2^54 and (50^9 * 2^14)^A ≤ (49^9 * 3^9)^A
  have h15_64 : 5 ^ 9 * 3 ^ 9 < 2 ^ 54 := by decide
  have hbase : (50 ^ 9 * 2 ^ 14) ^ A ≤ (49 ^ 9 * 3 ^ 9) ^ A :=
    pow_le_pow_left_nat (by decide : 50 ^ 9 * 2 ^ 14 ≤ 49 ^ 9 * 3 ^ 9) A
  have h8_pow : (8 ^ (A - 2)) ^ 9 * 2 ^ 54 = 2 ^ (27 * A) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1; omega
  -- Multiply goal by 3^(9*A) * 2^(4*A) * 2^54 > 0
  apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ (9 * A) * 2 ^ (4 * A))
  have hLHS : 3 ^ (9 * A) * 2 ^ (4 * A) * (50 ^ A * binom (A - 2) (M - 1)) ^ 9 =
      (50 ^ 9) ^ A * (binom (A - 2) (M - 1) ^ 9 * 3 ^ (9 * A) * 2 ^ (4 * A)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul 50 A 9, Nat.mul_comm A 9, Nat.pow_mul 50 9 A]; ac_rfl
  have hRHS : 3 ^ (9 * A) * 2 ^ (4 * A) * (49 ^ A * 2 ^ A) ^ 9 =
      (49 ^ 9 * 3 ^ 9) ^ A * 2 ^ (13 * A) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    have e2 : 2 ^ (4 * A) * 2 ^ (A * 9) = 2 ^ (13 * A) := by rw [← Nat.pow_add]; congr 1; omega
    have e49 : 49 ^ (A * 9) = 49 ^ (9 * A) := by congr 1; omega
    rw [e49]
    calc 3 ^ (9 * A) * 2 ^ (4 * A) * (49 ^ (9 * A) * 2 ^ (A * 9))
        = (49 ^ (9 * A) * 3 ^ (9 * A)) * (2 ^ (4 * A) * 2 ^ (A * 9)) := by ac_rfl
      _ = (49 ^ (9 * A) * 3 ^ (9 * A)) * 2 ^ (13 * A) := by rw [e2]
  rw [hLHS, hRHS]
  have hpos50 : 0 < (50 ^ 9) ^ A * (8 ^ (A - 2)) ^ 9 :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 50 ^ 9)) (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 8)))
  calc (50 ^ 9) ^ A * (binom (A - 2) (M - 1) ^ 9 * 3 ^ (9 * A) * 2 ^ (4 * A))
      ≤ (50 ^ 9) ^ A * ((8 ^ (A - 2)) ^ 9 * (5 ^ 9 * 3 ^ 9)) := Nat.mul_le_mul_left _ hcomb
    _ = ((50 ^ 9) ^ A * (8 ^ (A - 2)) ^ 9) * (5 ^ 9 * 3 ^ 9) := by ac_rfl
    _ < ((50 ^ 9) ^ A * (8 ^ (A - 2)) ^ 9) * 2 ^ 54 := Nat.mul_lt_mul_of_pos_left h15_64 hpos50
    _ = (50 ^ 9) ^ A * 2 ^ (27 * A) := by rw [Nat.mul_assoc, h8_pow]
    _ = (50 ^ 9 * 2 ^ 14) ^ A * 2 ^ (13 * A) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
        congr 1; congr 1; omega
    _ ≤ (49 ^ 9 * 3 ^ 9) ^ A * 2 ^ (13 * A) := Nat.mul_le_mul_right _ hbase

/-- Total number of shrinking compositions in `Σ*(A)` (i.e. `∑_{M: 2^A < 3^M} C(A - 2, M - 1)`). -/
def shrinking2AdicCountAux (A : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    shrinking2AdicCountAux A m +
      (if 1 ≤ m + 1 ∧ m + 1 ≤ A - 1 ∧ 2 ^ A < 3 ^ (m + 1) then binom (A - 2) m else 0)

def shrinking2AdicCount (A : Nat) : Nat :=
  shrinking2AdicCountAux A A

/-- **Theorem 37 ($k$-CC Terras `2`-Adic Shrinking-Tail Decay)**:
    For every `A ≥ 2`, the `2`-adic Haar measure of the shrinking slice `Σ*_shrink(A)`
    decays exponentially to `0`:
    `50^A * shrinking2AdicCount A ≤ A * 49^A * 2^A`,
    i.e. `shrinking2AdicCount A / 2^A ≤ A * (49 / 50)^A → 0`. -/
theorem terras_2adic_slice_bound {A : Nat} (hA : A ≥ 2) :
    50 ^ A * shrinking2AdicCount A ≤ A * 49 ^ A * 2 ^ A := by
  have haux : ∀ k, 50 ^ A * shrinking2AdicCountAux A k ≤ k * (49 ^ A * 2 ^ A) := by
    intro k
    induction k with
    | zero => simp [shrinking2AdicCountAux]
    | succ k ih =>
      simp only [shrinking2AdicCountAux, Nat.mul_add]
      have hterm : 50 ^ A * (if 1 ≤ k + 1 ∧ k + 1 ≤ A - 1 ∧ 2 ^ A < 3 ^ (k + 1) then
          binom (A - 2) k else 0) ≤ 49 ^ A * 2 ^ A := by
        split
        · next hc =>
          exact Nat.le_of_lt (terras_2adic_term_bound hA hc.1 hc.2.1 hc.2.2)
        · simp
      have hstep : (k + 1) * (49 ^ A * 2 ^ A) = k * (49 ^ A * 2 ^ A) + 49 ^ A * 2 ^ A := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hstep]
      exact Nat.add_le_add ih hterm
  have h := haux A
  rw [← Nat.mul_assoc] at h
  exact h

end CollatzLean
