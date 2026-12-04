import CollatzLean.CycleBounds

/-!
# Parity-String Characterization of `h`, `r`, and Simons–de Weger `m`

Formalizes **Proposition 12 (`prop:parity-h-sdw`)** from the paper:
for any odd Collatz cycle `x_0 → x_1 → ... → x_{M-1} → x_0` corresponding to a
`d`-step `Phi`-cycle `iter Phi d k = k` with `h = cycleHigherCount d k` higher-layer
steps, `r = cycleL1Count d k` `L₁`-steps, and `M = cycleM d k`, let
`z_i = ν₂(3 x_i + 1) - 1` be the zero-run length at step `i`, and let
`m = |{i < M : z_i ≥ 1}|` be the Simons–de Weger peak count. Then:

1. **Local `L₁` criterion (`inL1_iff_zeroRunLen`):**
   `x ∈ L₁ ↔ (z(x) odd) ∨ (z(x) even ∧ z(C(x)) ≥ 2)`.
2. **Reading `h` and `r` from the parity string (`cycle_L1_counts`):**
   - `|{i < M : x_i ∈ L₁}| = h + r`,
   - `|{i < M : x_i ∈ L₁ ∧ x_{i+1} ∈ L₁}| = r`,
   - `|{i < M : x_i ∈ L₁ ∧ x_{i+1} ∉ L₁}| = h`,
   - `|{i < M : x_i ∉ L₁ ∧ x_{i+1} ∈ L₁}| = h`.
3. **Simons–de Weger comparison (`cycle_sdw_peak_bounds`):**
   `h ≤ m`, `h + r ≤ 2 * m` (i.e. `⌈(h + r) / 2⌉ ≤ m`), and `m ≤ 2 * h + r`.
-/

namespace CollatzLean

/-! ### 1. Zero-Run Length & Local `L₁` Criterion (Part a) -/

/-- Zero-run length `z(x) = ν₂(3x + 1) - 1` in the compressed Collatz parity string. -/
def zeroRunLen (x : Nat) : Nat :=
  val2 (3 * x + 1) - 1

/-- Decidable local `L₁` predicate in terms of `zeroRunLen`. -/
def isL1Bool (x : Nat) : Bool :=
  (zeroRunLen x % 2 == 1) || decide (zeroRunLen (collatzOdd x) ≥ 2)

theorem val2_two_mul {n : Nat} (hn : n > 0) : val2 (2 * n) = val2 n + 1 := by
  rw [val2]
  have hcond : 2 * n > 0 ∧ 2 * n % 2 = 0 := by omega
  simp only [hcond, and_self, ↓reduceIte, show 2 * n / 2 = n by omega]

theorem val2_four_mul {n : Nat} (hn : n > 0) : val2 (4 * n) = val2 n + 2 := by
  have h1 : 4 * n = 2 * (2 * n) := by omega
  rw [h1, val2_two_mul (by omega), val2_two_mul hn]

theorem val2_of_odd {n : Nat} (hodd : n % 2 = 1) : val2 n = 0 := by
  rw [val2]
  have hcond : ¬ (n > 0 ∧ n % 2 = 0) := by omega
  simp only [hcond, ↓reduceIte]

theorem val2_f4 (x : Nat) : val2 (3 * f4 x + 1) = val2 (3 * x + 1) + 2 := by
  have h : 3 * f4 x + 1 = 4 * (3 * x + 1) := by unfold f4; omega
  rw [h, val2_four_mul (by omega)]

theorem val2_three_mul_add_one_pos {x : Nat} (hx : x % 2 = 1) : val2 (3 * x + 1) ≥ 1 :=
  val2_pos_of_even (by omega) (by omega)

theorem zeroRunLen_f4 {x : Nat} (hx : x % 2 = 1) :
    zeroRunLen (f4 x) = zeroRunLen x + 2 := by
  unfold zeroRunLen
  have hpos := val2_three_mul_add_one_pos hx
  rw [val2_f4]
  omega

theorem zeroRunLen_iter_f4 {x : Nat} (hx : x % 2 = 1) : ∀ t : Nat,
    zeroRunLen (iter f4 t x) = zeroRunLen x + 2 * t
  | 0 => by simp [iter]
  | t + 1 => by
    rw [iter_succ, zeroRunLen_iter_f4 (by unfold f4; omega) t, zeroRunLen_f4 hx]
    omega

/-- Strip `f₄(y) = 4y + 1` until reaching a root `u` with `u % 8 ≠ 5`. -/
def stripF4Mod8 (x : Nat) : Nat :=
  if x % 8 = 5 then stripF4Mod8 ((x - 1) / 4) else x
termination_by x
decreasing_by omega

theorem stripF4Mod8_spec : ∀ x : Nat, x % 2 = 1 →
    stripF4Mod8 x % 2 = 1 ∧ stripF4Mod8 x % 8 ≠ 5 ∧ ∃ t : Nat, iter f4 t (stripF4Mod8 x) = x := by
  intro x
  induction x using stripF4Mod8.induct with
  | case1 x h5 ih =>
    intro hx
    rw [stripF4Mod8]; simp only [h5, ↓reduceIte]
    have hodd' : (x - 1) / 4 % 2 = 1 := by omega
    rcases ih hodd' with ⟨hu_odd, hu_ne5, t, ht⟩
    refine ⟨hu_odd, hu_ne5, t + 1, ?_⟩
    rw [iter_succ_right, ht]
    unfold f4; omega
  | case2 x hne5 =>
    intro hx
    rw [stripF4Mod8]; simp only [hne5, ↓reduceIte]
    exact ⟨hx, hne5, 0, rfl⟩

theorem layerPrincipal_one (k : Nat) : layerPrincipal 1 k = 8 * k + 1 := by
  unfold layerPrincipal layerMod layerRes
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.one_mod, ↓reduceIte]

theorem layerDual_one (k : Nat) : layerDual 1 k = 16 * k + 3 := by
  unfold layerDual
  rw [layerPrincipal_one]
  omega

/-- `x` (odd) belongs to `L₁(k)` iff its `f₄`-image belongs to `L₁(k)`. -/
theorem inLayer1_f4_inv {k x : Nat} (hx_odd : x % 2 = 1) (hx : InLayer 1 k (f4 x)) : InLayer 1 k x := by
  rcases hx with ⟨i, hi⟩
  match i with
  | 0 =>
    exfalso
    change layerPrincipal 1 k = f4 x at hi
    rw [layerPrincipal_one] at hi
    unfold f4 at hi; omega
  | 1 =>
    exfalso
    change layerDual 1 k = f4 x at hi
    rw [layerDual_one] at hi
    unfold f4 at hi; omega
  | i + 2 =>
    change f4 (layerNode 1 k i) = f4 x at hi
    unfold f4 at hi
    exact ⟨i, by omega⟩

theorem inLayer1_iter_f4_iff {k x : Nat} (hx_odd : x % 2 = 1) : ∀ t : Nat,
    InLayer 1 k (iter f4 t x) ↔ InLayer 1 k x
  | 0 => Iff.rfl
  | t + 1 => by
    rw [iter_succ_right]
    exact ⟨fun h => (inLayer1_iter_f4_iff hx_odd t).mp (inLayer1_f4_inv (iter_f4_odd hx_odd t) h),
           fun h => inLayer_f4 ((inLayer1_iter_f4_iff hx_odd t).mpr h)⟩

theorem inLayer1_root_mod16 {k u : Nat} (hu_ne5 : u % 8 ≠ 5) (hu : InLayer 1 k u) :
    u % 8 = 1 ∨ u % 16 = 3 := by
  rcases hu with ⟨i, rfl⟩
  match i with
  | 0 =>
    left
    simp only [layerNode, layerPrincipal_one]; omega
  | 1 =>
    right
    simp only [layerNode, layerDual_one]; omega
  | i + 2 =>
    exfalso
    simp only [layerNode] at hu_ne5
    have hodd : layerNode 1 k i % 2 = 1 := layerNode_odd_val (by decide) k i
    unfold f4 at hu_ne5; omega
where
  layerNode_odd_val {n : Nat} (hn : n ≥ 1) (k i : Nat) : layerNode n k i % 2 = 1 := by
    by_cases h : i % 2 = 1
    · have hi : i = 2 * (i / 2) + 1 := by omega
      rw [hi, layerNode_odd]
      exact iter_f4_odd (by unfold layerDual; omega) _
    · have hi : i = 2 * (i / 2) := by omega
      rw [hi, layerNode_even]
      exact iter_f4_odd (layerPrincipal_odd hn k) _

theorem val2_three_mul_add_one_mod8_1 {u : Nat} (h : u % 8 = 1) :
    val2 (3 * u + 1) = 2 := by
  have heq : 3 * u + 1 = 4 * (6 * (u / 8) + 1) := by omega
  rw [heq, val2_four_mul (by omega), val2_of_odd (by omega)]

theorem val2_three_mul_add_one_mod4_3 {u : Nat} (h : u % 4 = 3) :
    val2 (3 * u + 1) = 1 := by
  have heq : 3 * u + 1 = 2 * (6 * (u / 4) + 5) := by omega
  rw [heq, val2_two_mul (by omega), val2_of_odd (by omega)]

theorem collatzOdd_mod4_3 {u : Nat} (h : u % 4 = 3) :
    collatzOdd u = (3 * u + 1) / 2 := by
  unfold collatzOdd
  have heq : 3 * u + 1 = 2 * (6 * (u / 4) + 5) := by omega
  rw [heq, oddPart_two_mul, oddPart_of_odd (by omega)]
  omega

theorem val2_three_mul_add_one_mod8_5 {y : Nat} (h : y % 8 = 5) :
    val2 (3 * y + 1) ≥ 3 := by
  have heq : 3 * y + 1 = 4 * (2 * (3 * (y / 8) + 2)) := by omega
  rw [heq, val2_four_mul (by omega), val2_two_mul (by omega)]
  omega

/-- **Proposition 12(a) (Local `L₁` Criterion)**:
    For every odd `x`, `x ∈ L₁` if and only if `z(x)` is odd, or `z(x)` is even and
    `z(C(x)) ≥ 2`. -/
theorem inL1_iff_zeroRunLen {x : Nat} (hx : x % 2 = 1) :
    (∃ k, InLayer 1 k x) ↔
      (zeroRunLen x % 2 = 1 ∨ (zeroRunLen x % 2 = 0 ∧ zeroRunLen (collatzOdd x) ≥ 2)) := by
  rcases stripF4Mod8_spec x hx with ⟨hu_odd, hu_ne5, t, ht⟩
  let u := stripF4Mod8 x
  have hx_eq : x = iter f4 t u := ht.symm
  have hz_x : zeroRunLen x = zeroRunLen u + 2 * t := by
    rw [hx_eq]; exact zeroRunLen_iter_f4 hu_odd t
  have hCx : collatzOdd x = collatzOdd u := by
    rw [hx_eq]; exact collatzOdd_iter_f4 t u
  have hL1_iff : (∃ k, InLayer 1 k x) ↔ (∃ k, InLayer 1 k u) := by
    rw [hx_eq]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, (inLayer1_iter_f4_iff hu_odd t).mp hk⟩,
           fun ⟨k, hk⟩ => ⟨k, (inLayer1_iter_f4_iff hu_odd t).mpr hk⟩⟩
  rw [hL1_iff, hz_x, hCx]
  have hmod16 : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 15 := by omega
  rcases hmod16 with h1 | h3 | h7 | h9 | h11 | h15
  · -- u ≡ 1 (mod 16) -> principal L₁, z(u) = 1 (odd)
    have hz : zeroRunLen u = 1 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod8_1 (by omega)]
    have hL1 : ∃ k, InLayer 1 k u := ⟨u / 8, 0, by
      simp only [layerNode, layerPrincipal_one]; omega⟩
    exact ⟨fun _ => Or.inl (by omega), fun _ => hL1⟩
  · -- u ≡ 3 (mod 16) -> dual L₁, z(u) = 0 (even), z(C(u)) ≥ 2
    have hz : zeroRunLen u = 0 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod4_3 (by omega)]
    have hCu : collatzOdd u % 8 = 5 := by
      rw [collatzOdd_mod4_3 (by omega)]; omega
    have hzC : zeroRunLen (collatzOdd u) ≥ 2 := by
      unfold zeroRunLen; have := val2_three_mul_add_one_mod8_5 hCu; omega
    have hL1 : ∃ k, InLayer 1 k u := ⟨u / 16, 1, by
      simp only [layerNode, layerDual_one]; omega⟩
    exact ⟨fun _ => Or.inr ⟨by omega, hzC⟩, fun _ => hL1⟩
  · -- u ≡ 7 (mod 16) -> not L₁, z(u) = 0, z(C(u)) = 0
    have hz : zeroRunLen u = 0 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod4_3 (by omega)]
    have hCu : collatzOdd u % 4 = 3 := by
      rw [collatzOdd_mod4_3 (by omega)]; omega
    have hzC : zeroRunLen (collatzOdd u) = 0 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod4_3 hCu]
    constructor
    · rintro ⟨k, hk⟩
      have := inLayer1_root_mod16 hu_ne5 hk; omega
    · intro h; omega
  · -- u ≡ 9 (mod 16) -> principal L₁, z(u) = 1 (odd)
    have hz : zeroRunLen u = 1 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod8_1 (by omega)]
    have hL1 : ∃ k, InLayer 1 k u := ⟨u / 8, 0, by
      simp only [layerNode, layerPrincipal_one]; omega⟩
    exact ⟨fun _ => Or.inl (by omega), fun _ => hL1⟩
  · -- u ≡ 11 (mod 16) -> not L₁, z(u) = 0, z(C(u)) = 1
    have hz : zeroRunLen u = 0 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod4_3 (by omega)]
    have hCu : collatzOdd u % 8 = 1 := by
      rw [collatzOdd_mod4_3 (by omega)]; omega
    have hzC : zeroRunLen (collatzOdd u) = 1 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod8_1 hCu]
    constructor
    · rintro ⟨k, hk⟩
      have := inLayer1_root_mod16 hu_ne5 hk; omega
    · intro h; omega
  · -- u ≡ 15 (mod 16) -> not L₁, z(u) = 0, z(C(u)) = 0
    have hz : zeroRunLen u = 0 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod4_3 (by omega)]
    have hCu : collatzOdd u % 4 = 3 := by
      rw [collatzOdd_mod4_3 (by omega)]; omega
    have hzC : zeroRunLen (collatzOdd u) = 0 := by
      unfold zeroRunLen; rw [val2_three_mul_add_one_mod4_3 hCu]
    constructor
    · rintro ⟨k, hk⟩
      have := inLayer1_root_mod16 hu_ne5 hk; omega
    · intro h; omega

theorem isL1Bool_eq_true_iff {x : Nat} (hx : x % 2 = 1) :
    isL1Bool x = true ↔ ∃ k, InLayer 1 k x := by
  rw [inL1_iff_zeroRunLen hx]
  unfold isL1Bool
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem isL1Bool_eq_false_iff {x : Nat} (hx : x % 2 = 1) :
    isL1Bool x = false ↔ ∀ k, ¬ InLayer 1 k x := by
  constructor
  · intro hf k hk
    have ht := (isL1Bool_eq_true_iff hx).mpr ⟨k, hk⟩
    rw [hf] at ht; cases ht
  · intro hno
    cases hb : isL1Bool x with
    | false => rfl
    | true =>
      rcases (isL1Bool_eq_true_iff hx).mp hb with ⟨k, hk⟩
      exact absurd hk (hno k)

/-! ### 2. Finite Counting Helpers over `0 .. n - 1` -/

/-- Count how many `i < n` satisfy `p i = true`. -/
def countTo : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => countTo n p + if p n then 1 else 0

theorem countTo_add (a b : Nat) (p : Nat → Bool) :
    countTo (a + b) p = countTo a p + countTo b (fun i => p (a + i)) := by
  induction b with
  | zero => simp [countTo]
  | succ b ih =>
    rw [Nat.add_succ, countTo, countTo, ih]
    omega

theorem countTo_congr {n : Nat} {p q : Nat → Bool} (h : ∀ i < n, p i = q i) :
    countTo n p = countTo n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countTo, countTo, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem countTo_mono {n : Nat} {p q : Nat → Bool}
    (h : ∀ i < n, p i = true → q i = true) :
    countTo n p ≤ countTo n q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [countTo, countTo]
    have hprev := ih (fun i hi => h i (by omega))
    cases hp : p n with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true =>
      have hq := h n (by omega) hp
      simp only [hq, ↓reduceIte]; omega

theorem countTo_partition (n : Nat) (p q : Nat → Bool) :
    countTo n p =
      countTo n (fun i => p i && q i) + countTo n (fun i => p i && !q i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countTo, countTo, countTo, ih]
    cases p n <;> cases q n <;> simp <;> omega

theorem countTo_zero_of_false {n : Nat} {p : Nat → Bool} (h : ∀ i < n, p i = false) :
    countTo n p = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countTo, ih (fun i hi => h i (by omega)), h n (by omega)]
    simp

/-- Cyclic shift by `+1 mod M` preserves `countTo M`. -/
theorem countTo_shift_one {M : Nat} (hM : M ≥ 1) (p : Nat → Bool) :
    countTo M (fun i => p ((i + 1) % M)) = countTo M p := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  -- LHS: split at m, last element is p ((m + 1) % (m + 1)) = p 0
  rw [countTo]
  have hlast : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
  rw [hlast]
  have hL : countTo m (fun i => p ((i + 1) % (m + 1))) = countTo m (fun i => p (i + 1)) :=
    countTo_congr fun i hi => by rw [Nat.mod_eq_of_lt (by omega)]
  rw [hL]
  -- RHS: split m + 1 = 1 + m
  have hR : countTo (m + 1) p = countTo (1 + m) p := by rw [Nat.add_comm]
  rw [hR, countTo_add]
  have h1 : countTo 1 p = if p 0 then 1 else 0 := by simp [countTo]
  have h2 : countTo m (fun i => p (1 + i)) = countTo m (fun i => p (i + 1)) :=
    countTo_congr fun i _ => by rw [Nat.add_comm]
  rw [h1, h2]
  omega

/-- Cyclic shift by `-1 mod M` (i.e., `i ↦ (i + M - 1) % M`) preserves `countTo M`. -/
theorem countTo_shift_prev {M : Nat} (hM : M ≥ 1) (p : Nat → Bool) :
    countTo M (fun i => p ((i + (M - 1)) % M)) = countTo M p := by
  have h := countTo_shift_one hM (fun i => p ((i + (M - 1)) % M))
  rw [← h]
  apply countTo_congr
  intro i hi
  have hmod : ((i + 1) % M + (M - 1)) % M = i := by
    by_cases hlt : i + 1 < M
    · rw [Nat.mod_eq_of_lt hlt]
      have : i + 1 + (M - 1) = M + i := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    · have heq : i + 1 = M := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hmod]

/-! ### 3. Reading `h` and `r` from the Parity String (Part b) -/

theorem iter_collatzOdd_odd {x : Nat} (hx : x % 2 = 1) : ∀ m : Nat,
    iter collatzOdd m x % 2 = 1
  | 0 => hx
  | m + 1 => by
    rw [iter_succ_right]
    exact collatzOdd_odd _

/-- Over a single `Phi`-step of depth `n = PhiSteps k` starting at `x ∈ L₁(k)`,
    exactly 1 index is in `L₁`, `L₁ → L₁` occurs iff `n = 1`, and both
    `L₁ → L_{≥2}` and `L_{≥2} → L₁` occur iff `n ≥ 2`. -/
theorem one_Phi_step_counts {k x : Nat} (hx : InLayer 1 k x) :
    let n := PhiSteps k
    let f (i : Nat) := iter collatzOdd i x
    countTo n (fun i => isL1Bool (f i)) = 1 ∧
    countTo n (fun i => isL1Bool (f i) && isL1Bool (f (i + 1))) = (if n = 1 then 1 else 0) ∧
    countTo n (fun i => isL1Bool (f i) && !isL1Bool (f (i + 1))) = (if n ≥ 2 then 1 else 0) ∧
    countTo n (fun i => !isL1Bool (f i) && isL1Bool (f (i + 1))) = (if n ≥ 2 then 1 else 0) := by
  intro n f
  have hpos : n ≥ 1 := PhiSteps_pos k
  have hx_odd : x % 2 = 1 := by
    rcases hx with ⟨i, rfl⟩
    by_cases h : i % 2 = 1
    · rw [show i = 2 * (i / 2) + 1 by omega, layerNode_odd]
      exact iter_f4_odd (by unfold layerDual; omega) _
    · rw [show i = 2 * (i / 2) by omega, layerNode_even]
      exact iter_f4_odd (layerPrincipal_odd (by decide) k) _
  have h0 : isL1Bool (f 0) = true :=
    (isL1Bool_eq_true_iff hx_odd).mpr ⟨k, hx⟩
  have hn : isL1Bool (f n) = true :=
    (isL1Bool_eq_true_iff (iter_collatzOdd_odd hx_odd n)).mpr ⟨Phi k, Phi_hits_L1 hx⟩
  have hmid : ∀ i, 0 < i → i < n → isL1Bool (f i) = false := fun i h0i hin =>
    (isL1Bool_eq_false_iff (iter_collatzOdd_odd hx_odd i)).mpr (Phi_first_L1 hx h0i hin)
  -- Helper: split n = 1 + (n - 1)
  have hsplit : n = 1 + (n - 1) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- count of L₁ visits = 1
    rw [hsplit, countTo_add]
    have hfirst : countTo 1 (fun i => isL1Bool (f i)) = 1 := by
      simp [countTo, h0]
    have hrest : countTo (n - 1) (fun i => isL1Bool (f (1 + i))) = 0 :=
      countTo_zero_of_false fun i hi => hmid (1 + i) (by omega) (by omega)
    rw [hfirst, hrest]
  · -- count of L₁ → L₁ transitions = if n = 1 then 1 else 0
    by_cases hn1 : n = 1
    · rw [hn1]
      simp only [↓reduceIte, countTo, Nat.zero_add, h0, show f 1 = f n from by rw [hn1], hn,
        Bool.and_self]
    · simp only [hn1, ↓reduceIte]
      apply countTo_zero_of_false
      intro i hi
      by_cases hi0 : i = 0
      · rw [hi0, h0, hmid 1 (by omega) (by omega)]; rfl
      · rw [hmid i (by omega) hi]; rfl
  · -- count of L₁ → L_{≥2} transitions = if n ≥ 2 then 1 else 0
    by_cases hn2 : n ≥ 2
    · simp only [hn2, ↓reduceIte]
      rw [hsplit, countTo_add]
      have hfirst : countTo 1 (fun i => isL1Bool (f i) && !isL1Bool (f (i + 1))) = 1 := by
        simp [countTo, h0, hmid 1 (by omega) (by omega)]
      have hrest : countTo (n - 1) (fun i => isL1Bool (f (1 + i)) && !isL1Bool (f (1 + i + 1))) = 0 :=
        countTo_zero_of_false fun i hi => by rw [hmid (1 + i) (by omega) (by omega)]; rfl
      rw [hfirst, hrest]
    · simp only [hn2, ↓reduceIte]
      have hn1 : n = 1 := by omega
      rw [hn1]
      simp only [countTo, Nat.zero_add, h0, show f 1 = f n from by rw [hn1], hn, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · -- count of L_{≥2} → L₁ transitions = if n ≥ 2 then 1 else 0
    by_cases hn2 : n ≥ 2
    · simp only [hn2, ↓reduceIte]
      have hsplitR : n = (n - 1) + 1 := by omega
      rw [hsplitR, countTo]
      have hlast : (!isL1Bool (f (n - 1)) && isL1Bool (f (n - 1 + 1))) = true := by
        rw [hmid (n - 1) (by omega) (by omega), show n - 1 + 1 = n by omega, hn]
        rfl
      have hpre : countTo (n - 1) (fun i => !isL1Bool (f i) && isL1Bool (f (i + 1))) = 0 :=
        countTo_zero_of_false fun i hi => by
          rw [hmid (i + 1) (by omega) (by omega)]; simp
      rw [hpre, hlast]; rfl
    · simp only [hn2, ↓reduceIte]
      have hn1 : n = 1 := by omega
      rw [hn1]
      simp only [countTo, Nat.zero_add, h0, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]

/-- Over `d` consecutive `Phi`-steps starting at `x ∈ L₁(k)` (spanning `M = cycleM d k`
    odd Collatz steps), the counts of `L₁` visits and transitions match `h` and `r`. -/
theorem chain_L1_counts : ∀ d k x : Nat, InLayer 1 k x →
    let M := cycleM d k
    let f (i : Nat) := iter collatzOdd i x
    countTo M (fun i => isL1Bool (f i)) = cycleHigherCount d k + cycleL1Count d k ∧
    countTo M (fun i => isL1Bool (f i) && isL1Bool (f (i + 1))) = cycleL1Count d k ∧
    countTo M (fun i => isL1Bool (f i) && !isL1Bool (f (i + 1))) = cycleHigherCount d k ∧
    countTo M (fun i => !isL1Bool (f i) && isL1Bool (f (i + 1))) = cycleHigherCount d k := by
  intro d
  induction d with
  | zero =>
    intro k x _
    simp [cycleM, cycleHigherCount, cycleL1Count, countTo]
  | succ d ih =>
    intro k x hx
    have hstep := one_Phi_step_counts hx
    have hx' : InLayer 1 (Phi k) (iter collatzOdd (PhiSteps k) x) := Phi_hits_L1 hx
    have htail := ih (Phi k) (iter collatzOdd (PhiSteps k) x) hx'
    have hshift : ∀ j, iter collatzOdd (PhiSteps k + j) x =
        iter collatzOdd j (iter collatzOdd (PhiSteps k) x) := fun j => iter_add collatzOdd (PhiSteps k) j x
    have hshift1 : ∀ j, iter collatzOdd (PhiSteps k + j + 1) x =
        iter collatzOdd (j + 1) (iter collatzOdd (PhiSteps k) x) := fun j => by
      rw [Nat.add_assoc, iter_add]
    have hpos : PhiSteps k ≥ 1 := PhiSteps_pos k
    dsimp only [cycleM, cycleHigherCount, cycleL1Count]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [countTo_add, hstep.1]
      have hc : countTo (cycleM d (Phi k)) (fun i => isL1Bool (iter collatzOdd (PhiSteps k + i) x)) =
          countTo (cycleM d (Phi k)) (fun i => isL1Bool (iter collatzOdd i (iter collatzOdd (PhiSteps k) x))) :=
        countTo_congr fun i _ => by rw [hshift]
      rw [hc, htail.1]
      by_cases h1 : PhiSteps k = 1
      · simp [h1]; omega
      · have h2 : PhiSteps k ≥ 2 := by omega
        simp [h1, h2]; omega
    · rw [countTo_add, hstep.2.1]
      have hc : countTo (cycleM d (Phi k)) (fun i =>
            isL1Bool (iter collatzOdd (PhiSteps k + i) x) &&
            isL1Bool (iter collatzOdd (PhiSteps k + i + 1) x)) =
          countTo (cycleM d (Phi k)) (fun i =>
            isL1Bool (iter collatzOdd i (iter collatzOdd (PhiSteps k) x)) &&
            isL1Bool (iter collatzOdd (i + 1) (iter collatzOdd (PhiSteps k) x))) :=
        countTo_congr fun i _ => by rw [hshift, hshift1]
      rw [hc, htail.2.1]
    · rw [countTo_add, hstep.2.2.1]
      have hc : countTo (cycleM d (Phi k)) (fun i =>
            isL1Bool (iter collatzOdd (PhiSteps k + i) x) &&
            !isL1Bool (iter collatzOdd (PhiSteps k + i + 1) x)) =
          countTo (cycleM d (Phi k)) (fun i =>
            isL1Bool (iter collatzOdd i (iter collatzOdd (PhiSteps k) x)) &&
            !isL1Bool (iter collatzOdd (i + 1) (iter collatzOdd (PhiSteps k) x))) :=
        countTo_congr fun i _ => by rw [hshift, hshift1]
      rw [hc, htail.2.2.1]
    · rw [countTo_add, hstep.2.2.2]
      have hc : countTo (cycleM d (Phi k)) (fun i =>
            !isL1Bool (iter collatzOdd (PhiSteps k + i) x) &&
            isL1Bool (iter collatzOdd (PhiSteps k + i + 1) x)) =
          countTo (cycleM d (Phi k)) (fun i =>
            !isL1Bool (iter collatzOdd i (iter collatzOdd (PhiSteps k) x)) &&
            isL1Bool (iter collatzOdd (i + 1) (iter collatzOdd (PhiSteps k) x))) :=
        countTo_congr fun i _ => by rw [hshift, hshift1]
      rw [hc, htail.2.2.2]

/-- Periodic indexing helper: if `iter collatzOdd M x = x`, then `i % M` gives the same
    orbit element as `i`. -/
theorem iter_mod_of_cycle {M x : Nat} (_hM : M ≥ 1) (hcyc : iter collatzOdd M x = x) :
    ∀ n : Nat, iter collatzOdd (n % M) x = iter collatzOdd n x := by
  intro n
  have hdiv : M * (n / M) + n % M = n := Nat.div_add_mod n M
  have hmul : ∀ q : Nat, iter collatzOdd (M * q) x = x := by
    intro q
    induction q with
    | zero => simp [iter]
    | succ q ih =>
      rw [Nat.mul_succ, iter_add, ih, hcyc]
  calc iter collatzOdd (n % M) x
      = iter collatzOdd (n % M) (iter collatzOdd (M * (n / M)) x) := by rw [hmul]
    _ = iter collatzOdd (M * (n / M) + n % M) x := (iter_add collatzOdd _ _ x).symm
    _ = iter collatzOdd n x := by rw [hdiv]

/-- **Proposition 12(b) (Reading `h` and `r` from the Cyclic Parity String)**:
    Along an odd Collatz cycle `iter collatzOdd M x = x` with `x ∈ L₁(k)` and
    `M = cycleM d k`, the cyclic counts of `L₁` visits, `L₁ × L₁` pairs, and
    `L₁ × L_{≥2}` (and `L_{≥2} × L₁`) transitions equal `h + r`, `r`, and `h`. -/
theorem cycle_L1_counts {d k x : Nat} (hd : d ≥ 1) (hx : InLayer 1 k x)
    (hcyc : iter collatzOdd (cycleM d k) x = x) :
    let M := cycleM d k
    let f (i : Nat) := iter collatzOdd i x
    countTo M (fun i => isL1Bool (f i)) = cycleHigherCount d k + cycleL1Count d k ∧
    countTo M (fun i => isL1Bool (f i) && isL1Bool (f ((i + 1) % M))) = cycleL1Count d k ∧
    countTo M (fun i => isL1Bool (f i) && !isL1Bool (f ((i + 1) % M))) = cycleHigherCount d k ∧
    countTo M (fun i => !isL1Bool (f i) && isL1Bool (f ((i + 1) % M))) = cycleHigherCount d k := by
  intro M f
  have hM : M ≥ 1 := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have := PhiSteps_pos k
    change PhiSteps k + cycleM d' (Phi k) ≥ 1; omega
  have hch := chain_L1_counts d k x hx
  have hmod : ∀ i, f ((i + 1) % M) = f (i + 1) := fun i => iter_mod_of_cycle hM hcyc (i + 1)
  refine ⟨hch.1, ?_, ?_, ?_⟩
  · rw [← hch.2.1]; exact countTo_congr fun i _ => by rw [hmod]
  · rw [← hch.2.2.1]; exact countTo_congr fun i _ => by rw [hmod]
  · rw [← hch.2.2.2]; exact countTo_congr fun i _ => by rw [hmod]

/-! ### 4. Comparison with Simons–de Weger Peak Count `m` (Part c) -/

/-- Simons–de Weger peak count `m = |{i < M : z_i ≥ 1}|` along the odd cycle. -/
def sdwPeakCount (M x : Nat) : Nat :=
  countTo M (fun i => decide (zeroRunLen (iter collatzOdd i x) ≥ 1))

/-- **Proposition 12(c) (Comparison with Simons–de Weger)**:
    Along any odd Collatz cycle `iter collatzOdd M x = x` corresponding to a `d`-step
    `Phi`-cycle (`M = cycleM d k`, `h = cycleHigherCount d k`, `r = cycleL1Count d k`),
    the Simons–de Weger peak count `m = sdwPeakCount M x` satisfies
    `h ≤ m`, `h + r ≤ 2 * m` (equivalently `⌈(h + r) / 2⌉ ≤ m`), and `m ≤ 2 * h + r`. -/
theorem cycle_sdw_peak_bounds {d k x : Nat} (hd : d ≥ 1) (hx : InLayer 1 k x)
    (hcyc : iter collatzOdd (cycleM d k) x = x) :
    let M := cycleM d k
    let h := cycleHigherCount d k
    let r := cycleL1Count d k
    let m := sdwPeakCount M x
    h ≤ m ∧ h + r ≤ 2 * m ∧ m ≤ 2 * h + r := by
  intro M h r m
  have hM : M ≥ 1 := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have := PhiSteps_pos k
    change PhiSteps k + cycleM d' (Phi k) ≥ 1; omega
  have hcnt := cycle_L1_counts hd hx hcyc
  let f (i : Nat) := iter collatzOdd i x
  let P (i : Nat) : Bool := decide (zeroRunLen (f i) ≥ 1)
  let S (i : Nat) : Bool := isL1Bool (f i)
  have hmod : ∀ n, f (n % M) = f n := fun n => iter_mod_of_cycle hM hcyc n
  have hC : ∀ i, collatzOdd (f i) = f ((i + 1) % M) := fun i => by
    rw [hmod]; exact (iter_succ_right collatzOdd i x).symm
  have hC2 : ∀ i, collatzOdd (f ((i + 1) % M)) = f ((i + 2) % M) := fun i => by
    rw [hmod, hmod]; exact (iter_succ_right collatzOdd (i + 1) x).symm
  -- Helper: previous index `(i + (M - 1)) % M` satisfies `((prev i) + 1) % M = i` for `i < M`.
  have hprev_succ : ∀ i < M, ((i + (M - 1)) % M + 1) % M = i := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M), show M - 1 + 1 = M by omega,
        Nat.mod_self]
    · have : i + (M - 1) = M + (i - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i - 1 < M),
        show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
  have hm_eq : countTo M P = m := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Proof of `h ≤ m`:
    let E (i : Nat) : Bool := !S i && S ((i + 1) % M)
    have hE : countTo M E = h := hcnt.2.2.2
    have hpartE := countTo_partition M E (fun i => P ((i + 1) % M))
    have hpartP := countTo_partition M P (fun j => S ((j + (M - 1)) % M))
    -- Bound E₁ by `countTo M (fun j => P j && !S (prev j))` via +1 shift:
    have hE1 : countTo M (fun i => E i && P ((i + 1) % M)) ≤
        countTo M (fun j => P j && !S ((j + (M - 1)) % M)) := by
      rw [← countTo_shift_one hM (fun j => P j && !S ((j + (M - 1)) % M))]
      apply countTo_mono
      intro i hi h1
      have hprev : ((i + 1) % M + (M - 1)) % M = i := by
        by_cases hlt : i + 1 < M
        · rw [Nat.mod_eq_of_lt hlt, show i + 1 + (M - 1) = M + i by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hi]
        · have : i + 1 = M := by omega
          rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hprev]
      simp only [E, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.2, h1.1.1⟩
    -- Bound E₂ by `countTo M (fun j => P j && S (prev j))` via +2 shift:
    have hE2 : countTo M (fun i => E i && !P ((i + 1) % M)) ≤
        countTo M (fun j => P j && S ((j + (M - 1)) % M)) := by
      have hsh2 : countTo M (fun i => P ((i + 2) % M) && S ((((i + 2) % M) + (M - 1)) % M)) =
          countTo M (fun j => P j && S ((j + (M - 1)) % M)) := by
        rw [← countTo_shift_one hM (fun j => P j && S ((j + (M - 1)) % M))]
        rw [← countTo_shift_one hM (fun j => P ((j + 1) % M) && S (((j + 1) % M + (M - 1)) % M))]
        apply countTo_congr
        intro i _
        have hadd : ((i + 1) % M + 1) % M = (i + 2) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega]
        rw [hadd]
      rw [← hsh2]
      apply countTo_mono
      intro i _ h2
      have hprev2 : ((i + 2) % M + (M - 1)) % M = (i + 1) % M := by
        have hlt1 : (i + 1) % M < M := Nat.mod_lt _ (by omega)
        have h1 : (i + 2) % M = ((i + 1) % M + 1) % M := by
          rw [show i + 2 = (i + 1) + 1 by omega, Nat.add_mod (i + 1) 1 M,
            Nat.add_mod ((i + 1) % M) 1 M, Nat.mod_mod]
        rw [h1]
        by_cases hlt : (i + 1) % M + 1 < M
        · rw [Nat.mod_eq_of_lt hlt, show (i + 1) % M + 1 + (M - 1) = M + (i + 1) % M by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
        · have heq : (i + 1) % M + 1 = M := by omega
          rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hprev2]
      simp only [E, P, S, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h2 ⊢
      have hS1 : isL1Bool (f ((i + 1) % M)) = true := h2.1.2
      have hz1 : zeroRunLen (f ((i + 1) % M)) = 0 := by omega
      unfold isL1Bool at hS1
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hz1] at hS1
      rcases hS1 with hcontra | hge2
      · omega
      · rw [hC2 i] at hge2
        exact ⟨by omega, h2.1.2⟩
    omega
  · -- (2) Proof of `h + r ≤ 2 * m`:
    have hS : countTo M S = h + r := hcnt.1
    have hpartS := countTo_partition M S P
    have hS1 : countTo M (fun i => S i && P i) ≤ countTo M P :=
      countTo_mono fun i _ h1 => (Bool.and_eq_true _ _).mp h1 |>.2
    have hS0 : countTo M (fun i => S i && !P i) ≤ countTo M P := by
      rw [← countTo_shift_one hM P]
      apply countTo_mono
      intro i _ h0
      simp only [S, P, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h0 ⊢
      have hz0 : zeroRunLen (f i) = 0 := by omega
      have hSi := h0.1
      unfold isL1Bool at hSi
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hz0] at hSi
      rcases hSi with hcontra | hge2
      · omega
      · rw [hC i] at hge2; omega
    omega
  · -- (3) Proof of `m ≤ 2 * h + r`:
    have hpartP := countTo_partition M P S
    have hPS : countTo M (fun i => P i && S i) ≤ h + r := by
      have hS : countTo M S = h + r := hcnt.1
      rw [← hS]
      exact countTo_mono fun i _ h1 => (Bool.and_eq_true _ _).mp h1 |>.2
    have hPnotS : countTo M (fun i => P i && !S i) ≤ h := by
      have hH : countTo M (fun i => S i && !S ((i + 1) % M)) = h := hcnt.2.2.1
      rw [← hH]
      rw [← countTo_shift_prev hM (fun i => S i && !S ((i + 1) % M))]
      apply countTo_mono
      intro i hi h1
      rw [hprev_succ i hi]
      simp only [P, S, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1 ⊢
      have hnotL1 := h1.2
      have hz_ge1 : zeroRunLen (f i) ≥ 1 := h1.1
      have hz_even : zeroRunLen (f i) % 2 = 0 := by
        by_cases hodd : zeroRunLen (f i) % 2 = 1
        · exfalso
          have hL1 : isL1Bool (f i) = true := by
            unfold isL1Bool; simp [hodd]
          rw [hL1] at hnotL1; cases hnotL1
        · omega
      have hz_ge2 : zeroRunLen (f i) ≥ 2 := by omega
      have hprevL1 : isL1Bool (f ((i + (M - 1)) % M)) = true := by
        unfold isL1Bool
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        right
        rw [hC ((i + (M - 1)) % M), hprev_succ i hi]
        exact hz_ge2
      exact ⟨hprevL1, hnotL1⟩
    omega

end CollatzLean
