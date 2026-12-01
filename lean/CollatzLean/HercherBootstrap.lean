import CollatzLean.GeneralHCycles

/-!
# CollatzLean.HercherBootstrap

Formalization of **Theorem 43 (Arc-Partition Mixed $(x_{\min}, y)$ Cycle Bound)** and
**Theorem 44 (8-Round Hercher Bootstrap Elimination for All $h \le 88$)**:

Adapting Hercher's (2023) Theorem 21 + Lemma 22 iterative bootstrap to our $h$-cycle
framework (where all $r$ of the $L_1$ steps drop out of the cycle product completely):

1. **Arc-Partition Weight Convexity (`arcWeight_convex`, `arcWeight_mono_comb`)**:
   For `arcWeight h2 L = 17 ^ (h2 - L) * (27 ^ L - 17 ^ L)` (`1 ≤ L ≤ h2`),
   `arcWeight h2 a + arcWeight h2 c ≤ arcWeight h2 (a + c - 1) + arcWeight h2 1`.
2. **Good / Bad Step Classification & Arc-Partition Depth Bound (`bad_steps_depth_bound`)**:
   Fix a threshold `y ≥ 2`. A higher-layer step `k0` is *good* if either `PhiSteps k0 ≥ y`
   or some forward visit on the cycle couples back to `k0` with `2^(y-1) * 3^Q ≤ 2^T - 2^(Q+1)`.
   Partitioning the cycle at its `b` bad steps and applying `pigeonhole_no_coupling` on
   each arc proves that if `((27^h2 - 17^h2) + 10 * 17^(h2-1) * b_max) * y ≤ 10 * 17^(h2-1) * N`
   and `h ≤ h2 + b_max`, then at most `b_max` higher-layer steps can be bad.
3. **Theorem 43 (`Phi_cycle_bad_visit_bound`)**:
   For every non-trivial `d`-floor cycle with `OrbitOddLowerBound xmin d k`,
   `h = cycleHigherCount d k ≤ h2 + b_max`, and the above depth inequality:
   `2^F.a * xmin^b_max * (2^(y-1) - 1)^h < 3^M * (xmin + 2)^b_max * (2^(y-1))^h`.
4. **Theorem 44 (`no_cycle_h_le_88_of_barina_rhin`)**:
   Iterating Theorem 43 through 8 continued-fraction bootstrap rounds (Hercher Lemma 22)
   under Barina's `x_min ≥ 2^71` pushes the lower bound on `M` from `7.2057e10` through
   `1.8820e15`, `3.9756e17`, `4.6403e18`, `2.7444e19`, `7.7692e19`, `2.0563e20` to
   `5.2254e24 > M_max(88) ≈ 1.8933e21`, eliminating **all** non-trivial cycles with
   `1 ≤ h ≤ 88` (for arbitrarily many `L₁` steps / arbitrarily large `m_SdW`).
-/

namespace CollatzLean

/-! ### 1. Pure-`Nat` Convexity of the Arc Weight `17^(h2 - L) * (27^L - 17^L)` -/

/-- Pure-integer weight of a bad-step arc containing `L` higher-layer visits,
    scaled by `17^(h2 - L)` so all arcs share the common denominator `17^h2`. -/
def arcWeight (h2 L : Nat) : Nat :=
  17 ^ (h2 - L) * (27 ^ L - 17 ^ L)

theorem arcWeight_one {h2 : Nat} (_hh2 : h2 ≥ 1) :
    arcWeight h2 1 = 10 * 17 ^ (h2 - 1) := by
  unfold arcWeight
  simp only [Nat.pow_one]
  omega

theorem arcWeight_self (h2 : Nat) :
    arcWeight h2 h2 = 27 ^ h2 - 17 ^ h2 := by
  unfold arcWeight
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]

/-- Auxiliary: `17^k ≤ 27^k` for all `k`. -/
private theorem pow17_le_pow27 (k : Nat) : 17 ^ k ≤ 27 ^ k :=
  Nat.pow_le_pow_left (by decide : 17 ≤ 27) k

/-- **Arc-Weight Convexity**: for `a ≥ 1`, `c ≥ 1`, `a + c - 1 ≤ h2`,
    `arcWeight h2 a + arcWeight h2 c ≤ arcWeight h2 (a + c - 1) + arcWeight h2 1`. -/
theorem arcWeight_convex {h2 a c : Nat} (ha : a ≥ 1) (hc : c ≥ 1) (hac : a + c - 1 ≤ h2) :
    arcWeight h2 a + arcWeight h2 c ≤ arcWeight h2 (a + c - 1) + arcWeight h2 1 := by
  -- Expand each term as `17^(h2 - L) * 27^L - 17^h2`:
  have hexp : ∀ L, L ≤ h2 →
      arcWeight h2 L + 17 ^ h2 = 17 ^ (h2 - L) * 27 ^ L := by
    intro L hL
    unfold arcWeight
    rw [Nat.mul_sub]
    have h17eq : 17 ^ (h2 - L) * 17 ^ L = 17 ^ h2 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hle : 17 ^ (h2 - L) * 17 ^ L ≤ 17 ^ (h2 - L) * 27 ^ L :=
      Nat.mul_le_mul_left _ (pow17_le_pow27 L)
    rw [h17eq] at hle ⊢
    omega
  -- Reduce to `17^(h2-a)*27^a + 17^(h2-c)*27^c ≤ 17^(h2-(a+c-1))*27^(a+c-1) + 17^(h2-1)*27`.
  have he1 := hexp a (by omega)
  have he2 := hexp c (by omega)
  have he3 := hexp (a + c - 1) hac
  have he4 := hexp 1 (by omega)
  -- Factor out `27 * 17^(h2 - (a + c - 1))`:
  let m := h2 - (a + c - 1)
  let A1 := 27 ^ (a - 1)
  let B1 := 17 ^ (a - 1)
  let A2 := 27 ^ (c - 1)
  let B2 := 17 ^ (c - 1)
  have hBA1 : B1 ≤ A1 := pow17_le_pow27 (a - 1)
  have hBA2 : B2 ≤ A2 := pow17_le_pow27 (c - 1)
  -- `(A1 - B1) * (A2 - B2) ≥ 0` expressed without subtraction:
  -- `A1 * B2 + B1 * A2 ≤ A1 * A2 + B1 * B2`.
  have hprod : A1 * B2 + B1 * A2 ≤ A1 * A2 + B1 * B2 := by
    have hsub1 : (A1 - B1) * B2 ≤ (A1 - B1) * A2 := Nat.mul_le_mul_left _ hBA2
    rw [Nat.sub_mul, Nat.sub_mul] at hsub1
    have hl1 : B1 * B2 ≤ A1 * B2 := Nat.mul_le_mul_right _ hBA1
    have hl2 : B1 * A2 ≤ A1 * A2 := Nat.mul_le_mul_right _ hBA1
    omega
  have hscaled := Nat.mul_le_mul_left (27 * 17 ^ m) hprod
  rw [Nat.mul_add, Nat.mul_add] at hscaled
  -- Match the four products:
  have eA : 27 * 17 ^ m * (A1 * B2) = 17 ^ (h2 - a) * 27 ^ a := by
    have h27 : 27 * A1 = 27 ^ a := by
      dsimp only [A1]; conv => rhs; rw [show a = (a - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h17 : 17 ^ m * B2 = 17 ^ (h2 - a) := by
      dsimp only [m, B2]; rw [← Nat.pow_add]; congr 1; omega
    calc 27 * 17 ^ m * (A1 * B2) = (17 ^ m * B2) * (27 * A1) := by ac_rfl
      _ = 17 ^ (h2 - a) * 27 ^ a := by rw [h17, h27]
  have eC : 27 * 17 ^ m * (B1 * A2) = 17 ^ (h2 - c) * 27 ^ c := by
    have h27 : 27 * A2 = 27 ^ c := by
      dsimp only [A2]; conv => rhs; rw [show c = (c - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h17 : 17 ^ m * B1 = 17 ^ (h2 - c) := by
      dsimp only [m, B1]; rw [← Nat.pow_add]; congr 1; omega
    calc 27 * 17 ^ m * (B1 * A2) = (17 ^ m * B1) * (27 * A2) := by ac_rfl
      _ = 17 ^ (h2 - c) * 27 ^ c := by rw [h17, h27]
  have eAC : 27 * 17 ^ m * (A1 * A2) = 17 ^ (h2 - (a + c - 1)) * 27 ^ (a + c - 1) := by
    have h27 : 27 * (A1 * A2) = 27 ^ (a + c - 1) := by
      dsimp only [A1, A2]
      rw [← Nat.pow_add]
      conv => rhs; rw [show a + c - 1 = (a - 1 + (c - 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc 27 * 17 ^ m * (A1 * A2) = 17 ^ m * (27 * (A1 * A2)) := by ac_rfl
      _ = 17 ^ (h2 - (a + c - 1)) * 27 ^ (a + c - 1) := by rw [h27]
  have e1 : 27 * 17 ^ m * (B1 * B2) = 17 ^ (h2 - 1) * 27 ^ 1 := by
    have h17 : 17 ^ m * (B1 * B2) = 17 ^ (h2 - 1) := by
      dsimp only [m, B1, B2]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    calc 27 * 17 ^ m * (B1 * B2) = (17 ^ m * (B1 * B2)) * 27 := by ac_rfl
      _ = 17 ^ (h2 - 1) * 27 ^ 1 := by rw [h17, Nat.pow_one]
  rw [eA, eC, eAC, e1] at hscaled
  omega

/-- Monotonicity: for `1 ≤ L < h2`, `arcWeight h2 L + arcWeight h2 1 ≤ arcWeight h2 (L + 1)`. -/
theorem arcWeight_step_ge {h2 L : Nat} (hL1 : L ≥ 1) (hLt : L < h2) :
    arcWeight h2 L + arcWeight h2 1 ≤ arcWeight h2 (L + 1) := by
  have he1 : arcWeight h2 L + 17 ^ h2 = 17 ^ (h2 - L) * 27 ^ L := by
    unfold arcWeight; rw [Nat.mul_sub]
    have e : 17 ^ (h2 - L) * 17 ^ L = 17 ^ h2 := by rw [← Nat.pow_add]; congr 1; omega
    have hle : 17 ^ (h2 - L) * 17 ^ L ≤ 17 ^ (h2 - L) * 27 ^ L :=
      Nat.mul_le_mul_left _ (pow17_le_pow27 L)
    rw [e] at hle ⊢; omega
  have he2 : arcWeight h2 (L + 1) + 17 ^ h2 = 17 ^ (h2 - (L + 1)) * 27 ^ (L + 1) := by
    unfold arcWeight; rw [Nat.mul_sub]
    have e : 17 ^ (h2 - (L + 1)) * 17 ^ (L + 1) = 17 ^ h2 := by rw [← Nat.pow_add]; congr 1; omega
    have hle : 17 ^ (h2 - (L + 1)) * 17 ^ (L + 1) ≤ 17 ^ (h2 - (L + 1)) * 27 ^ (L + 1) :=
      Nat.mul_le_mul_left _ (pow17_le_pow27 (L + 1))
    rw [e] at hle ⊢; omega
  have hdiff : 17 ^ (h2 - (L + 1)) * 27 ^ (L + 1) =
      17 ^ (h2 - L) * 27 ^ L + 10 * 17 ^ (h2 - (L + 1)) * 27 ^ L := by
    have e1 : 17 ^ (h2 - L) = 17 * 17 ^ (h2 - (L + 1)) := by
      conv => lhs; rw [show h2 - L = (h2 - (L + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have e2 : 27 ^ (L + 1) = 27 * 27 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [e1, e2]
    have c1 : 17 ^ (h2 - (L + 1)) * (27 * 27 ^ L) = 27 * (17 ^ (h2 - (L + 1)) * 27 ^ L) := by ac_rfl
    have c2 : 17 * 17 ^ (h2 - (L + 1)) * 27 ^ L = 17 * (17 ^ (h2 - (L + 1)) * 27 ^ L) := by ac_rfl
    have c3 : 10 * 17 ^ (h2 - (L + 1)) * 27 ^ L = 10 * (17 ^ (h2 - (L + 1)) * 27 ^ L) := by ac_rfl
    omega
  have hge : arcWeight h2 1 ≤ 10 * 17 ^ (h2 - (L + 1)) * 27 ^ L := by
    rw [arcWeight_one (by omega)]
    have h17 : 17 ^ (h2 - 1) = 17 ^ (h2 - (L + 1)) * 17 ^ L := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h17, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (pow17_le_pow27 L)
  omega

/-- For `1 ≤ c ≤ h2`, `arcWeight h2 c + (h2 - c) * arcWeight h2 1 ≤ arcWeight h2 h2`. -/
theorem arcWeight_le_self_sub {h2 : Nat} :
    ∀ k c : Nat, c ≥ 1 → c + k = h2 →
      arcWeight h2 c + k * arcWeight h2 1 ≤ arcWeight h2 h2 := by
  intro k
  induction k with
  | zero =>
    intro c _ hc
    have hce : c = h2 := by omega
    subst hce; simp
  | succ k ih =>
    intro c hc1 hck
    have hstep := arcWeight_step_ge hc1 (by omega : c < h2)
    have hih := ih (c + 1) (by omega) (by omega)
    rw [Nat.succ_mul]
    omega

/-- Combined upper bound on `arcWeight h2 (h - b + 1) + (b - 1) * arcWeight h2 1`:
    for `1 ≤ h ≤ h2 + b_max`, `h2 ≥ 1`, `b ≥ b_max + 1`, and `b ≤ h`:
    `arcWeight h2 (h - b + 1) + (b - 1) * arcWeight h2 1 ≤ (27^h2 - 17^h2) + 10 * 17^(h2 - 1) * b_max`. -/
theorem arcWeight_mono_comb {h2 b_max h b : Nat} (hh2 : h2 ≥ 1)
    (hh_le : h ≤ h2 + b_max) (hb_ge : b ≥ b_max + 1) (hb_le : b ≤ h) :
    arcWeight h2 (h - b + 1) + (b - 1) * arcWeight h2 1 ≤
      (27 ^ h2 - 17 ^ h2) + 10 * 17 ^ (h2 - 1) * b_max := by
  have hc_le : h - b + 1 ≤ h2 := by omega
  have h1 := arcWeight_le_self_sub (h2 := h2) (h2 - (h - b + 1)) (h - b + 1) (by omega) (by omega)
  rw [arcWeight_self] at h1
  rw [arcWeight_one hh2] at h1 ⊢
  -- Note `(b - 1) ≤ (h2 - (h - b + 1)) + b_max` since `h ≤ h2 + b_max`!
  have hcnt : b - 1 ≤ (h2 - (h - b + 1)) + b_max := by omega
  have hmul : (b - 1) * (10 * 17 ^ (h2 - 1)) ≤
      ((h2 - (h - b + 1)) + b_max) * (10 * 17 ^ (h2 - 1)) :=
    Nat.mul_le_mul_right _ hcnt
  rw [Nat.add_mul] at hmul
  have hcomm : b_max * (10 * 17 ^ (h2 - 1)) = 10 * 17 ^ (h2 - 1) * b_max := Nat.mul_comm _ _
  omega

/-! ### 2. Good / Bad Higher-Layer Steps and Arc-Partition Depth Bound -/

/-- A higher-layer step `k0` (`PhiSteps k0 ≥ 2`) on a `d`-floor cycle is *good* at
    threshold `y` if either `PhiSteps k0 ≥ y` or some forward visit `m < d - 1`
    achieves valley coupling with `2^(y - 1) * 3^Q ≤ 2^T - 2^(Q + 1)`. -/
def IsGoodStep (d k0 y : Nat) : Prop :=
  PhiSteps k0 ≥ y ∨
    ∃ m, m < d - 1 ∧
      PhiSteps (iter Phi m (Phi k0)) ≥ 2 ∧
      2 ^ (y - 1) * 3 ^ (PhiSteps k0 +
          (cycleHigherDepthSum m (Phi k0) - cycleHigherCount m (Phi k0))) ≤
        2 ^ (PhiSteps k0 +
            (cycleHigherDepthSum m (Phi k0) - cycleHigherCount m (Phi k0)) +
            PhiSteps (iter Phi m (Phi k0))) -
          2 ^ (PhiSteps k0 +
            (cycleHigherDepthSum m (Phi k0) - cycleHigherCount m (Phi k0)) + 1)

/-- A step `k0` is *bad* at threshold `y` if it is a higher-layer step that is not good. -/
def IsBadStep (d k0 y : Nat) : Prop :=
  PhiSteps k0 ≥ 2 ∧ ¬ IsGoodStep d k0 y

/-- Number of bad steps along `r` steps of `Phi` starting at `u`. -/
noncomputable def cycleBadCount (d y : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, u =>
    (by classical exact if IsBadStep d u y then 1 else 0) + cycleBadCount d y r (Phi u)

theorem cycleBadCount_eq_orbitSum (d y r u : Nat) :
    cycleBadCount d y r u =
      orbitSum (fun v => by classical exact if IsBadStep d v y then 1 else 0) r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih => simp only [cycleBadCount, orbitSum, ih]

theorem cycleBadCount_le_higherCount (d y : Nat) : ∀ r u : Nat,
    cycleBadCount d y r u ≤ cycleHigherCount r u := by
  intro r
  induction r with
  | zero => intro u; simp [cycleBadCount, cycleHigherCount]
  | succ r ih =>
    intro u
    have hih := ih (Phi u)
    change (by classical exact if IsBadStep d u y then 1 else 0) + cycleBadCount d y r (Phi u) ≤
      (if PhiSteps u ≥ 2 then 1 else 0) + cycleHigherCount r (Phi u)
    classical
    by_cases hb : IsBadStep d u y
    · have hh : PhiSteps u ≥ 2 := hb.1
      simp only [hb, hh, ↓reduceIte]; omega
    · simp only [hb, ↓reduceIte]
      by_cases hh : PhiSteps u ≥ 2 <;> simp only [hh, ↓reduceIte] <;> omega

/-- If `IsGoodStep d k0 y`, then `k0` satisfies the uniform drop bound at threshold `y`. -/
theorem good_step_drop {d k0 y : Nat} (hn0 : PhiSteps k0 ≥ 2) (hy : y ≥ 2)
    (hgood : IsGoodStep d k0 y) :
    ∃ p : ReverseMap, Achievable p ∧
      p.m = PhiSteps k0 ∧
      p.InDomain ((Phi k0 : Nat) : Int) ∧
      p.eval ((Phi k0 : Nat) : Int) = (k0 : Int) ∧
      (2 ^ (y - 1) - 1) * (2 ^ p.a * Phi k0) < 2 ^ (y - 1) * (3 ^ p.m * k0) := by
  rcases (Ln_reverse_complete hn0 (Phi k0) k0).mp ⟨rfl, rfl⟩ with ⟨t, d1, hd1, hlin⟩
  let p := higherReverseMap (PhiSteps k0) t d1
  have hpA : Achievable p := Achievable.primLn hn0 hd1
  have hpDom : p.InDomain ((Phi k0 : Nat) : Int) := by
    simp only [ReverseMap.InDomain, p, higherReverseMap]
    refine ⟨(k0 : Int), ?_⟩
    have h2a : 2 ^ (PhiSteps k0 + 1 + d1 + 2 * t) = 2 ^ (PhiSteps k0 + 1 + d1) * 4 ^ t := by
      have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    rw [h2a]; omega
  have hpEv : p.eval ((Phi k0 : Nat) : Int) = (k0 : Int) := by
    simp only [ReverseMap.eval, p, higherReverseMap]
    have h2a : 2 ^ (PhiSteps k0 + 1 + d1 + 2 * t) = 2 ^ (PhiSteps k0 + 1 + d1) * 4 ^ t := by
      have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4, Nat.pow_add]
    rw [h2a]
    have h3ne : ((3 ^ PhiSteps k0 : Nat) : Int) ≠ 0 := by
      have : 0 < 3 ^ PhiSteps k0 := Nat.pow_pos (by decide : 0 < 3); omega
    rw [← hlin, Int.mul_ediv_cancel_left (k0 : Int) h3ne]
  refine ⟨p, hpA, rfl, hpDom, hpEv, ?_⟩
  have h2ym1_ge2 : 2 ^ (y - 1) ≥ 2 := by
    calc 2 = 2 ^ 1 := rfl
      _    ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rcases hgood with hn0_ge | ⟨m, _, hu_ge, hcouple⟩
  · -- Case 1: `PhiSteps k0 ≥ y`
    have hdrop := Ln_primitive_drop_bound hn0 (Phi_ge_arrivalKRes k0) hlin
    have hmono := pow2_sub_one_ratio_mono (k1 := y - 1) (k2 := PhiSteps k0 - 1) (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (PhiSteps k0 - 1) - 1)
    have h1 := Nat.mul_lt_mul_of_pos_left hdrop (show 0 < 2 ^ (y - 1) - 1 by omega)
    have h2 := Nat.mul_le_mul_right (3 ^ PhiSteps k0 * k0) hmono
    have eL : (2 ^ (PhiSteps k0 - 1) - 1) * ((2 ^ (y - 1) - 1) * (2 ^ p.a * Phi k0)) =
        (2 ^ (y - 1) - 1) * ((2 ^ (PhiSteps k0 - 1) - 1) * (2 ^ p.a * Phi k0)) := by ac_rfl
    have eM : (2 ^ (y - 1) - 1) * (2 ^ (PhiSteps k0 - 1) * (3 ^ PhiSteps k0 * k0)) =
        (2 ^ (y - 1) - 1) * 2 ^ (PhiSteps k0 - 1) * (3 ^ PhiSteps k0 * k0) := by ac_rfl
    have eR : 2 ^ (y - 1) * (2 ^ (PhiSteps k0 - 1) - 1) * (3 ^ PhiSteps k0 * k0) =
        (2 ^ (PhiSteps k0 - 1) - 1) * (2 ^ (y - 1) * (3 ^ PhiSteps k0 * k0)) := by ac_rfl
    change (2 ^ (PhiSteps k0 - 1) - 1) * ((2 ^ (y - 1) - 1) * (2 ^ p.a * Phi k0)) <
      (2 ^ (PhiSteps k0 - 1) - 1) * (2 ^ (y - 1) * (3 ^ PhiSteps k0 * k0))
    rw [eL, ← eR]
    exact Nat.lt_of_lt_of_le (by rw [← eM]; exact h1) h2
  · -- Case 2: Valley coupling at `m < d - 1`
    let u := iter Phi m (Phi k0)
    let P := cycleHigherDepthSum m (Phi k0) - cycleHigherCount m (Phi k0)
    let Q := PhiSteps k0 + P
    let T := Q + PhiSteps u
    change 2 ^ (y - 1) * 3 ^ Q ≤ 2 ^ T - 2 ^ (Q + 1) at hcouple
    have hprop : 3 ^ (P + 1) * Phi k0 ≥ 2 ^ P * (2 ^ (PhiSteps u - 1) - 1) := by
      have hb := backward_k_prop m (Phi k0)
      change 2 ^ P * u ≤ 3 ^ P * Phi k0 at hb
      have h3u := Ln_three_mul_k_ge hu_ge
      change 3 * u ≥ 2 ^ (PhiSteps u - 1) - 1 at h3u
      have h1 := Nat.mul_le_mul_left (2 ^ P) h3u
      have h2 := Nat.mul_le_mul_left 3 hb
      have e1 : 2 ^ P * (3 * u) = 3 * (2 ^ P * u) := by ac_rfl
      have e2 : 3 * (3 ^ P * Phi k0) = 3 ^ (P + 1) * Phi k0 := by rw [Nat.pow_succ]; ac_rfl
      omega
    have h3Q_pos : 0 < 3 ^ Q := Nat.pow_pos (by decide : 0 < 3)
    have hD_pos : 2 ^ T > 2 ^ (Q + 1) + 3 ^ Q := by
      have h1 : 2 ^ (y - 1) * 3 ^ Q ≥ 2 * 3 ^ Q := Nat.mul_le_mul_right _ h2ym1_ge2
      omega
    have hvc := valley_coupled_multi_step_bound hn0 hu_ge hd1 hprop hD_pos hlin
    let num := 2 ^ T - 2 ^ (Q + 1)
    let D := num - 3 ^ Q
    have hD_gt0 : 0 < D := by change 0 < 2 ^ T - 2 ^ (Q + 1) - 3 ^ Q; omega
    have hratio : (2 ^ (y - 1) - 1) * num ≤ 2 ^ (y - 1) * D := by
      have e1 : (2 ^ (y - 1) - 1) * num + num = 2 ^ (y - 1) * num := by
        rw [Nat.sub_mul, Nat.one_mul,
            Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
      have e2 : 2 ^ (y - 1) * D + 2 ^ (y - 1) * 3 ^ Q = 2 ^ (y - 1) * num := by
        rw [← Nat.mul_add]; congr 1
        change (2 ^ T - 2 ^ (Q + 1) - 3 ^ Q) + 3 ^ Q = 2 ^ T - 2 ^ (Q + 1); omega
      change 2 ^ (y - 1) * 3 ^ Q ≤ num at hcouple
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    have h1 := Nat.mul_lt_mul_of_pos_left hvc (show 0 < 2 ^ (y - 1) - 1 by omega)
    have h2 := Nat.mul_le_mul_right (3 ^ PhiSteps k0 * k0) hratio
    have eL : D * ((2 ^ (y - 1) - 1) * (2 ^ p.a * Phi k0)) =
        (2 ^ (y - 1) - 1) * (D * (2 ^ p.a * Phi k0)) := by ac_rfl
    have eM : (2 ^ (y - 1) - 1) * (num * (3 ^ PhiSteps k0 * k0)) =
        (2 ^ (y - 1) - 1) * num * (3 ^ PhiSteps k0 * k0) := by ac_rfl
    have eR : 2 ^ (y - 1) * D * (3 ^ PhiSteps k0 * k0) =
        D * (2 ^ (y - 1) * (3 ^ PhiSteps k0 * k0)) := by ac_rfl
    change D * ((2 ^ (y - 1) - 1) * (2 ^ p.a * Phi k0)) <
      D * (2 ^ (y - 1) * (3 ^ PhiSteps k0 * k0))
    rw [eL, ← eR]
    exact Nat.lt_of_lt_of_le (by rw [← eM]; exact h1) h2

/-- Single-arc bound: if `u` is a bad step and `1 ≤ len ≤ d` and `cycleHigherCount len u ≤ h2`,
    then `10 * 17^(h2 - 1) * cycleHigherDepthSum len u < arcWeight h2 (cycleHigherCount len u) * y`. -/
theorem bad_single_arc_bound {d y h2 len u : Nat} (hy : y ≥ 2)
    (hlen1 : len ≥ 1) (hlen_le : len ≤ d) (hbad : IsBadStep d u y)
    (hH_le : cycleHigherCount len u ≤ h2) :
    10 * 17 ^ (h2 - 1) * cycleHigherDepthSum len u <
      arcWeight h2 (cycleHigherCount len u) * y := by
  have hn0 : PhiSteps u ≥ 2 := hbad.1
  have hnotg : ¬ IsGoodStep d u y := hbad.2
  have hn0_lt : PhiSteps u < y := by
    rcases Nat.lt_or_ge (PhiSteps u) y with hlt | hge
    · exact hlt
    · exact False.elim (hnotg (Or.inl hge))
  have hfail : ∀ m, m < len - 1 →
      let v := iter Phi m (Phi u)
      PhiSteps v ≥ 2 →
      let Q := PhiSteps u + (cycleHigherDepthSum m (Phi u) - cycleHigherCount m (Phi u))
      let T := Q + PhiSteps v
      2 ^ T - 2 ^ (Q + 1) < 2 ^ (y - 1) * 3 ^ Q := by
    intro m hm v hv
    dsimp only at hv ⊢
    rcases Nat.lt_or_ge
        (2 ^ (PhiSteps u + (cycleHigherDepthSum m (Phi u) - cycleHigherCount m (Phi u)) +
            PhiSteps (iter Phi m (Phi u))) -
          2 ^ (PhiSteps u + (cycleHigherDepthSum m (Phi u) - cycleHigherCount m (Phi u)) + 1))
        (2 ^ (y - 1) * 3 ^ (PhiSteps u +
            (cycleHigherDepthSum m (Phi u) - cycleHigherCount m (Phi u)))) with
      hlt | hge
    · exact hlt
    · exact False.elim (hnotg (Or.inr ⟨m, by omega, hv, hge⟩))
  have hpig := pigeonhole_no_coupling u y hn0 hy hn0_lt (len - 1) hfail
  cases len with
  | zero => omega
  | succ len' =>
    simp only [Nat.add_sub_cancel] at hpig
    have hH_eq : cycleHigherCount (len' + 1) u = cycleHigherCount len' (Phi u) + 1 := by
      simp only [cycleHigherCount, hn0, ↓reduceIte]; omega
    have hN_eq : cycleHigherDepthSum (len' + 1) u =
        PhiSteps u + cycleHigherDepthSum len' (Phi u) := by
      simp only [cycleHigherDepthSum, hn0, ↓reduceIte]
    rw [hH_eq, hN_eq]
    have hH_le' : cycleHigherCount len' (Phi u) + 1 ≤ h2 := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hpig
      (Nat.pow_pos (by decide : 0 < 17) (n := h2 - (cycleHigherCount len' (Phi u) + 1)))
    have eL : 17 ^ (h2 - (cycleHigherCount len' (Phi u) + 1)) *
        (10 * 17 ^ cycleHigherCount len' (Phi u) *
          (PhiSteps u + cycleHigherDepthSum len' (Phi u))) =
        10 * 17 ^ (h2 - 1) * (PhiSteps u + cycleHigherDepthSum len' (Phi u)) := by
      have h17 : 17 ^ (h2 - (cycleHigherCount len' (Phi u) + 1)) *
          17 ^ cycleHigherCount len' (Phi u) = 17 ^ (h2 - 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      calc 17 ^ (h2 - (cycleHigherCount len' (Phi u) + 1)) *
            (10 * 17 ^ cycleHigherCount len' (Phi u) *
              (PhiSteps u + cycleHigherDepthSum len' (Phi u)))
          = 10 * (17 ^ (h2 - (cycleHigherCount len' (Phi u) + 1)) *
              17 ^ cycleHigherCount len' (Phi u)) *
              (PhiSteps u + cycleHigherDepthSum len' (Phi u)) := by ac_rfl
        _ = 10 * 17 ^ (h2 - 1) * (PhiSteps u + cycleHigherDepthSum len' (Phi u)) := by rw [h17]
    have eR : 17 ^ (h2 - (cycleHigherCount len' (Phi u) + 1)) *
        ((27 ^ (cycleHigherCount len' (Phi u) + 1) -
          17 ^ (cycleHigherCount len' (Phi u) + 1)) * y) =
        arcWeight h2 (cycleHigherCount len' (Phi u) + 1) * y := by
      unfold arcWeight; ac_rfl
    rw [eL, eR] at hmul
    exact hmul

/-- If `cycleBadCount d y len u ≥ 1`, there exists an index `i < len` where `iter Phi i u` is bad. -/
theorem exists_bad_index (d y : Nat) : ∀ len u : Nat,
    cycleBadCount d y len u ≥ 1 →
    ∃ i, i < len ∧ IsBadStep d (iter Phi i u) y := by
  intro len
  induction len with
  | zero => intro u h; simp [cycleBadCount] at h
  | succ len ih =>
    intro u h
    classical
    by_cases hb : IsBadStep d u y
    · exact ⟨0, by omega, by simpa [iter] using hb⟩
    · have htail : cycleBadCount d y len (Phi u) ≥ 1 := by
        change (if IsBadStep d u y then 1 else 0) + cycleBadCount d y len (Phi u) ≥ 1 at h
        simp only [hb, ↓reduceIte, Nat.zero_add] at h
        exact h
      rcases ih (Phi u) htail with ⟨i, hi, hbi⟩
      exact ⟨i + 1, by omega, by simpa [iter_succ] using hbi⟩

/-- **Arc-Partition Depth Bound** (by strong induction on `len`):
    Starting at any bad step `u`, along `1 ≤ len ≤ d` steps with `b = cycleBadCount d y len u`
    and `H = cycleHigherCount len u` satisfying `H - b + 1 ≤ h2`:
    `10 * 17^(h2 - 1) * cycleHigherDepthSum len u < (arcWeight h2 (H - b + 1) + (b - 1) * arcWeight h2 1) * y`. -/
theorem bad_steps_depth_bound {d y h2 : Nat} (hy : y ≥ 2) :
    ∀ len : Nat, ∀ u : Nat,
      1 ≤ len → len ≤ d → IsBadStep d u y →
      cycleHigherCount len u - cycleBadCount d y len u + 1 ≤ h2 →
      10 * 17 ^ (h2 - 1) * cycleHigherDepthSum len u <
        (arcWeight h2 (cycleHigherCount len u - cycleBadCount d y len u + 1) +
          (cycleBadCount d y len u - 1) * arcWeight h2 1) * y := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro u hlen1 hlen_le hbad hH_le
    classical
    have hb_ge1 : cycleBadCount d y len u ≥ 1 := by
      cases len with
      | zero => omega
      | succ len' =>
        change (if IsBadStep d u y then 1 else 0) + cycleBadCount d y len' (Phi u) ≥ 1
        simp only [hbad, ↓reduceIte]; omega
    by_cases hb1 : cycleBadCount d y len u = 1
    · -- Single arc!
      have hH_le' : cycleHigherCount len u ≤ h2 := by omega
      have h1 := bad_single_arc_bound hy hlen1 hlen_le hbad hH_le'
      rw [hb1]
      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      have hH_pos : cycleHigherCount len u ≥ 1 := by
        have := cycleBadCount_le_higherCount d y len u; omega
      have : cycleHigherCount len u - 1 + 1 = cycleHigherCount len u := by omega
      rw [this]
      exact h1
    · -- At least 2 bad steps: split at the first bad step in `1 .. len - 1`!
      have htail_ge1 : cycleBadCount d y (len - 1) (Phi u) ≥ 1 := by
        cases len with
        | zero => omega
        | succ len' =>
          change (if IsBadStep d u y then 1 else 0) + cycleBadCount d y len' (Phi u) ≠ 1 at hb1
          simp only [hbad, ↓reduceIte] at hb1
          simp only [Nat.add_sub_cancel]; omega
      rcases exists_bad_index d y (len - 1) (Phi u) htail_ge1 with ⟨m0, hm0_lt, hbad_m0⟩
      -- Split `len = (m0 + 1) + (len - (m0 + 1))`
      let len1 := m0 + 1
      let len2 := len - len1
      let u2 := iter Phi len1 u
      have hlen_split : len1 + len2 = len := by omega
      have hbad_u2 : IsBadStep d u2 y := by
        dsimp only [u2, len1]; simpa [iter_succ] using hbad_m0
      -- Additive splits of `cycleHigherCount`, `cycleHigherDepthSum`, `cycleBadCount`:
      have hH_split : cycleHigherCount len u =
          cycleHigherCount len1 u + cycleHigherCount len2 u2 := by
        rw [← hlen_split, cycleHigherCount_eq_orbitSum, cycleHigherCount_eq_orbitSum,
            cycleHigherCount_eq_orbitSum, orbitSum_append]
      have hN_split : cycleHigherDepthSum len u =
          cycleHigherDepthSum len1 u + cycleHigherDepthSum len2 u2 := by
        rw [← hlen_split, cycleHigherDepthSum_eq_orbitSum, cycleHigherDepthSum_eq_orbitSum,
            cycleHigherDepthSum_eq_orbitSum, orbitSum_append]
      have hB_split : cycleBadCount d y len u =
          cycleBadCount d y len1 u + cycleBadCount d y len2 u2 := by
        rw [← hlen_split, cycleBadCount_eq_orbitSum, cycleBadCount_eq_orbitSum,
            cycleBadCount_eq_orbitSum, orbitSum_append]
      have hb1_ge1 : cycleBadCount d y len1 u ≥ 1 := by
        dsimp only [len1]
        change (if IsBadStep d u y then 1 else 0) + cycleBadCount d y m0 (Phi u) ≥ 1
        simp only [hbad, ↓reduceIte]; omega
      have hb2_ge1 : cycleBadCount d y len2 u2 ≥ 1 := by
        cases hlen2_eq : len2 with
        | zero => omega
        | succ l2 =>
          change (if IsBadStep d u2 y then 1 else 0) + cycleBadCount d y l2 (Phi u2) ≥ 1
          simp only [hbad_u2, ↓reduceIte]; omega
      have hH1_ge_b1 := cycleBadCount_le_higherCount d y len1 u
      have hH2_ge_b2 := cycleBadCount_le_higherCount d y len2 u2
      -- Apply IH to BOTH segments (`len1 < len` and `len2 < len`):
      have hH1_le : cycleHigherCount len1 u - cycleBadCount d y len1 u + 1 ≤ h2 := by omega
      have hH2_le : cycleHigherCount len2 u2 - cycleBadCount d y len2 u2 + 1 ≤ h2 := by omega
      have hih1 := ih len1 (by omega) u (by omega) (by omega) hbad hH1_le
      have hih2 := ih len2 (by omega) u2 (by omega) (by omega) hbad_u2 hH2_le
      -- Combine via `arcWeight_convex`:
      have hadd := Nat.add_lt_add hih1 hih2
      rw [← Nat.mul_add, ← Nat.add_mul, ← hN_split] at hadd
      let c1 := cycleHigherCount len1 u - cycleBadCount d y len1 u + 1
      let c2 := cycleHigherCount len2 u2 - cycleBadCount d y len2 u2 + 1
      have hconv := arcWeight_convex (h2 := h2) (a := c1) (c := c2) (by omega) (by omega) (by omega)
      have hc_eq : c1 + c2 - 1 = cycleHigherCount len u - cycleBadCount d y len u + 1 := by
        dsimp only [c1, c2]; omega
      rw [hc_eq] at hconv
      have hsum_le :
          arcWeight h2 c1 + (cycleBadCount d y len1 u - 1) * arcWeight h2 1 +
            (arcWeight h2 c2 + (cycleBadCount d y len2 u2 - 1) * arcWeight h2 1) ≤
          arcWeight h2 (cycleHigherCount len u - cycleBadCount d y len u + 1) +
            (cycleBadCount d y len u - 1) * arcWeight h2 1 := by
        have hlin : (cycleBadCount d y len1 u - 1) * arcWeight h2 1 +
            (cycleBadCount d y len2 u2 - 1) * arcWeight h2 1 + arcWeight h2 1 =
            (cycleBadCount d y len u - 1) * arcWeight h2 1 := by
          have hcnt : (cycleBadCount d y len1 u - 1) + (cycleBadCount d y len2 u2 - 1) + 1 =
              cycleBadCount d y len u - 1 := by omega
          calc (cycleBadCount d y len1 u - 1) * arcWeight h2 1 +
                (cycleBadCount d y len2 u2 - 1) * arcWeight h2 1 + arcWeight h2 1
              = ((cycleBadCount d y len1 u - 1) + (cycleBadCount d y len2 u2 - 1)) * arcWeight h2 1 +
                1 * arcWeight h2 1 := by rw [Nat.add_mul, Nat.one_mul]
            _ = ((cycleBadCount d y len1 u - 1) + (cycleBadCount d y len2 u2 - 1) + 1) *
                arcWeight h2 1 := by rw [← Nat.add_mul]
            _ = (cycleBadCount d y len u - 1) * arcWeight h2 1 := by rw [hcnt]
        omega
      exact Nat.lt_of_lt_of_le hadd (Nat.mul_le_mul_right y hsum_le)

/-! ### 3. Mixed `(xmin, y)` Chain Product and Theorem 43 -/

/-- Multi-step mixed product along `r` steps of a `d`-floor cycle:
    good higher-layer steps contribute `(2^(y-1)-1) / 2^(y-1)`,
    bad higher-layer steps contribute `xmin / (xmin + 2)`,
    and `L₁` steps drop out (`1 / 1`). -/
theorem cycle_mixed_chain {d y xmin : Nat} (hd : d ≥ 1) (hy : y ≥ 2) (hxmin : xmin ≥ 1) :
    ∀ r k0 : Nat, r ≥ 1 → k0 > 0 → iter Phi d k0 = k0 → OrbitOddLowerBound xmin r k0 →
      ∃ F : ReverseMap, Achievable F ∧
        F.m = cycleM r k0 ∧
        F.InDomain ((iter Phi r k0 : Nat) : Int) ∧
        F.eval ((iter Phi r k0 : Nat) : Int) = (k0 : Int) ∧
        xmin ^ cycleBadCount d y r k0 *
            (2 ^ (y - 1) - 1) ^ (cycleHigherCount r k0 - cycleBadCount d y r k0) *
            2 ^ F.a * iter Phi r k0 ≤
          (xmin + 2) ^ cycleBadCount d y r k0 *
            (2 ^ (y - 1)) ^ (cycleHigherCount r k0 - cycleBadCount d y r k0) *
            3 ^ F.m * k0 ∧
        (hasHigherStep r k0 →
          xmin ^ cycleBadCount d y r k0 *
              (2 ^ (y - 1) - 1) ^ (cycleHigherCount r k0 - cycleBadCount d y r k0) *
              2 ^ F.a * iter Phi r k0 <
            (xmin + 2) ^ cycleBadCount d y r k0 *
              (2 ^ (y - 1)) ^ (cycleHigherCount r k0 - cycleBadCount d y r k0) *
              3 ^ F.m * k0) := by
  intro r
  induction r with
  | zero => intro _ hr; omega
  | succ r ih =>
    intro k0 _ hk0 hcyc hlb
    classical
    rcases hlb with ⟨hge1, hge2, hlb_tail⟩
    let b0 := if IsBadStep d k0 y then 1 else 0
    let g0 := (if PhiSteps k0 ≥ 2 then 1 else 0) - b0
    -- Single-step bound at `k0`:
    have hone : ∃ p : ReverseMap, Achievable p ∧
        p.m = PhiSteps k0 ∧
        p.InDomain ((Phi k0 : Nat) : Int) ∧
        p.eval ((Phi k0 : Nat) : Int) = (k0 : Int) ∧
        xmin ^ b0 * (2 ^ (y - 1) - 1) ^ g0 * (2 ^ p.a * Phi k0) ≤
          (xmin + 2) ^ b0 * (2 ^ (y - 1)) ^ g0 * (3 ^ p.m * k0) ∧
        (PhiSteps k0 ≥ 2 →
          xmin ^ b0 * (2 ^ (y - 1) - 1) ^ g0 * (2 ^ p.a * Phi k0) <
            (xmin + 2) ^ b0 * (2 ^ (y - 1)) ^ g0 * (3 ^ p.m * k0)) := by
      by_cases hn2 : PhiSteps k0 ≥ 2
      · by_cases hg : IsGoodStep d k0 y
        · have hnb : ¬ IsBadStep d k0 y := fun h => h.2 hg
          have hb0 : b0 = 0 := by dsimp only [b0]; simp [hnb]
          have hg0 : g0 = 1 := by dsimp only [g0]; rw [hb0]; simp [hn2]
          rcases good_step_drop hn2 hy hg with ⟨p, hpA, hpm, hpDom, hpEv, hlt⟩
          rw [hb0, hg0]
          simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul]
          exact ⟨p, hpA, hpm, hpDom, hpEv, Nat.le_of_lt hlt, fun _ => hlt⟩
        · have hb : IsBadStep d k0 y := ⟨hn2, hg⟩
          have hb0 : b0 = 1 := by dsimp only [b0]; simp [hb]
          have hg0 : g0 = 0 := by dsimp only [g0]; rw [hb0]; simp [hn2]
          rcases Phi_one_step_xmin_bound (by omega) hge1 hge2 with
            ⟨p, hpA, hpm, hpDom, hpEv, _, hlt_fn⟩
          have hlt := hlt_fn hn2
          rw [hb0, hg0]
          simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one]
          exact ⟨p, hpA, hpm, hpDom, hpEv, Nat.le_of_lt hlt, fun _ => hlt⟩
      · have hnb : ¬ IsBadStep d k0 y := fun h => hn2 h.1
        have hb0 : b0 = 0 := by dsimp only [b0]; simp [hnb]
        have hg0 : g0 = 0 := by dsimp only [g0]; rw [hb0]; simp [hn2]
        have hs1 : PhiSteps k0 = 1 := by have := PhiSteps_pos k0; omega
        rcases Phi_one_step_drop k0 with ⟨p, hpA, hpm, hpDom, hpEv, hpLe, _⟩
        simp only [stepDen, stepNum, hs1, ↓reduceIte, Nat.one_mul] at hpLe
        rw [hb0, hg0]
        simp only [Nat.pow_zero, Nat.one_mul]
        exact ⟨p, hpA, hpm, hpDom, hpEv, hpLe, fun h => absurd h hn2⟩
    rcases hone with ⟨p, hpA, hpm, hpDom, hpEv, hpLe, hpLt⟩
    cases r with
    | zero =>
      refine ⟨p, hpA, by simp [cycleM, hpm], by simpa [iter] using hpDom,
        by simpa [iter] using hpEv, ?_, ?_⟩
      · change xmin ^ (b0 + 0) * (2 ^ (y - 1) - 1) ^ (((if PhiSteps k0 ≥ 2 then 1 else 0) + 0) - (b0 + 0)) *
            2 ^ p.a * Phi k0 ≤
          (xmin + 2) ^ (b0 + 0) * (2 ^ (y - 1)) ^ (((if PhiSteps k0 ≥ 2 then 1 else 0) + 0) - (b0 + 0)) *
            3 ^ p.m * k0
        simp only [Nat.add_zero]
        change xmin ^ b0 * (2 ^ (y - 1) - 1) ^ g0 * 2 ^ p.a * Phi k0 ≤
          (xmin + 2) ^ b0 * (2 ^ (y - 1)) ^ g0 * 3 ^ p.m * k0
        rw [Nat.mul_assoc _ (2 ^ p.a), Nat.mul_assoc _ (3 ^ p.m)]
        exact hpLe
      · intro hh
        simp only [hasHigherStep, or_false] at hh
        change xmin ^ (b0 + 0) * (2 ^ (y - 1) - 1) ^ (((if PhiSteps k0 ≥ 2 then 1 else 0) + 0) - (b0 + 0)) *
            2 ^ p.a * Phi k0 <
          (xmin + 2) ^ (b0 + 0) * (2 ^ (y - 1)) ^ (((if PhiSteps k0 ≥ 2 then 1 else 0) + 0) - (b0 + 0)) *
            3 ^ p.m * k0
        simp only [Nat.add_zero]
        change xmin ^ b0 * (2 ^ (y - 1) - 1) ^ g0 * 2 ^ p.a * Phi k0 <
          (xmin + 2) ^ b0 * (2 ^ (y - 1)) ^ g0 * 3 ^ p.m * k0
        rw [Nat.mul_assoc _ (2 ^ p.a), Nat.mul_assoc _ (3 ^ p.m)]
        exact hpLt hh
    | succ r' =>
      have hrot := cycle_rotate_i hd hk0 hcyc 1
      have hfk_pos : Phi k0 > 0 := by simpa [iter] using hrot.1
      have hcyc1 : iter Phi d (Phi k0) = Phi k0 := by simpa [iter] using hrot.2.1
      rcases ih (Phi k0) (by omega) hfk_pos hcyc1 hlb_tail with
        ⟨F, hFA, hFm, hFDom, hFEv, hFLe, hFLt⟩
      have hiter_eq : iter Phi (r' + 1 + 1) k0 = iter Phi (r' + 1) (Phi k0) :=
        iter_succ Phi (r' + 1) k0
      have hb_split : cycleBadCount d y (r' + 1 + 1) k0 = b0 + cycleBadCount d y (r' + 1) (Phi k0) := rfl
      have hH_split : cycleHigherCount (r' + 1 + 1) k0 =
          (if PhiSteps k0 ≥ 2 then 1 else 0) + cycleHigherCount (r' + 1) (Phi k0) := rfl
      have hbg_le_tail := cycleBadCount_le_higherCount d y (r' + 1) (Phi k0)
      have hb0_le_h0 : b0 ≤ (if PhiSteps k0 ≥ 2 then 1 else 0) := by
        dsimp only [b0]
        by_cases hb : IsBadStep d k0 y
        · have hh : PhiSteps k0 ≥ 2 := hb.1; simp [hb, hh]
        · simp [hb]
      have hg_split : cycleHigherCount (r' + 1 + 1) k0 - cycleBadCount d y (r' + 1 + 1) k0 =
          g0 + (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0)) := by
        rw [hH_split, hb_split]; dsimp only [g0]; omega
      refine ⟨p.compose F, Achievable.comp hpA hFA, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ReverseMap.compose, cycleM, hpm, hFm]; omega
      · rw [hiter_eq, ReverseMap.compose_inDomain_iff]
        exact ⟨hFDom, by rw [hFEv]; exact hpDom⟩
      · have hdom : (p.compose F).InDomain ((iter Phi (r' + 1 + 1) k0 : Nat) : Int) := by
          rw [hiter_eq, ReverseMap.compose_inDomain_iff]
          exact ⟨hFDom, by rw [hFEv]; exact hpDom⟩
        rw [ReverseMap.compose_eval hdom, hiter_eq, hFEv, hpEv]
      · have hprod := Nat.mul_le_mul hpLe hFLe
        refine Nat.le_of_mul_le_mul_left ?_ hfk_pos
        simp only [ReverseMap.compose]
        rw [hg_split, hb_split, Nat.pow_add xmin, Nat.pow_add (xmin + 2),
            Nat.pow_add (2 ^ (y - 1) - 1), Nat.pow_add (2 ^ (y - 1)),
            hiter_eq, Nat.pow_add 2 F.a p.a, Nat.pow_add 3 F.m p.m]
        have eL : Phi k0 * (xmin ^ b0 * xmin ^ cycleBadCount d y (r' + 1) (Phi k0) *
            ((2 ^ (y - 1) - 1) ^ g0 *
              (2 ^ (y - 1) - 1) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0))) *
            (2 ^ F.a * 2 ^ p.a) * iter Phi (r' + 1) (Phi k0)) =
            xmin ^ b0 * (2 ^ (y - 1) - 1) ^ g0 * (2 ^ p.a * Phi k0) *
            (xmin ^ cycleBadCount d y (r' + 1) (Phi k0) *
              (2 ^ (y - 1) - 1) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0)) *
              2 ^ F.a * iter Phi (r' + 1) (Phi k0)) := by ac_rfl
        have eR : Phi k0 * ((xmin + 2) ^ b0 * (xmin + 2) ^ cycleBadCount d y (r' + 1) (Phi k0) *
            ((2 ^ (y - 1)) ^ g0 *
              (2 ^ (y - 1)) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0))) *
            (3 ^ F.m * 3 ^ p.m) * k0) =
            (xmin + 2) ^ b0 * (2 ^ (y - 1)) ^ g0 * (3 ^ p.m * k0) *
            ((xmin + 2) ^ cycleBadCount d y (r' + 1) (Phi k0) *
              (2 ^ (y - 1)) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0)) *
              3 ^ F.m * Phi k0) := by ac_rfl
        rw [eL, eR]; exact hprod
      · intro hh
        change PhiSteps k0 ≥ 2 ∨ hasHigherStep (r' + 1) (Phi k0) at hh
        apply Nat.lt_of_mul_lt_mul_left (a := Phi k0)
        simp only [ReverseMap.compose]
        rw [hg_split, hb_split, Nat.pow_add xmin, Nat.pow_add (xmin + 2),
            Nat.pow_add (2 ^ (y - 1) - 1), Nat.pow_add (2 ^ (y - 1)),
            hiter_eq, Nat.pow_add 2 F.a p.a, Nat.pow_add 3 F.m p.m]
        have eL : Phi k0 * (xmin ^ b0 * xmin ^ cycleBadCount d y (r' + 1) (Phi k0) *
            ((2 ^ (y - 1) - 1) ^ g0 *
              (2 ^ (y - 1) - 1) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0))) *
            (2 ^ F.a * 2 ^ p.a) * iter Phi (r' + 1) (Phi k0)) =
            xmin ^ b0 * (2 ^ (y - 1) - 1) ^ g0 * (2 ^ p.a * Phi k0) *
            (xmin ^ cycleBadCount d y (r' + 1) (Phi k0) *
              (2 ^ (y - 1) - 1) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0)) *
              2 ^ F.a * iter Phi (r' + 1) (Phi k0)) := by ac_rfl
        have eR : Phi k0 * ((xmin + 2) ^ b0 * (xmin + 2) ^ cycleBadCount d y (r' + 1) (Phi k0) *
            ((2 ^ (y - 1)) ^ g0 *
              (2 ^ (y - 1)) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0))) *
            (3 ^ F.m * 3 ^ p.m) * k0) =
            (xmin + 2) ^ b0 * (2 ^ (y - 1)) ^ g0 * (3 ^ p.m * k0) *
            ((xmin + 2) ^ cycleBadCount d y (r' + 1) (Phi k0) *
              (2 ^ (y - 1)) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0)) *
              3 ^ F.m * Phi k0) := by ac_rfl
        rw [eL, eR]
        have hpos_R1 : 0 < (xmin + 2) ^ b0 * (2 ^ (y - 1)) ^ g0 * (3 ^ p.m * k0) :=
          Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.pow_pos (by decide))))
            (Nat.mul_pos (Nat.pow_pos (by decide)) hk0)
        have hpos_R2 : 0 < (xmin + 2) ^ cycleBadCount d y (r' + 1) (Phi k0) *
            (2 ^ (y - 1)) ^ (cycleHigherCount (r' + 1) (Phi k0) - cycleBadCount d y (r' + 1) (Phi k0)) *
            3 ^ F.m * Phi k0 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
            (Nat.pow_pos (Nat.pow_pos (by decide)))) (Nat.pow_pos (by decide))) hfk_pos
        rcases hh with hh0 | hht
        · have hlt0 := hpLt hh0
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hFLe)
            (Nat.mul_lt_mul_of_pos_right hlt0 hpos_R2)
        · have hltt := hFLt hht
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hpLe)
            (Nat.mul_lt_mul_of_pos_left hltt hpos_R1)

/-- Cyclic invariance of `cycleBadCount d y d k`. -/
theorem cycleBadCount_rotate_i {d y k : Nat} (hcyc : iter Phi d k = k) :
    ∀ i : Nat, cycleBadCount d y d (iter Phi i k) = cycleBadCount d y d k := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ_right, cycleBadCount_eq_orbitSum,
        orbitSum_rotate_one _ (cycle_rotate_i_cyc hcyc i), ← cycleBadCount_eq_orbitSum]
    exact ih
where
  cycle_rotate_i_cyc {d k : Nat} (hcyc : iter Phi d k = k) :
      ∀ i : Nat, iter Phi d (iter Phi i k) = iter Phi i k := by
    intro i
    induction i with
    | zero => exact hcyc
    | succ i ih =>
      rw [iter_succ_right]
      exact cycle_rotate_one_step ih

/-- **Theorem 43 (Arc-Partition Mixed $(x_{\min}, y)$ Cycle Bound)**:
    For every non-trivial `d`-floor cycle (`d ≥ 1`, `k > 0`, `iter Phi d k = k`) with
    `OrbitOddLowerBound xmin d k` (`xmin ≥ 1`), `h = cycleHigherCount d k`,
    `M = cycleM d k`, `N = cycleHigherDepthSum d k`, and ANY `h2 ≥ 1`, `b_max ≥ 0`, `y ≥ 2`
    satisfying `h ≤ h2 + b_max` and
    `((27^h2 - 17^h2) + 10 * 17^(h2 - 1) * b_max) * y ≤ 10 * 17^(h2 - 1) * N`:
    there exists an achievable cycle composition `F` with `F.m = M`, `3^M < 2^F.a`, and
    `2^F.a * xmin^b_max * (2^(y - 1) - 1)^h < 3^M * (xmin + 2)^b_max * (2^(y - 1))^h`. -/
theorem Phi_cycle_bad_visit_bound {d k xmin h2 b_max y : Nat}
    (hd : d ≥ 1) (hk : k > 0) (hxmin : xmin ≥ 1) (hh2 : h2 ≥ 1) (hy : y ≥ 2)
    (hcyc : iter Phi d k = k)
    (hlb : OrbitOddLowerBound xmin d k)
    (hh_le : cycleHigherCount d k ≤ h2 + b_max)
    (hdepth : ((27 ^ h2 - 17 ^ h2) + 10 * 17 ^ (h2 - 1) * b_max) * y ≤
      10 * 17 ^ (h2 - 1) * cycleHigherDepthSum d k) :
    ∃ F : ReverseMap, Achievable F ∧
      F.m = cycleM d k ∧
      3 ^ cycleM d k < 2 ^ F.a ∧
      2 ^ F.a * xmin ^ b_max * (2 ^ (y - 1) - 1) ^ cycleHigherCount d k <
        3 ^ cycleM d k * (xmin + 2) ^ b_max * (2 ^ (y - 1)) ^ cycleHigherCount d k := by
  let h := cycleHigherCount d k
  let M := cycleM d k
  let N := cycleHigherDepthSum d k
  let b := cycleBadCount d y d k
  -- Step 1: Prove `b ≤ b_max` using `bad_steps_depth_bound` + `arcWeight_mono_comb`:
  have hb_le_bmax : b ≤ b_max := by
    rcases Nat.lt_or_ge b_max b with hgt | hle
    · exfalso
      have hb_ge : b ≥ b_max + 1 := by omega
      have hb_le_h : b ≤ h := cycleBadCount_le_higherCount d y d k
      rcases exists_bad_index d y d k (by omega) with ⟨i0, _, hbad0⟩
      have hrot := cycle_rotate_i hd hk hcyc i0
      let u0 := iter Phi i0 k
      have hH_eq : cycleHigherCount d u0 = h := hrot.2.2.2.1
      have hN_eq : cycleHigherDepthSum d u0 = N := hrot.2.2.2.2.1
      have hB_eq : cycleBadCount d y d u0 = b := cycleBadCount_rotate_i hcyc i0
      have hbd := bad_steps_depth_bound (d := d) (y := y) (h2 := h2) hy d u0 hd (Nat.le_refl d) hbad0
        (by rw [hH_eq, hB_eq]; omega)
      rw [hH_eq, hN_eq, hB_eq] at hbd
      have hcomb := arcWeight_mono_comb hh2 hh_le hb_ge hb_le_h
      have hmul := Nat.mul_le_mul_right y hcomb
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hbd (Nat.le_trans hmul hdepth))
    · exact hle
  -- Step 2: Apply `cycle_mixed_chain` along the cycle:
  rcases cycle_mixed_chain (d := d) (y := y) (xmin := xmin) hd hy hxmin d k hd hk hcyc hlb with
    ⟨F, hFA, hFm, hFDom, hFEv, _, hFLt⟩
  have hhas : hasHigherStep d k := by
    rcases Phi_cycle_xmin_bound hd hk hxmin hcyc hlb with ⟨_, _, _, hh1, _⟩
    exact (hasHigherStep_iff_higherCount_pos d k).mpr hh1
  have hstrict := hFLt hhas
  rw [hcyc, hFm] at hstrict
  -- Cancel `k > 0`:
  have hbase : xmin ^ b * (2 ^ (y - 1) - 1) ^ (h - b) * 2 ^ F.a <
      (xmin + 2) ^ b * (2 ^ (y - 1)) ^ (h - b) * 3 ^ M :=
    Nat.lt_of_mul_lt_mul_right hstrict
  -- Deduce `3^M < 2^F.a` from `ReverseMap.cycle_must_be_expanding`:
  have h3M_lt : 3 ^ M < 2 ^ F.a := by
    rw [hcyc] at hFDom hFEv
    have hbar := achievable_satisfiesBarrier hFA
    have hfix : ((2 ^ F.a : Nat) : Int) * (k : Int) + F.h = ((3 ^ F.m : Nat) : Int) * (k : Int) := by
      have h := ReverseMap.eval_mul_eq hFDom
      rw [hFEv] at h; exact h.symm
    have hlt := (ReverseMap.cycle_must_be_expanding hbar (Int.natCast_nonneg k) hfix).1
    rw [hFm] at hlt; exact hlt
  -- Pad `b ≤ b_max` and `h - b ≤ h`:
  have hpad1 : xmin ^ (b_max - b) ≤ (xmin + 2) ^ (b_max - b) :=
    Nat.pow_le_pow_left (by omega) (b_max - b)
  have hpad2 : (2 ^ (y - 1) - 1) ^ b ≤ (2 ^ (y - 1)) ^ b :=
    Nat.pow_le_pow_left (Nat.sub_le _ 1) b
  have hpad_pos1 : 0 < (xmin + 2) ^ (b_max - b) := Nat.pow_pos (by omega)
  have hpad_pos2 : 0 < (2 ^ (y - 1)) ^ b := Nat.pow_pos (Nat.pow_pos (by decide))
  have hstep1 := Nat.mul_lt_mul_of_pos_right hbase (Nat.mul_pos hpad_pos1 hpad_pos2)
  have hstep2 : xmin ^ b * (2 ^ (y - 1) - 1) ^ (h - b) * 2 ^ F.a *
        (xmin ^ (b_max - b) * (2 ^ (y - 1) - 1) ^ b) ≤
      xmin ^ b * (2 ^ (y - 1) - 1) ^ (h - b) * 2 ^ F.a *
        ((xmin + 2) ^ (b_max - b) * (2 ^ (y - 1)) ^ b) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hpad1 hpad2)
  have hcomb := Nat.lt_of_le_of_lt hstep2 hstep1
  have hb_le_h : b ≤ h := cycleBadCount_le_higherCount d y d k
  have eL : xmin ^ b * (2 ^ (y - 1) - 1) ^ (h - b) * 2 ^ F.a *
      (xmin ^ (b_max - b) * (2 ^ (y - 1) - 1) ^ b) =
      2 ^ F.a * xmin ^ b_max * (2 ^ (y - 1) - 1) ^ h := by
    have h1 : xmin ^ b * xmin ^ (b_max - b) = xmin ^ b_max := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : (2 ^ (y - 1) - 1) ^ (h - b) * (2 ^ (y - 1) - 1) ^ b = (2 ^ (y - 1) - 1) ^ h := by
      rw [← Nat.pow_add]; congr 1; omega
    calc xmin ^ b * (2 ^ (y - 1) - 1) ^ (h - b) * 2 ^ F.a *
          (xmin ^ (b_max - b) * (2 ^ (y - 1) - 1) ^ b)
        = 2 ^ F.a * (xmin ^ b * xmin ^ (b_max - b)) *
          ((2 ^ (y - 1) - 1) ^ (h - b) * (2 ^ (y - 1) - 1) ^ b) := by ac_rfl
      _ = 2 ^ F.a * xmin ^ b_max * (2 ^ (y - 1) - 1) ^ h := by rw [h1, h2]
  have eR : (xmin + 2) ^ b * (2 ^ (y - 1)) ^ (h - b) * 3 ^ M *
      ((xmin + 2) ^ (b_max - b) * (2 ^ (y - 1)) ^ b) =
      3 ^ M * (xmin + 2) ^ b_max * (2 ^ (y - 1)) ^ h := by
    have h1 : (xmin + 2) ^ b * (xmin + 2) ^ (b_max - b) = (xmin + 2) ^ b_max := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : (2 ^ (y - 1)) ^ (h - b) * (2 ^ (y - 1)) ^ b = (2 ^ (y - 1)) ^ h := by
      rw [← Nat.pow_add]; congr 1; omega
    calc (xmin + 2) ^ b * (2 ^ (y - 1)) ^ (h - b) * 3 ^ M *
          ((xmin + 2) ^ (b_max - b) * (2 ^ (y - 1)) ^ b)
        = 3 ^ M * ((xmin + 2) ^ b * (xmin + 2) ^ (b_max - b)) *
          ((2 ^ (y - 1)) ^ (h - b) * (2 ^ (y - 1)) ^ b) := by ac_rfl
      _ = 3 ^ M * (xmin + 2) ^ b_max * (2 ^ (y - 1)) ^ h := by rw [h1, h2]
  rw [eL, eR] at hcomb
  exact ⟨F, hFA, hFm, h3M_lt, hcomb⟩

/-! ### 4. Theorem 44: 8-Round Hercher Bootstrap Elimination for All `h ≤ 88` -/

private theorem boot_check_r1 :
    17 * ((27 ^ 41 - 17 ^ 41) + 10 * 17 ^ 40 * 47) * 101 ≤ 70 * 17 ^ 40 * 72057431991 := by decide
private theorem boot_check_r2 :
    17 * ((27 ^ 63 - 17 ^ 63) + 10 * 17 ^ 62 * 25) * 100 ≤ 70 * 17 ^ 62 * 1882012007945416 := by decide
private theorem boot_check_r3 :
    17 * ((27 ^ 75 - 17 ^ 75) + 10 * 17 ^ 74 * 13) * 82 ≤ 70 * 17 ^ 74 * 397560349370386783 := by decide
private theorem boot_check_r4 :
    17 * ((27 ^ 80 - 17 ^ 80) + 10 * 17 ^ 79 * 8) * 94 ≤ 70 * 17 ^ 79 * 4640282259296926456 := by decide
private theorem boot_check_r5 :
    17 * ((27 ^ 84 - 17 ^ 84) + 10 * 17 ^ 83 * 4) * 88 ≤ 70 * 17 ^ 83 * 27444133206411171953 := by decide
private theorem boot_check_r6 :
    17 * ((27 ^ 86 - 17 ^ 86) + 10 * 17 ^ 85 * 2) * 99 ≤ 70 * 17 ^ 85 * 77692117359936589403 := by decide
private theorem boot_check_r7 :
    17 * ((27 ^ 88 - 17 ^ 88) + 10 * 17 ^ 87 * 0) * 103 ≤ 70 * 17 ^ 87 * 205632218873398596256 := by decide

/-- Helper: turn a concrete `boot_check` inequality plus `M ≥ M_r` and `17 * N > 7 * M`
    into the depth hypothesis of Theorem 43. -/
private theorem depth_from_M_min {M N h2 b_max y M_r : Nat}
    (hM : M ≥ M_r) (h17N : 17 * N > 7 * M)
    (hchk : 17 * ((27 ^ h2 - 17 ^ h2) + 10 * 17 ^ (h2 - 1) * b_max) * y ≤
      70 * 17 ^ (h2 - 1) * M_r) :
    ((27 ^ h2 - 17 ^ h2) + 10 * 17 ^ (h2 - 1) * b_max) * y ≤ 10 * 17 ^ (h2 - 1) * N := by
  have hs1 : 70 * 17 ^ (h2 - 1) * M_r ≤ 70 * 17 ^ (h2 - 1) * M := Nat.mul_le_mul_left _ hM
  have hs2 : 70 * 17 ^ (h2 - 1) * M ≤ 10 * 17 ^ (h2 - 1) * (17 * N) := by
    have e : 70 * 17 ^ (h2 - 1) * M = 10 * 17 ^ (h2 - 1) * (7 * M) := by
      have : (70 : Nat) = 10 * 7 := rfl; rw [this]; ac_rfl
    rw [e]; exact Nat.mul_le_mul_left _ (by omega)
  have hs3 : 17 * (((27 ^ h2 - 17 ^ h2) + 10 * 17 ^ (h2 - 1) * b_max) * y) ≤
      17 * (10 * 17 ^ (h2 - 1) * N) := by
    have eL : 17 * (((27 ^ h2 - 17 ^ h2) + 10 * 17 ^ (h2 - 1) * b_max) * y) =
        17 * ((27 ^ h2 - 17 ^ h2) + 10 * 17 ^ (h2 - 1) * b_max) * y := by ac_rfl
    have eR : 17 * (10 * 17 ^ (h2 - 1) * N) = 10 * 17 ^ (h2 - 1) * (17 * N) := by ac_rfl
    rw [eL, eR]
    exact Nat.le_trans hchk (Nat.le_trans hs1 hs2)
  exact Nat.le_of_mul_le_mul_left hs3 (by decide : 0 < 17)

/-- **Theorem 44 (8-Round Hercher Bootstrap Elimination for All `h ≤ 88` under Barina `2^71` + Rhin 1987)**:
    Combining Lean-proven Theorem 36 (`Phi_cycle_xmin_bound`), Theorem 43
    (`Phi_cycle_bad_visit_bound`), Barina's `x_min ≥ 2^71`, the 8 continued-fraction
    bootstrap steps (Hercher Lemma 22 for `log₂ 3`), and Rhin (1987)'s upper bound
    `M < 5225419486637257521420827` (in fact `M ≤ 1.893e21`) at `h ≤ 88` rules out
    **all** non-trivial `d`-floor cycles with `1 ≤ cycleHigherCount d k ≤ 88`, for ANY
    number `r ≥ 0` of `L₁` steps (arbitrarily large Simons–de Weger peak count `m_SdW`). -/
theorem no_cycle_h_le_88_of_barina_rhin
    (hCF0 : ∀ h M A : Nat, 1 ≤ h → h ≤ 88 → 2 * h ≤ M → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 71) ^ h < 3 ^ M * (2 ^ 71 + 2) ^ h →
      M ≥ 72057431991)
    (hCF1 : ∀ h M A : Nat, 1 ≤ h → h ≤ 88 → M ≥ 72057431991 → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 71) ^ 47 * (2 ^ 100 - 1) ^ h < 3 ^ M * (2 ^ 71 + 2) ^ 47 * (2 ^ 100) ^ h →
      M ≥ 1882012007945416)
    (hCF2 : ∀ h M A : Nat, 1 ≤ h → h ≤ 88 → M ≥ 1882012007945416 → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 71) ^ 25 * (2 ^ 99 - 1) ^ h < 3 ^ M * (2 ^ 71 + 2) ^ 25 * (2 ^ 99) ^ h →
      M ≥ 397560349370386783)
    (hCF3 : ∀ h M A : Nat, 1 ≤ h → h ≤ 88 → M ≥ 397560349370386783 → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 71) ^ 13 * (2 ^ 81 - 1) ^ h < 3 ^ M * (2 ^ 71 + 2) ^ 13 * (2 ^ 81) ^ h →
      M ≥ 4640282259296926456)
    (hCF4 : ∀ h M A : Nat, 1 ≤ h → h ≤ 88 → M ≥ 4640282259296926456 → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 71) ^ 8 * (2 ^ 93 - 1) ^ h < 3 ^ M * (2 ^ 71 + 2) ^ 8 * (2 ^ 93) ^ h →
      M ≥ 27444133206411171953)
    (hCF5 : ∀ h M A : Nat, 1 ≤ h → h ≤ 88 → M ≥ 27444133206411171953 → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 71) ^ 4 * (2 ^ 87 - 1) ^ h < 3 ^ M * (2 ^ 71 + 2) ^ 4 * (2 ^ 87) ^ h →
      M ≥ 77692117359936589403)
    (hCF6 : ∀ h M A : Nat, 1 ≤ h → h ≤ 88 → M ≥ 77692117359936589403 → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 71) ^ 2 * (2 ^ 98 - 1) ^ h < 3 ^ M * (2 ^ 71 + 2) ^ 2 * (2 ^ 98) ^ h →
      M ≥ 205632218873398596256)
    (hCF7 : ∀ h M A : Nat, 1 ≤ h → h ≤ 88 → M ≥ 205632218873398596256 → 3 ^ M < 2 ^ A →
      2 ^ A * (2 ^ 102 - 1) ^ h < 3 ^ M * (2 ^ 102) ^ h →
      M ≥ 5225419486637257521420827)
    (hRhin88 : ∀ h M A N x : Nat, 1 ≤ h → h ≤ 88 → x ≥ 2 →
      (27 ^ h - 17 ^ h) * x ≤ 10 * 17 ^ (h - 1) * N →
      (27 ^ h - 17 ^ h) * (x + 1) > 10 * 17 ^ (h - 1) * N →
      3 ^ M < 2 ^ A →
      2 ^ (2 * M - N - h) < 3 ^ (M - h) →
      2 ^ A * (2 ^ (x - 1) - 1) ^ h < 3 ^ M * (2 ^ (x - 1)) ^ h →
      M < 5225419486637257521420827)
    {d k : Nat} (hd : d ≥ 1) (hk : k > 0)
    (hcyc : iter Phi d k = k)
    (hBarina : OrbitOddLowerBound (2 ^ 71) d k)
    (hh_le : cycleHigherCount d k ≤ 88) : False := by
  let h := cycleHigherCount d k
  let M := cycleM d k
  let N := cycleHigherDepthSum d k
  have h2hN := two_mul_higherCount_le_higherDepthSum d k
  have hNM : N ≤ M := by have := cycleL1Count_add_higherDepthSum d k; omega
  have hL1 := Phi_cycle_L1_contraction hd hk hcyc
  -- Round 0: Theorem 36 + Barina -> M ≥ 72057431991
  rcases Phi_cycle_xmin_bound hd hk (by decide : 2 ^ 71 ≥ 1) hcyc hBarina with
    ⟨F0, _, hF0m, hh1, _, hF0_exp, _, hF0_prod⟩
  rw [hF0m] at hF0_exp hF0_prod
  have hM0 : M ≥ 72057431991 := hCF0 h M F0.a hh1 hh_le (by omega) hF0_exp hF0_prod
  have h17N : 17 * N > 7 * M := by
    have := N_lower_bound_17_7 hNM (by omega) hL1; omega
  -- Round 1: h2 = 41, b_max = 47, y = 101 -> M ≥ 1882012007945416
  rcases Phi_cycle_bad_visit_bound hd hk (by decide : 2 ^ 71 ≥ 1) (by decide : 41 ≥ 1)
      (by decide : 101 ≥ 2) hcyc hBarina (by omega) (depth_from_M_min hM0 h17N boot_check_r1) with
    ⟨F1, _, _, hF1_exp, hF1_prod⟩
  have hM1 : M ≥ 1882012007945416 := hCF1 h M F1.a hh1 hh_le hM0 hF1_exp hF1_prod
  -- Round 2: h2 = 63, b_max = 25, y = 100 -> M ≥ 397560349370386783
  rcases Phi_cycle_bad_visit_bound hd hk (by decide : 2 ^ 71 ≥ 1) (by decide : 63 ≥ 1)
      (by decide : 100 ≥ 2) hcyc hBarina (by omega) (depth_from_M_min hM1 h17N boot_check_r2) with
    ⟨F2, _, _, hF2_exp, hF2_prod⟩
  have hM2 : M ≥ 397560349370386783 := hCF2 h M F2.a hh1 hh_le hM1 hF2_exp hF2_prod
  -- Round 3: h2 = 75, b_max = 13, y = 82 -> M ≥ 4640282259296926456
  rcases Phi_cycle_bad_visit_bound hd hk (by decide : 2 ^ 71 ≥ 1) (by decide : 75 ≥ 1)
      (by decide : 82 ≥ 2) hcyc hBarina (by omega) (depth_from_M_min hM2 h17N boot_check_r3) with
    ⟨F3, _, _, hF3_exp, hF3_prod⟩
  have hM3 : M ≥ 4640282259296926456 := hCF3 h M F3.a hh1 hh_le hM2 hF3_exp hF3_prod
  -- Round 4: h2 = 80, b_max = 8, y = 94 -> M ≥ 27444133206411171953
  rcases Phi_cycle_bad_visit_bound hd hk (by decide : 2 ^ 71 ≥ 1) (by decide : 80 ≥ 1)
      (by decide : 94 ≥ 2) hcyc hBarina (by omega) (depth_from_M_min hM3 h17N boot_check_r4) with
    ⟨F4, _, _, hF4_exp, hF4_prod⟩
  have hM4 : M ≥ 27444133206411171953 := hCF4 h M F4.a hh1 hh_le hM3 hF4_exp hF4_prod
  -- Round 5: h2 = 84, b_max = 4, y = 88 -> M ≥ 77692117359936589403
  rcases Phi_cycle_bad_visit_bound hd hk (by decide : 2 ^ 71 ≥ 1) (by decide : 84 ≥ 1)
      (by decide : 88 ≥ 2) hcyc hBarina (by omega) (depth_from_M_min hM4 h17N boot_check_r5) with
    ⟨F5, _, _, hF5_exp, hF5_prod⟩
  have hM5 : M ≥ 77692117359936589403 := hCF5 h M F5.a hh1 hh_le hM4 hF5_exp hF5_prod
  -- Round 6: h2 = 86, b_max = 2, y = 99 -> M ≥ 205632218873398596256
  rcases Phi_cycle_bad_visit_bound hd hk (by decide : 2 ^ 71 ≥ 1) (by decide : 86 ≥ 1)
      (by decide : 99 ≥ 2) hcyc hBarina (by omega) (depth_from_M_min hM5 h17N boot_check_r6) with
    ⟨F6, _, _, hF6_exp, hF6_prod⟩
  have hM6 : M ≥ 205632218873398596256 := hCF6 h M F6.a hh1 hh_le hM5 hF6_exp hF6_prod
  -- Round 7: h2 = 88, b_max = 0, y = 103 -> M ≥ 5225419486637257521420827
  rcases Phi_cycle_bad_visit_bound hd hk (by decide : 2 ^ 71 ≥ 1) (by decide : 88 ≥ 1)
      (by decide : 103 ≥ 2) hcyc hBarina (by omega) (depth_from_M_min hM6 h17N boot_check_r7) with
    ⟨F7, _, _, hF7_exp, hF7_prod⟩
  simp only [Nat.pow_zero, Nat.mul_one] at hF7_prod
  have hM7 : M ≥ 5225419486637257521420827 := hCF7 h M F7.a hh1 hh_le hM6 hF7_exp hF7_prod
  -- Final contradiction with Rhin (1987) via Theorem 40 (`Phi_cycle_general_h_bound`):
  let denom := 27 ^ h - 17 ^ h
  let num := 10 * 17 ^ (h - 1) * N
  let x := num / denom
  have hdenom_pos : 0 < denom := by
    have hlt : 17 ^ h < 27 ^ h := by
      have hpow : ∀ j, j ≥ 1 → 17 ^ j < 27 ^ j := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases hj0 : j = 0
          · subst hj0; decide
          · have hih := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            calc 17 ^ j * 17 ≤ 17 ^ j * 27 := Nat.mul_le_mul_left _ (by decide)
              _              < 27 ^ j * 27 := Nat.mul_lt_mul_of_pos_right hih (by decide)
      exact hpow h hh1
    change 0 < 27 ^ h - 17 ^ h; omega
  have hx_ge2 : x ≥ 2 := by
    -- From `boot_check_r7` and `M ≥ 5225419486637257521420827 ≥ 205632218873398596256`,
    -- `arcWeight 88 h * 103 ≤ arcWeight 88 88 * 103 ≤ 10 * 17^87 * N`, so `x ≥ 103 ≥ 2`!
    have h88 : (27 ^ 88 - 17 ^ 88) * 103 ≤ 10 * 17 ^ 87 * N := by
      have h := depth_from_M_min (M_r := 205632218873398596256) (by omega) h17N boot_check_r7
      simpa using h
    have hmono : arcWeight 88 h ≤ 27 ^ 88 - 17 ^ 88 := by
      have h1 := arcWeight_le_self_sub (h2 := 88) (88 - h) h hh1 (by omega)
      rw [arcWeight_self] at h1; omega
    have hscaled : 17 ^ (88 - h) * (denom * 103) ≤ 17 ^ (88 - h) * num := by
      have eL : 17 ^ (88 - h) * (denom * 103) = arcWeight 88 h * 103 := by
        unfold arcWeight; dsimp only [denom]; ac_rfl
      have eR : 17 ^ (88 - h) * num = 10 * 17 ^ 87 * N := by
        dsimp only [num]
        have h17 : 17 ^ (88 - h) * 17 ^ (h - 1) = 17 ^ 87 := by
          rw [← Nat.pow_add]; congr 1; omega
        calc 17 ^ (88 - h) * (10 * 17 ^ (h - 1) * N)
            = 10 * (17 ^ (88 - h) * 17 ^ (h - 1)) * N := by ac_rfl
          _ = 10 * 17 ^ 87 * N := by rw [h17]
      rw [eL, eR]
      exact Nat.le_trans (Nat.mul_le_mul_right 103 hmono) h88
    have h103 : denom * 103 ≤ num :=
      Nat.le_of_mul_le_mul_left hscaled (Nat.pow_pos (by decide : 0 < 17))
    have h2d : 2 * denom ≤ num := by omega
    have hdiv := Nat.div_le_div_right (c := denom) h2d
    rw [Nat.mul_div_cancel _ hdenom_pos] at hdiv
    exact hdiv
  have hx_le : denom * x ≤ num := Nat.mul_div_le num denom
  have hx_gt : denom * (x + 1) > num := by
    have hmod := Nat.mod_lt num hdenom_pos
    have hdiv : denom * x + num % denom = num := Nat.div_add_mod num denom
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rcases Phi_cycle_general_h_bound hd hk hcyc hx_ge2 hx_le with
    ⟨_, _, _, _, FR, _, _, hFR_exp, hFR_prod⟩
  have hM_lt := hRhin88 h M FR.a N x hh1 hh_le hx_ge2 hx_le hx_gt hFR_exp hL1 hFR_prod
  omega

end CollatzLean
