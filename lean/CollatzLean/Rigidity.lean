import CollatzLean.Barrier

/-!
# CollatzLean.Rigidity

Formalization of **Conjecture 28 (Bounded Constant Term)** and **Conjecture 21 (Equivalence-Class Rigidity)**:

1. **Primitive bound (`primitive_bounded`)**: Every primitive `k`-CC reverse map
   `f(k) = (2^a * k + h) / 3^m` satisfies `|h| < (5 / 72) * 2^a * 3^m`
   (written in pure integers as `-5 * 2^a * 3^m < 72 * h ∧ 72 * h < 5 * 2^a * 3^m`).
2. **Composition invariance (`compose_bounded`)**: If `f₁` and `f₂` satisfy `BoundedConst`,
   so does `f₂ ∘ f₁` (contraction factor `7/12 < 1`).
3. **Conjecture 21 (`rigidity_conj21`)**: If two bounded reverse maps `f, g` have the same
   equivalence class (`f.a = g.a`, `f.m = g.m`, `2^a ∣ (f.h - g.h)`, `3^m ∣ (f.h - g.h)`),
   then `f = g`.
-/

namespace CollatzLean

namespace ReverseMap

/-- **Conjecture 28 bound**: `a ≥ 2`, `m ≥ 1`, and `|h| < (5 / 72) * 2^a * 3^m`. -/
def BoundedConst (f : ReverseMap) : Prop :=
  f.a ≥ 2 ∧ f.m ≥ 1 ∧
  -(5 * ((2 ^ f.a : Nat) : Int) * ((3 ^ f.m : Nat) : Int)) < 72 * f.h ∧
  72 * f.h < 5 * ((2 ^ f.a : Nat) : Int) * ((3 ^ f.m : Nat) : Int)

/-- Two reverse maps share the same equivalence class `[f] = [g]` when they have
    the same `(2^a, 3^m)` moduli and induce the same residues mod `3^m` and mod `2^a`
    (equivalently, `2^a ∣ (f.h - g.h)` and `3^m ∣ (f.h - g.h)`). -/
def SameEquivClass (f g : ReverseMap) : Prop :=
  f.a = g.a ∧ f.m = g.m ∧
  ((2 ^ f.a : Nat) : Int) ∣ (f.h - g.h) ∧
  ((3 ^ f.m : Nat) : Int) ∣ (f.h - g.h)

/-- Upper bound on the Collatz constant `c` along any trajectory: `4 * c ≤ 2^A * 3^m`. -/
theorem trajectory_upper_bound {m A c : Nat} (ht : TrajectoryBound m A c) :
    4 * c ≤ 2 ^ A * 3 ^ m := by
  induction ht with
  | base v1 hv1 =>
    have h2 : 4 ≤ 2 ^ v1 := by
      calc 4 = 2 ^ 2 := by rfl
        _    ≤ 2 ^ v1 := Nat.pow_le_pow_right (by decide : 0 < 2) hv1
    have h3 : 4 * 1 ≤ 2 ^ v1 * 3 ^ 1 := by omega
    exact h3
  | @step m A c v hv _ ih =>
    -- Need: `4 * (3 * c + 2^A) ≤ 2^(A + v) * 3^(m + 1)`.
    -- From `ih`: `12 * c ≤ 3 * (2^A * 3^m) = 2^A * 3^(m + 1)`.
    -- Also `4 * 2^A ≤ 2^A * 3^(m + 1)` (since `3^(m + 1) ≥ 3 ≥ 4`? Wait: `m ≥ 1` gives `3^(m+1) ≥ 9`!).
    have hm1 : 1 ≤ m := (trajectory_lower_bound ‹TrajectoryBound m A c›).1
    have h3pow : 9 ≤ 3 ^ (m + 1) := by
      calc 9 = 3 ^ 2 := by rfl
        _    ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have h2pow : 2 * 2 ^ A ≤ 2 ^ (A + v) := by
      calc 2 * 2 ^ A = 2 ^ A * 2 ^ 1 := by rw [Nat.pow_one, Nat.mul_comm]
        _            ≤ 2 ^ A * 2 ^ v := Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_right (by decide : 0 < 2) hv)
        _            = 2 ^ (A + v)   := (Nat.pow_add 2 A v).symm
    have h3succ : 3 ^ (m + 1) = 3 * 3 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h12c : 12 * c ≤ 2 ^ A * 3 ^ (m + 1) := by
      calc 12 * c = 3 * (4 * c) := by omega
        _         ≤ 3 * (2 ^ A * 3 ^ m) := Nat.mul_le_mul_left 3 ih
        _         = 2 ^ A * (3 * 3 ^ m) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ A), Nat.mul_assoc]
        _         = 2 ^ A * 3 ^ (m + 1) := by rw [h3succ]
    have h4a : 4 * 2 ^ A ≤ 2 ^ A * 3 ^ (m + 1) := by
      calc 4 * 2 ^ A = 2 ^ A * 4 := Nat.mul_comm _ _
        _            ≤ 2 ^ A * 3 ^ (m + 1) := Nat.mul_le_mul_left (2 ^ A) (by omega)
    have hsum : 4 * (3 * c + 2 ^ A) ≤ 2 * (2 ^ A * 3 ^ (m + 1)) := by omega
    calc 4 * (3 * c + 2 ^ A)
        ≤ 2 * (2 ^ A * 3 ^ (m + 1)) := hsum
      _ = (2 * 2 ^ A) * 3 ^ (m + 1) := (Nat.mul_assoc 2 (2 ^ A) (3 ^ (m + 1))).symm
      _ ≤ 2 ^ (A + v) * 3 ^ (m + 1) := Nat.mul_le_mul_right (3 ^ (m + 1)) h2pow

/-- **Primitive Constant Bound (Conjecture 28, base case)**:
    Every primitive `k`-CC reverse map satisfies `BoundedConst`. -/
theorem primitive_bounded {m A c s u : Nat} {h : Int}
    (ht : TrajectoryBound m A c)
    (hs : s ≥ 3)
    (hu : 24 * u < 5 * 2 ^ s)
    (hh : 8 * h = ((2 ^ A * u : Nat) : Int) - ((c : Nat) : Int) - ((3 ^ m : Nat) : Int)) :
    BoundedConst ⟨A + s - 3, h, m⟩ := by
  rcases trajectory_lower_bound ht with ⟨hm, hA, _⟩
  have hc_up : 4 * c ≤ 2 ^ A * 3 ^ m := trajectory_upper_bound ht
  unfold BoundedConst
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · -- Lower bound: `-5 * g * j < 72 * h`.
    -- We have `32 * h = 4 * (2^A * u) - 4 * c - 4 * 3^m ≥ -4 * c - 4 * 3^m`.
    -- Since `2^A ≤ g` (`s ≥ 3`) and `4 ≤ g` (`A + s - 3 ≥ 2`),
    -- `4 * c ≤ 2^A * 3^m ≤ g * 3^m` and `4 * 3^m ≤ g * 3^m`, so `32 * h ≥ -2 * g * 3^m`.
    -- Hence `72 * h ≥ -(9/2) * g * 3^m > -5 * g * 3^m` (since `g * 3^m > 0`).
    have h2A_le_g : 2 ^ A ≤ 2 ^ (A + s - 3) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h4_le_g : 4 ≤ 2 ^ (A + s - 3) := by
      calc 4 = 2 ^ 2 := by rfl
        _    ≤ 2 ^ (A + s - 3) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hgj_pos : 0 < 2 ^ (A + s - 3) * 3 ^ m :=
      Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 3))
    have hc_le_gj : 4 * c ≤ 2 ^ (A + s - 3) * 3 ^ m :=
      Nat.le_trans hc_up (Nat.mul_le_mul_right (3 ^ m) h2A_le_g)
    have h4j_le_gj : 4 * 3 ^ m ≤ 2 ^ (A + s - 3) * 3 ^ m :=
      Nat.mul_le_mul_right (3 ^ m) h4_le_g
    -- Cast `2^(A+s-3) * 3^m` to `Int` so `omega` sees the exact product.
    have hcast : ((2 ^ (A + s - 3) * 3 ^ m : Nat) : Int) =
        ((2 ^ (A + s - 3) : Nat) : Int) * ((3 ^ m : Nat) : Int) := Int.natCast_mul _ _
    have h5 : 5 * ((2 ^ (A + s - 3) : Nat) : Int) * ((3 ^ m : Nat) : Int) =
        5 * (((2 ^ (A + s - 3) : Nat) : Int) * ((3 ^ m : Nat) : Int)) := Int.mul_assoc _ _ _
    omega
  · -- Upper bound: `72 * h < 5 * g * j`.
    -- From `24 * u < 5 * 2^s`, we get `3 * (2^A * u) < 5 * g`, so `9 * (2^A * u) < 15 * g`.
    -- Since `m ≥ 1`, `3^m ≥ 3`, so `15 * g ≤ 5 * g * 3^m`.
    -- And `72 * h = 9 * (8 * h) = 9 * (2^A * u) - 9 * c - 9 * 3^m < 9 * (2^A * u) < 5 * g * 3^m`.
    have hg_mul8 : 2 ^ (A + s - 3) * 8 = 2 ^ A * 2 ^ s := by
      have hexp : A + s - 3 + 3 = A + s := by omega
      calc 2 ^ (A + s - 3) * 8
          = 2 ^ (A + s - 3) * 2 ^ 3 := by rfl
        _ = 2 ^ (A + s - 3 + 3)     := (Nat.pow_add 2 _ 3).symm
        _ = 2 ^ (A + s)             := by rw [hexp]
        _ = 2 ^ A * 2 ^ s           := Nat.pow_add 2 A s
    have hu_scaled : 2 ^ A * (24 * u) < 2 ^ A * (5 * 2 ^ s) :=
      Nat.mul_lt_mul_of_pos_left hu (Nat.pow_pos (by decide : 0 < 2))
    have h3u : 3 * (2 ^ A * u) < 5 * 2 ^ (A + s - 3) := by
      have h1 : 2 ^ A * (24 * u) = 8 * (3 * (2 ^ A * u)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ A) 24, Nat.mul_assoc]
        omega
      have h2 : 2 ^ A * (5 * 2 ^ s) = 8 * (5 * 2 ^ (A + s - 3)) := by
        have : 2 ^ A * (5 * 2 ^ s) = 5 * (2 ^ A * 2 ^ s) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ A) 5, Nat.mul_assoc]
        rw [this, ← hg_mul8]
        omega
      omega
    have h3m_ge3 : 3 ≤ 3 ^ m := by
      calc 3 = 3 ^ 1 := by rfl
        _    ≤ 3 ^ m := Nat.pow_le_pow_right (by decide : 0 < 3) hm
    have h15g_le : 15 * 2 ^ (A + s - 3) ≤ 5 * (2 ^ (A + s - 3) * 3 ^ m) := by
      calc 15 * 2 ^ (A + s - 3)
          = 5 * (2 ^ (A + s - 3) * 3) := by omega
        _ ≤ 5 * (2 ^ (A + s - 3) * 3 ^ m) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left (2 ^ (A + s - 3)) h3m_ge3)
    have hcast : ((2 ^ (A + s - 3) * 3 ^ m : Nat) : Int) =
        ((2 ^ (A + s - 3) : Nat) : Int) * ((3 ^ m : Nat) : Int) := Int.natCast_mul _ _
    have h5 : 5 * ((2 ^ (A + s - 3) : Nat) : Int) * ((3 ^ m : Nat) : Int) =
        5 * (((2 ^ (A + s - 3) : Nat) : Int) * ((3 ^ m : Nat) : Int)) := Int.mul_assoc _ _ _
    omega

/-- **Composition Invariance (Conjecture 28, inductive step)**:
    If `f₁` and `f₂` satisfy `BoundedConst`, then `f₂ ∘ f₁` also satisfies `BoundedConst`
    (with contraction factor `1/3 + 1/4 = 7/12 < 1`). -/
theorem compose_bounded {f1 f2 : ReverseMap}
    (hb1 : f1.BoundedConst) (hb2 : f2.BoundedConst) :
    (f2.compose f1).BoundedConst := by
  rcases hb1 with ⟨ha1, hm1, hlo1, hhi1⟩
  rcases hb2 with ⟨ha2, hm2, hlo2, hhi2⟩
  unfold BoundedConst compose
  dsimp only
  let g1 : Int := ((2 ^ f1.a : Nat) : Int)
  let g2 : Int := ((2 ^ f2.a : Nat) : Int)
  let j1 : Int := ((3 ^ f1.m : Nat) : Int)
  let j2 : Int := ((3 ^ f2.m : Nat) : Int)
  have hg1_ge4 : 4 ≤ g1 := by
    have : 4 ≤ 2 ^ f1.a := by
      calc 4 = 2 ^ 2 := by rfl
        _    ≤ 2 ^ f1.a := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
    omega
  have hj2_ge3 : 3 ≤ j2 := by
    have : 3 ≤ 3 ^ f2.m := by
      calc 3 = 3 ^ 1 := by rfl
        _    ≤ 3 ^ f2.m := Nat.pow_le_pow_right (by decide : 0 < 3) hm2
    omega
  have hg2_pos : 0 < g2 := by
    have : 0 < 2 ^ f2.a := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hj1_pos : 0 < j1 := by
    have : 0 < 3 ^ f1.m := Nat.pow_pos (by decide : 0 < 3)
    omega
  have hpow2 : ((2 ^ (f1.a + f2.a) : Nat) : Int) = g1 * g2 := by
    rw [Nat.pow_add, Int.natCast_mul]
  have hpow3 : ((3 ^ (f1.m + f2.m) : Nat) : Int) = j1 * j2 := by
    rw [Nat.pow_add, Int.natCast_mul]
  rw [hpow2, hpow3]
  -- Useful positive-product facts:
  have hB1_pos : 0 < 5 * g1 * j1 * g2 := by
    have h1 : 0 < 5 * g1 := by omega
    have h2 : 0 < 5 * g1 * j1 := Int.mul_pos h1 hj1_pos
    exact Int.mul_pos h2 hg2_pos
  have hB2_pos : 0 < 5 * g2 * j2 * j1 := by
    have h1 : 0 < 5 * g2 := by omega
    have h2 : 0 < 5 * g2 * j2 := Int.mul_pos h1 (by omega)
    exact Int.mul_pos h2 hj1_pos
  have hterm1 : 3 * (5 * g1 * j1 * g2) ≤ 5 * (g1 * g2) * (j1 * j2) := by
    have h := Int.mul_le_mul_of_nonneg_left hj2_ge3 (Int.le_of_lt hB1_pos)
    have e1 : 5 * g1 * j1 * g2 * 3 = 3 * (5 * g1 * j1 * g2) := Int.mul_comm _ _
    have e2 : 5 * g1 * j1 * g2 * j2 = 5 * (g1 * g2) * (j1 * j2) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm j1 g2 j2]
    rw [e1, e2] at h
    exact h
  have hterm2 : 4 * (5 * g2 * j2 * j1) ≤ 5 * (g1 * g2) * (j1 * j2) := by
    have h := Int.mul_le_mul_of_nonneg_left hg1_ge4 (Int.le_of_lt hB2_pos)
    have e1 : 5 * g2 * j2 * j1 * 4 = 4 * (5 * g2 * j2 * j1) := Int.mul_comm _ _
    have e2 : 5 * g2 * j2 * j1 * g1 = 5 * (g1 * g2) * (j1 * j2) := by
      have : g2 * j2 * j1 * g1 = g1 * g2 * (j1 * j2) := by
        rw [Int.mul_comm (g2 * j2 * j1) g1]
        simp only [Int.mul_assoc]
        rw [Int.mul_comm j2 j1]
      calc 5 * g2 * j2 * j1 * g1
          = 5 * (g2 * j2 * j1 * g1) := by simp only [Int.mul_assoc]
        _ = 5 * (g1 * g2 * (j1 * j2)) := by rw [this]
        _ = 5 * (g1 * g2) * (j1 * j2) := by simp only [Int.mul_assoc]
    rw [e1, e2] at h
    exact h
  have hlhs_eq : 72 * (g2 * f1.h + j1 * f2.h) = g2 * (72 * f1.h) + j1 * (72 * f2.h) := by
    rw [Int.mul_add]
    have e1 : 72 * (g2 * f1.h) = g2 * (72 * f1.h) := by
      rw [← Int.mul_assoc, Int.mul_comm 72 g2, Int.mul_assoc]
    have e2 : 72 * (j1 * f2.h) = j1 * (72 * f2.h) := by
      rw [← Int.mul_assoc, Int.mul_comm 72 j1, Int.mul_assoc]
    rw [e1, e2]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · -- Lower bound: `-5 * (g1 * g2) * (j1 * j2) < 72 * (g2 * f1.h + j1 * f2.h)`
    have h1 := Int.mul_lt_mul_of_pos_left hlo1 hg2_pos
    have h2 := Int.mul_lt_mul_of_pos_left hlo2 hj1_pos
    have e1 : g2 * -(5 * g1 * j1) = -(5 * g1 * j1 * g2) := by
      rw [Int.mul_neg, Int.mul_comm g2 (5 * g1 * j1)]
    have e2 : j1 * -(5 * g2 * j2) = -(5 * g2 * j2 * j1) := by
      rw [Int.mul_neg, Int.mul_comm j1 (5 * g2 * j2)]
    rw [e1] at h1
    rw [e2] at h2
    change -(5 * (g1 * g2) * (j1 * j2)) < 72 * (g2 * f1.h + j1 * f2.h)
    rw [hlhs_eq]
    omega
  · -- Upper bound: `72 * (g2 * f1.h + j1 * f2.h) < 5 * (g1 * g2) * (j1 * j2)`
    have h1 := Int.mul_lt_mul_of_pos_left hhi1 hg2_pos
    have h2 := Int.mul_lt_mul_of_pos_left hhi2 hj1_pos
    have e1 : g2 * (5 * g1 * j1) = 5 * g1 * j1 * g2 := Int.mul_comm _ _
    have e2 : j1 * (5 * g2 * j2) = 5 * g2 * j2 * j1 := Int.mul_comm _ _
    rw [e1] at h1
    rw [e2] at h2
    change 72 * (g2 * f1.h + j1 * f2.h) < 5 * (g1 * g2) * (j1 * j2)
    rw [hlhs_eq]
    omega

/-- Helper: `2^a` and `3^m` are coprime (`Nat.gcd (2^a) (3^m) = 1`). -/
private theorem coprime_two_pow_three_pow (a m : Nat) : Nat.Coprime (2 ^ a) (3 ^ m) :=
  (by decide : Nat.Coprime 2 3).pow a m

/-- Helper: If `2^a ∣ d` and `3^m ∣ d` in `Int`, then `(2^a * 3^m) ∣ d`. -/
private theorem dvd_mul_of_coprime_pows {a m : Nat} {d : Int}
    (h2 : ((2 ^ a : Nat) : Int) ∣ d)
    (h3 : ((3 ^ m : Nat) : Int) ∣ d) :
    ((2 ^ a : Nat) : Int) * ((3 ^ m : Nat) : Int) ∣ d := by
  have hnat2 : 2 ^ a ∣ d.natAbs := Int.ofNat_dvd_left.mp h2
  have hnat3 : 3 ^ m ∣ d.natAbs := Int.ofNat_dvd_left.mp h3
  have hmul : 2 ^ a * 3 ^ m ∣ d.natAbs :=
    (coprime_two_pow_three_pow a m).mul_dvd_of_dvd_of_dvd hnat2 hnat3
  rw [← Int.natCast_mul]
  exact Int.ofNat_dvd_left.mpr hmul

/-- **Conjecture 21 (Equivalence-Class Rigidity)**:
    If two `BoundedConst` reverse maps `f, g` have the same equivalence class,
    then `f = g`. -/
theorem rigidity_conj21 {f g : ReverseMap}
    (hf : f.BoundedConst) (hg : g.BoundedConst)
    (heq : f.SameEquivClass g) :
    f = g := by
  rcases heq with ⟨ha, hm, hdvd2, hdvd3⟩
  rcases hf with ⟨_, _, hflo, hfhi⟩
  rcases hg with ⟨_, _, hglo, hghi⟩
  -- Rewrite `g.a` and `g.m` to `f.a` and `f.m`.
  rw [← ha, ← hm] at hglo hghi
  -- Since `2^a ∣ (f.h - g.h)` and `3^m ∣ (f.h - g.h)`, their product `M = 2^a * 3^m` divides `f.h - g.h`.
  let M : Int := ((2 ^ f.a : Nat) : Int) * ((3 ^ f.m : Nat) : Int)
  have hdvd : M ∣ (f.h - g.h) := dvd_mul_of_coprime_pows hdvd2 hdvd3
  rcases hdvd with ⟨q, hq⟩
  have h5 : 5 * ((2 ^ f.a : Nat) : Int) * ((3 ^ f.m : Nat) : Int) = 5 * M := Int.mul_assoc _ _ _
  rw [h5] at hflo hfhi hglo hghi
  -- From `BoundedConst`, `72 * |f.h - g.h| < 10 * M < 72 * M`, so `|f.h - g.h| < M`.
  have hM_pos : 0 < M :=
    Int.mul_pos (by have : 0 < 2 ^ f.a := Nat.pow_pos (by decide : 0 < 2); omega)
                (by have : 0 < 3 ^ f.m := Nat.pow_pos (by decide : 0 < 3); omega)
  have hbound_hi : M * q < M := by omega
  have hbound_lo : -M < M * q := by omega
  -- Since `M > 0` and `-M < M * q < M`, we must have `q = 0`.
  have hq0 : q = 0 := by
    cases Int.lt_trichotomy q 0 with
    | inl hneg =>
      have hle : q ≤ -1 := by omega
      have hmul : M * q ≤ M * (-1) := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hM_pos)
      omega
    | inr hrest =>
      cases hrest with
      | inl hzero => exact hzero
      | inr hpos =>
        have hge : 1 ≤ q := by omega
        have hmul : M * 1 ≤ M * q := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hM_pos)
        omega
  have hh : f.h = g.h := by
    rw [hq0, Int.mul_zero] at hq
    omega
  -- Two structures with equal fields are equal!
  cases f; cases g
  simp only [ReverseMap.mk.injEq] at *
  exact ⟨ha, hh, hm⟩

end ReverseMap

end CollatzLean
