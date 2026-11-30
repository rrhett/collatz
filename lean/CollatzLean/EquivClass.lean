import CollatzLean.Rigidity

/-!
# CollatzLean.EquivClass

Formalization of **Reverse Function Equivalence Classes** (`Definition 5`) and
**Conjectures 22, 24a, and 26**:

1. **Extended Euclidean Algorithm (`extGcd`, `extGcd_spec`)**:
   Self-contained Bézout coefficients for `Nat.gcd a b` in pure Lean 4.
2. **Equivalence class structure (`EquivClass`, `ReverseMap.equivClass`)**:
   Every reverse map `f(k) = (2^a * k + h) / 3^m` determines a canonical pair of residues
   `[f] = [(domRes mod 3^m), (codRes mod 2^a)]` computed via the Bézout identity for
   `gcd(2^a, 3^m) = 1`.
3. **Conjecture 26 (`inDomain_iff_modEq`, `inCodomain_iff_modEq`, `domRes_eq_of_inv`, `codRes_eq_of_inv`)**:
   `3^m ∣ (2^a * k + h) ↔ k ≡ -g⁻¹ * h (mod 3^m)` and
   `2^a ∣ (3^m * y - h) ↔ y ≡ j⁻¹ * h (mod 2^a)`.
4. **Link to Rigidity (`equivClass_eq_iff_sameEquivClass`, `rigidity_of_equivClass_eq`)**:
   `f.equivClass = g.equivClass ↔ f.SameEquivClass g`, giving `f = g` for bounded maps.
5. **Conjecture 22 (`compose_equivClass_moduli`, `compose_inDomain_iff`, `compose_inCodomain_iff`)**:
   Composition multiplies the domain (`3^m`) and codomain (`2^a`) moduli:
   `(f₂ ∘ f₁)` has exponents `m₁ + m₂` and `a₁ + a₂`, with exact domain/codomain lifting.
6. **Conjecture 24a (`compose_domRes_modEq`, `compose_domRes_ge`)** and its codomain dual
   **(`compose_codRes_modEq`, `compose_codRes_ge`)**:
   For `f₂ ∘ f₁`, the domain residue satisfies `(f₂ ∘ f₁).domRes ≡ f₁.domRes (mod 3^{m₁})`
   and `f₁.domRes ≤ (f₂ ∘ f₁).domRes`; dually, `(f₂ ∘ f₁).codRes ≡ f₂.codRes (mod 2^{a₂})`
   and `f₂.codRes ≤ (f₂ ∘ f₁).codRes`.
-/

namespace CollatzLean

/-- Extended Euclidean algorithm on `Nat`: returns `(x, y)` such that
    `a * x + b * y = Nat.gcd a b`. -/
def extGcd (a b : Nat) : Int × Int :=
  if a = 0 then
    (0, 1)
  else
    let p := extGcd (b % a) a
    (p.2 - ((b / a : Nat) : Int) * p.1, p.1)
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero ‹¬a = 0›)

/-- Bézout identity for `extGcd`: `a * x + b * y = Nat.gcd a b`. -/
theorem extGcd_spec (a b : Nat) :
    ((a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2) = (Nat.gcd a b : Int) := by
  induction a, b using extGcd.induct with
  | case1 b =>
    unfold extGcd
    simp [Nat.gcd_zero_left]
  | case2 a b ha ih =>
    rw [extGcd]
    simp only [ha, ite_false]
    have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
    have hdivZ : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hdiv
      simpa [Int.natCast_add, Int.natCast_mul] using this
    have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
    rw [hgcd, ← ih]
    let x := (extGcd (b % a) a).1
    let y := (extGcd (b % a) a).2
    change (a : Int) * (y - ((b / a : Nat) : Int) * x) + (b : Int) * x =
      ((b % a : Nat) : Int) * x + (a : Int) * y
    rw [hdivZ, Int.mul_sub, Int.add_mul, Int.mul_assoc]
    omega

/-- The equivalence class `[F] = [(domRes mod 3^m), (codRes mod 2^a)]` of a reverse map. -/
structure EquivClass where
  domRes : Int
  m : Nat
  codRes : Int
  a : Nat
  deriving Repr, DecidableEq

namespace ReverseMap

/-- Domain membership: `k` is in the integer domain of `f` iff `3^m ∣ (2^a * k + h)`. -/
def InDomain (f : ReverseMap) (k : Int) : Prop :=
  ((3 ^ f.m : Nat) : Int) ∣ (((2 ^ f.a : Nat) : Int) * k + f.h)

/-- Codomain membership: `y` is in the integer domain of `f⁻¹` iff `2^a ∣ (3^m * y - h)`. -/
def InCodomain (f : ReverseMap) (y : Int) : Prop :=
  ((2 ^ f.a : Nat) : Int) ∣ (((3 ^ f.m : Nat) : Int) * y - f.h)

/-- Exact integer evaluation of `f` (meaningful when `f.InDomain k`). -/
def eval (f : ReverseMap) (k : Int) : Int :=
  (((2 ^ f.a : Nat) : Int) * k + f.h) / ((3 ^ f.m : Nat) : Int)

/-- Exact integer evaluation of `f⁻¹` (meaningful when `f.InCodomain y`). -/
def evalInv (f : ReverseMap) (y : Int) : Int :=
  (((3 ^ f.m : Nat) : Int) * y - f.h) / ((2 ^ f.a : Nat) : Int)

/-- Canonical domain residue `domRes ∈ [0, 3^m - 1]` satisfying `2^a * domRes + h ≡ 0 (mod 3^m)`. -/
def domRes (f : ReverseMap) : Int :=
  (-(extGcd (2 ^ f.a) (3 ^ f.m)).1 * f.h) % ((3 ^ f.m : Nat) : Int)

/-- Canonical codomain residue `codRes ∈ [0, 2^a - 1]` satisfying `3^m * codRes - h ≡ 0 (mod 2^a)`. -/
def codRes (f : ReverseMap) : Int :=
  ((extGcd (2 ^ f.a) (3 ^ f.m)).2 * f.h) % ((2 ^ f.a : Nat) : Int)

/-- The equivalence class `[f] = [(f.domRes mod 3^f.m), (f.codRes mod 2^f.a)]`. -/
def equivClass (f : ReverseMap) : EquivClass where
  domRes := f.domRes
  m := f.m
  codRes := f.codRes
  a := f.a

/-! ### Helper Lemmas for Coprimality & Modular Arithmetic -/

private theorem two_pow_pos_int (a : Nat) : (0 : Int) < ((2 ^ a : Nat) : Int) := by
  have : 0 < 2 ^ a := Nat.pow_pos (by decide : 0 < 2)
  omega

private theorem three_pow_pos_int (m : Nat) : (0 : Int) < ((3 ^ m : Nat) : Int) := by
  have : 0 < 3 ^ m := Nat.pow_pos (by decide : 0 < 3)
  omega

private theorem coprime_two_three (a m : Nat) : Nat.Coprime (2 ^ a) (3 ^ m) :=
  (by decide : Nat.Coprime 2 3).pow a m

private theorem bezout_two_three (a m : Nat) :
    ((2 ^ a : Nat) : Int) * (extGcd (2 ^ a) (3 ^ m)).1 +
    ((3 ^ m : Nat) : Int) * (extGcd (2 ^ a) (3 ^ m)).2 = 1 := by
  have h := extGcd_spec (2 ^ a) (3 ^ m)
  rw [coprime_two_three a m] at h
  exact h

private theorem dvd_cancel_coprime_nat {p q : Nat} {x : Int} (hcop : Nat.Coprime p q)
    (hdvd : (q : Int) ∣ (p : Int) * x) : (q : Int) ∣ x := by
  have hbez : (p : Int) * (extGcd p q).1 + (q : Int) * (extGcd p q).2 = 1 := by
    have h := extGcd_spec p q
    rw [hcop] at h
    exact h
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k * (extGcd p q).1 + x * (extGcd p q).2, ?_⟩
  have h1 : x = ((p : Int) * x) * (extGcd p q).1 + (q : Int) * (x * (extGcd p q).2) := by
    have hx : x = x * ((p : Int) * (extGcd p q).1 + (q : Int) * (extGcd p q).2) := by
      rw [hbez, Int.mul_one]
    rw [Int.mul_add] at hx
    have e1 : x * ((p : Int) * (extGcd p q).1) = ((p : Int) * x) * (extGcd p q).1 := by
      rw [← Int.mul_assoc, Int.mul_comm x (p : Int)]
    have e2 : x * ((q : Int) * (extGcd p q).2) = (q : Int) * (x * (extGcd p q).2) := by
      rw [← Int.mul_assoc, Int.mul_comm x (q : Int), Int.mul_assoc]
    rw [e1, e2] at hx
    exact hx
  rw [hk] at h1
  rw [Int.mul_add, ← Int.mul_assoc]
  exact h1

private theorem dvd_sub_iff_emod_eq {x y d : Int} :
    d ∣ (x - y) ↔ x % d = y % d := by
  constructor
  · rintro ⟨k, hk⟩
    have hx : x = y + d * k := by omega
    rw [hx, Int.add_mul_emod_self_left]
  · intro hmod
    refine ⟨x / d - y / d, ?_⟩
    have hx := Int.mul_ediv_add_emod x d
    have hy := Int.mul_ediv_add_emod y d
    rw [Int.mul_sub]
    omega

/-! ### Canonical Range Bounds -/

theorem domRes_nonneg (f : ReverseMap) : 0 ≤ f.domRes :=
  Int.emod_nonneg _ (Int.ne_of_gt (three_pow_pos_int f.m))

theorem domRes_lt (f : ReverseMap) : f.domRes < ((3 ^ f.m : Nat) : Int) :=
  Int.emod_lt_of_pos _ (three_pow_pos_int f.m)

theorem codRes_nonneg (f : ReverseMap) : 0 ≤ f.codRes :=
  Int.emod_nonneg _ (Int.ne_of_gt (two_pow_pos_int f.a))

theorem codRes_lt (f : ReverseMap) : f.codRes < ((2 ^ f.a : Nat) : Int) :=
  Int.emod_lt_of_pos _ (two_pow_pos_int f.a)

/-! ### Conjecture 26: Equivalence Formula for Domain & Codomain Residues -/

/-- **Conjecture 26 (Domain characterization)**:
    `k` is in the domain of `f` iff `k % 3^m = f.domRes` (where `f.domRes = (-g⁻¹ * h) % 3^m`). -/
theorem inDomain_iff_modEq (f : ReverseMap) (k : Int) :
    f.InDomain k ↔ k % ((3 ^ f.m : Nat) : Int) = f.domRes := by
  unfold InDomain domRes
  let g : Int := ((2 ^ f.a : Nat) : Int)
  let j : Int := ((3 ^ f.m : Nat) : Int)
  let gInv : Int := (extGcd (2 ^ f.a) (3 ^ f.m)).1
  let jInv : Int := (extGcd (2 ^ f.a) (3 ^ f.m)).2
  have hbez : g * gInv + j * jInv = 1 := bezout_two_three f.a f.m
  have hrel : g * (k - (-gInv * f.h)) = (g * k + f.h) - j * (jInv * f.h) := by
    have h1 : g * (-gInv * f.h) = -(g * gInv * f.h) := by
      rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc]
    have h2 : g * gInv * f.h = f.h - j * (jInv * f.h) := by
      have hg : g * gInv = 1 - j * jInv := by omega
      rw [hg, Int.sub_mul, Int.one_mul, Int.mul_assoc]
    rw [Int.mul_sub, h1, h2]
    omega
  change j ∣ (g * k + f.h) ↔ k % j = (-gInv * f.h) % j
  constructor
  · intro hdvd
    have hdvd_prod : j ∣ g * (k - (-gInv * f.h)) := by
      rw [hrel]
      exact Int.dvd_sub hdvd ⟨jInv * f.h, rfl⟩
    have hdvd_sub : j ∣ (k - (-gInv * f.h)) :=
      dvd_cancel_coprime_nat (coprime_two_three f.a f.m) hdvd_prod
    exact (dvd_sub_iff_emod_eq).mp hdvd_sub
  · intro hmod
    have hdvd_sub : j ∣ (k - (-gInv * f.h)) := (dvd_sub_iff_emod_eq).mpr hmod
    have hdvd_prod : j ∣ g * (k - (-gInv * f.h)) := Int.dvd_trans hdvd_sub ⟨g, Int.mul_comm _ _⟩
    rw [hrel] at hdvd_prod
    have hsum : (g * k + f.h) = ((g * k + f.h) - j * (jInv * f.h)) + j * (jInv * f.h) := by omega
    rw [hsum]
    exact Int.dvd_add hdvd_prod ⟨jInv * f.h, rfl⟩

/-- **Conjecture 26 (Codomain characterization)**:
    `y` is in the codomain of `f` (domain of `f⁻¹`) iff `y % 2^a = f.codRes`
    (where `f.codRes = (j⁻¹ * h) % 2^a`). -/
theorem inCodomain_iff_modEq (f : ReverseMap) (y : Int) :
    f.InCodomain y ↔ y % ((2 ^ f.a : Nat) : Int) = f.codRes := by
  unfold InCodomain codRes
  let g : Int := ((2 ^ f.a : Nat) : Int)
  let j : Int := ((3 ^ f.m : Nat) : Int)
  let gInv : Int := (extGcd (2 ^ f.a) (3 ^ f.m)).1
  let jInv : Int := (extGcd (2 ^ f.a) (3 ^ f.m)).2
  have hbez : g * gInv + j * jInv = 1 := bezout_two_three f.a f.m
  have hrel : j * (y - jInv * f.h) = (j * y - f.h) + g * (gInv * f.h) := by
    have h1 : j * (jInv * f.h) = (j * jInv) * f.h := (Int.mul_assoc _ _ _).symm
    have h2 : (j * jInv) * f.h = f.h - g * (gInv * f.h) := by
      have hj' : j * jInv = 1 - g * gInv := by omega
      rw [hj', Int.sub_mul, Int.one_mul, Int.mul_assoc]
    rw [Int.mul_sub, h1, h2]
    omega
  change g ∣ (j * y - f.h) ↔ y % g = (jInv * f.h) % g
  constructor
  · intro hdvd
    have hdvd_prod : g ∣ j * (y - jInv * f.h) := by
      rw [hrel]
      exact Int.dvd_add hdvd ⟨gInv * f.h, rfl⟩
    have hdvd_sub : g ∣ (y - jInv * f.h) :=
      dvd_cancel_coprime_nat (coprime_two_three f.a f.m).symm hdvd_prod
    exact (dvd_sub_iff_emod_eq).mp hdvd_sub
  · intro hmod
    have hdvd_sub : g ∣ (y - jInv * f.h) := (dvd_sub_iff_emod_eq).mpr hmod
    have hdvd_prod : g ∣ j * (y - jInv * f.h) := Int.dvd_trans hdvd_sub ⟨j, Int.mul_comm _ _⟩
    rw [hrel] at hdvd_prod
    have hdiff : (j * y - f.h) = ((j * y - f.h) + g * (gInv * f.h)) - g * (gInv * f.h) := by omega
    rw [hdiff]
    exact Int.dvd_sub hdvd_prod ⟨gInv * f.h, rfl⟩

/-- `f.domRes` itself is in the domain of `f`. -/
theorem domRes_inDomain (f : ReverseMap) : f.InDomain f.domRes := by
  rw [inDomain_iff_modEq]
  exact Int.emod_eq_of_lt (domRes_nonneg f) (domRes_lt f)

/-- `f.codRes` itself is in the codomain of `f`. -/
theorem codRes_inCodomain (f : ReverseMap) : f.InCodomain f.codRes := by
  rw [inCodomain_iff_modEq]
  exact Int.emod_eq_of_lt (codRes_nonneg f) (codRes_lt f)

/-- **Conjecture 26 (Inverse-independent domain formula)**:
    For *any* modular inverse `gInv` of `2^a (mod 3^m)`, `f.domRes = (-gInv * f.h) % 3^m`. -/
theorem domRes_eq_of_inv (f : ReverseMap) (gInv : Int)
    (hinv : ((3 ^ f.m : Nat) : Int) ∣ (((2 ^ f.a : Nat) : Int) * gInv - 1)) :
    f.domRes = (-gInv * f.h) % ((3 ^ f.m : Nat) : Int) := by
  symm
  rw [← inDomain_iff_modEq]
  unfold InDomain
  rcases hinv with ⟨q, hq⟩
  refine ⟨-q * f.h, ?_⟩
  have h1 : ((2 ^ f.a : Nat) : Int) * (-gInv * f.h) + f.h =
      -((((2 ^ f.a : Nat) : Int) * gInv - 1) * f.h) := by
    rw [Int.sub_mul, Int.one_mul, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc]
    omega
  rw [h1, hq]
  rw [Int.mul_assoc, ← Int.mul_neg, ← Int.neg_mul]

/-- **Conjecture 26 (Inverse-independent codomain formula)**:
    For *any* modular inverse `jInv` of `3^m (mod 2^a)`, `f.codRes = (jInv * f.h) % 2^a`. -/
theorem codRes_eq_of_inv (f : ReverseMap) (jInv : Int)
    (hinv : ((2 ^ f.a : Nat) : Int) ∣ (((3 ^ f.m : Nat) : Int) * jInv - 1)) :
    f.codRes = (jInv * f.h) % ((2 ^ f.a : Nat) : Int) := by
  symm
  rw [← inCodomain_iff_modEq]
  unfold InCodomain
  rcases hinv with ⟨q, hq⟩
  refine ⟨q * f.h, ?_⟩
  have h1 : ((3 ^ f.m : Nat) : Int) * (jInv * f.h) - f.h =
      (((3 ^ f.m : Nat) : Int) * jInv - 1) * f.h := by
    rw [Int.sub_mul, Int.one_mul, ← Int.mul_assoc]
  rw [h1, hq, Int.mul_assoc]

/-! ### Link to `SameEquivClass` & Conjecture 21 Rigidity -/

/-- `f.equivClass = g.equivClass` if and only if `f.SameEquivClass g`. -/
theorem equivClass_eq_iff_sameEquivClass (f g : ReverseMap) :
    f.equivClass = g.equivClass ↔ f.SameEquivClass g := by
  unfold equivClass SameEquivClass
  constructor
  · intro heq
    injection heq with hdom hm hcod ha
    refine ⟨ha, hm, ?_, ?_⟩
    · -- `2^f.a ∣ (f.h - g.h)` from `f.codRes = g.codRes`
      have hf : f.InCodomain f.codRes := codRes_inCodomain f
      have hg : g.InCodomain f.codRes := by
        rw [hcod]
        exact codRes_inCodomain g
      unfold InCodomain at hf hg
      rw [← ha, ← hm] at hg
      have hsub := Int.dvd_sub hg hf
      have heq' : (((3 ^ f.m : Nat) : Int) * f.codRes - g.h) -
                  (((3 ^ f.m : Nat) : Int) * f.codRes - f.h) = f.h - g.h := by omega
      rw [heq'] at hsub
      exact hsub
    · -- `3^f.m ∣ (f.h - g.h)` from `f.domRes = g.domRes`
      have hf : f.InDomain f.domRes := domRes_inDomain f
      have hg : g.InDomain f.domRes := by
        rw [hdom]
        exact domRes_inDomain g
      unfold InDomain at hf hg
      rw [← ha, ← hm] at hg
      have hsub := Int.dvd_sub hf hg
      have heq' : (((2 ^ f.a : Nat) : Int) * f.domRes + f.h) -
                  (((2 ^ f.a : Nat) : Int) * f.domRes + g.h) = f.h - g.h := by omega
      rw [heq'] at hsub
      exact hsub
  · rintro ⟨ha, hm, hdvd2, hdvd3⟩
    have hdom : f.domRes = g.domRes := by
      have hf : f.InDomain f.domRes := domRes_inDomain f
      have hg : g.InDomain f.domRes := by
        unfold InDomain at hf ⊢
        rw [← ha, ← hm]
        have heq' : ((2 ^ f.a : Nat) : Int) * f.domRes + g.h =
            (((2 ^ f.a : Nat) : Int) * f.domRes + f.h) - (f.h - g.h) := by omega
        rw [heq']
        exact Int.dvd_sub hf hdvd3
      rw [inDomain_iff_modEq] at hg
      rw [← hm] at hg
      rw [Int.emod_eq_of_lt (domRes_nonneg f) (domRes_lt f)] at hg
      exact hg
    have hcod : f.codRes = g.codRes := by
      have hf : f.InCodomain f.codRes := codRes_inCodomain f
      have hg : g.InCodomain f.codRes := by
        unfold InCodomain at hf ⊢
        rw [← ha, ← hm]
        have heq' : ((3 ^ f.m : Nat) : Int) * f.codRes - g.h =
            (((3 ^ f.m : Nat) : Int) * f.codRes - f.h) + (f.h - g.h) := by omega
        rw [heq']
        exact Int.dvd_add hf hdvd2
      rw [inCodomain_iff_modEq] at hg
      rw [← ha] at hg
      rw [Int.emod_eq_of_lt (codRes_nonneg f) (codRes_lt f)] at hg
      exact hg
    simp [hdom, hm, hcod, ha]

/-- **Conjecture 21 (EquivalenceClass form)**:
    Two bounded reverse maps with equal `EquivClass` are equal. -/
theorem rigidity_of_equivClass_eq {f g : ReverseMap}
    (hf : f.BoundedConst) (hg : g.BoundedConst)
    (heq : f.equivClass = g.equivClass) :
    f = g :=
  rigidity_conj21 hf hg ((equivClass_eq_iff_sameEquivClass f g).mp heq)

/-! ### Conjecture 22: Modulus Multiplication under Composition -/

/-- **Conjecture 22 (Modulus multiplication)**:
    Composing `f₂ ∘ f₁` multiplies the domain modulus (`3^(m₁+m₂) = 3^m₁ * 3^m₂`) and
    codomain modulus (`2^(a₁+a₂) = 2^a₁ * 2^a₂`). -/
theorem compose_equivClass_moduli (f2 f1 : ReverseMap) :
    (f2.compose f1).equivClass.m = f1.equivClass.m + f2.equivClass.m ∧
    (f2.compose f1).equivClass.a = f1.equivClass.a + f2.equivClass.a := by
  exact ⟨rfl, rfl⟩

/-- Semantic domain characterization of composition:
    `k` is in the domain of `f₂ ∘ f₁` iff `k` is in the domain of `f₁` and `f₁(k)` is in
    the domain of `f₂`. -/
theorem compose_inDomain_iff (f2 f1 : ReverseMap) (k : Int) :
    (f2.compose f1).InDomain k ↔ f1.InDomain k ∧ f2.InDomain (f1.eval k) := by
  unfold InDomain compose eval
  dsimp only
  let g1 : Int := ((2 ^ f1.a : Nat) : Int)
  let g2 : Int := ((2 ^ f2.a : Nat) : Int)
  let j1 : Int := ((3 ^ f1.m : Nat) : Int)
  let j2 : Int := ((3 ^ f2.m : Nat) : Int)
  have hpow2 : ((2 ^ (f1.a + f2.a) : Nat) : Int) = g1 * g2 := by
    rw [Nat.pow_add, Int.natCast_mul]
  have hpow3 : ((3 ^ (f1.m + f2.m) : Nat) : Int) = j1 * j2 := by
    rw [Nat.pow_add, Int.natCast_mul]
  rw [hpow2, hpow3]
  change (j1 * j2) ∣ (g1 * g2 * k + (g2 * f1.h + j1 * f2.h)) ↔
    j1 ∣ (g1 * k + f1.h) ∧ j2 ∣ (g2 * ((g1 * k + f1.h) / j1) + f2.h)
  have hnum : g1 * g2 * k + (g2 * f1.h + j1 * f2.h) = g2 * (g1 * k + f1.h) + j1 * f2.h := by
    have e1 : g1 * g2 * k = g2 * (g1 * k) := by
      rw [Int.mul_comm g1 g2, Int.mul_assoc]
    rw [e1, Int.mul_add, Int.add_assoc]
  rw [hnum]
  constructor
  · intro hdvd
    have hdvd_j1_full : j1 ∣ g2 * (g1 * k + f1.h) + j1 * f2.h :=
      Int.dvd_trans ⟨j2, rfl⟩ hdvd
    have hdvd_j1_prod : j1 ∣ g2 * (g1 * k + f1.h) := by
      have heq : g2 * (g1 * k + f1.h) = (g2 * (g1 * k + f1.h) + j1 * f2.h) - j1 * f2.h := by omega
      rw [heq]
      exact Int.dvd_sub hdvd_j1_full ⟨f2.h, rfl⟩
    have hf1 : j1 ∣ g1 * k + f1.h :=
      dvd_cancel_coprime_nat (coprime_two_three f2.a f1.m) hdvd_j1_prod
    refine ⟨hf1, ?_⟩
    have hmul : j1 * ((g1 * k + f1.h) / j1) = g1 * k + f1.h := Int.mul_ediv_cancel' hf1
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hfact : j1 * (g2 * ((g1 * k + f1.h) / j1) + f2.h) = j1 * (j2 * q) := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm j1 g2, Int.mul_assoc, hmul, ← Int.mul_assoc]
      exact hq
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (three_pow_pos_int f1.m)) hfact
  · rintro ⟨hf1, hf2⟩
    have hmul : j1 * ((g1 * k + f1.h) / j1) = g1 * k + f1.h := Int.mul_ediv_cancel' hf1
    rcases hf2 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc g2 * (g1 * k + f1.h) + j1 * f2.h
        = g2 * (j1 * ((g1 * k + f1.h) / j1)) + j1 * f2.h := by rw [hmul]
      _ = j1 * (g2 * ((g1 * k + f1.h) / j1) + f2.h) := by
            rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm g2 j1, Int.mul_assoc]
      _ = j1 * (j2 * q) := by rw [hq]
      _ = (j1 * j2) * q := (Int.mul_assoc _ _ _).symm

/-- Semantic codomain characterization of composition:
    `y` is in the codomain of `f₂ ∘ f₁` iff `y` is in the codomain of `f₂` and `f₂⁻¹(y)` is in
    the codomain of `f₁`. -/
theorem compose_inCodomain_iff (f2 f1 : ReverseMap) (y : Int) :
    (f2.compose f1).InCodomain y ↔ f2.InCodomain y ∧ f1.InCodomain (f2.evalInv y) := by
  unfold InCodomain compose evalInv
  dsimp only
  let g1 : Int := ((2 ^ f1.a : Nat) : Int)
  let g2 : Int := ((2 ^ f2.a : Nat) : Int)
  let j1 : Int := ((3 ^ f1.m : Nat) : Int)
  let j2 : Int := ((3 ^ f2.m : Nat) : Int)
  have hpow2 : ((2 ^ (f1.a + f2.a) : Nat) : Int) = g1 * g2 := by
    rw [Nat.pow_add, Int.natCast_mul]
  have hpow3 : ((3 ^ (f1.m + f2.m) : Nat) : Int) = j1 * j2 := by
    rw [Nat.pow_add, Int.natCast_mul]
  rw [hpow2, hpow3]
  change (g1 * g2) ∣ (j1 * j2 * y - (g2 * f1.h + j1 * f2.h)) ↔
    g2 ∣ (j2 * y - f2.h) ∧ g1 ∣ (j1 * ((j2 * y - f2.h) / g2) - f1.h)
  have hnum : j1 * j2 * y - (g2 * f1.h + j1 * f2.h) = j1 * (j2 * y - f2.h) - g2 * f1.h := by
    rw [Int.mul_sub, Int.mul_assoc]
    omega
  rw [hnum]
  constructor
  · intro hdvd
    have hdvd_g2_full : g2 ∣ j1 * (j2 * y - f2.h) - g2 * f1.h :=
      Int.dvd_trans ⟨g1, Int.mul_comm _ _⟩ hdvd
    have hdvd_g2_prod : g2 ∣ j1 * (j2 * y - f2.h) := by
      have heq : j1 * (j2 * y - f2.h) = (j1 * (j2 * y - f2.h) - g2 * f1.h) + g2 * f1.h := by omega
      rw [heq]
      exact Int.dvd_add hdvd_g2_full ⟨f1.h, rfl⟩
    have hf2 : g2 ∣ j2 * y - f2.h :=
      dvd_cancel_coprime_nat (coprime_two_three f2.a f1.m).symm hdvd_g2_prod
    refine ⟨hf2, ?_⟩
    have hmul : g2 * ((j2 * y - f2.h) / g2) = j2 * y - f2.h := Int.mul_ediv_cancel' hf2
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hfact : g2 * (j1 * ((j2 * y - f2.h) / g2) - f1.h) = g2 * (g1 * q) := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm g2 j1, Int.mul_assoc, hmul, ← Int.mul_assoc,
          Int.mul_comm g2 g1]
      exact hq
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos_int f2.a)) hfact
  · rintro ⟨hf2, hf1⟩
    have hmul : g2 * ((j2 * y - f2.h) / g2) = j2 * y - f2.h := Int.mul_ediv_cancel' hf2
    rcases hf1 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc j1 * (j2 * y - f2.h) - g2 * f1.h
        = j1 * (g2 * ((j2 * y - f2.h) / g2)) - g2 * f1.h := by rw [hmul]
      _ = g2 * (j1 * ((j2 * y - f2.h) / g2) - f1.h) := by
            rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm j1 g2, Int.mul_assoc]
      _ = g2 * (g1 * q) := by rw [hq]
      _ = (g1 * g2) * q := by rw [← Int.mul_assoc, Int.mul_comm g2 g1]

/-! ### Conjecture 24a: Domain Residue Lifting (and Codomain Dual) -/

/-- **Conjecture 24a (Congruence lifting)**:
    The domain residue of `f₂ ∘ f₁` lifts the domain residue of `f₁`:
    `(f₂ ∘ f₁).domRes % 3^{f₁.m} = f₁.domRes`. -/
theorem compose_domRes_modEq (f2 f1 : ReverseMap) :
    (f2.compose f1).domRes % ((3 ^ f1.m : Nat) : Int) = f1.domRes := by
  have hdom : (f2.compose f1).InDomain (f2.compose f1).domRes := domRes_inDomain _
  have hf1 : f1.InDomain (f2.compose f1).domRes := ((compose_inDomain_iff f2 f1 _).mp hdom).1
  exact (inDomain_iff_modEq f1 _).mp hf1

/-- **Conjecture 24a (Monotonicity)**:
    The canonical domain residue never decreases under left-composition:
    `f₁.domRes ≤ (f₂ ∘ f₁).domRes`. -/
theorem compose_domRes_ge (f2 f1 : ReverseMap) :
    f1.domRes ≤ (f2.compose f1).domRes := by
  have hmod := compose_domRes_modEq f2 f1
  have hnonneg : 0 ≤ (f2.compose f1).domRes := domRes_nonneg _
  have hpos : (0 : Int) < ((3 ^ f1.m : Nat) : Int) := three_pow_pos_int f1.m
  have hq : 0 ≤ (f2.compose f1).domRes / ((3 ^ f1.m : Nat) : Int) :=
    Int.ediv_nonneg hnonneg (Int.le_of_lt hpos)
  have hdiv := Int.mul_ediv_add_emod (f2.compose f1).domRes ((3 ^ f1.m : Nat) : Int)
  have hmul : 0 ≤ ((3 ^ f1.m : Nat) : Int) * ((f2.compose f1).domRes / ((3 ^ f1.m : Nat) : Int)) :=
    Int.mul_nonneg (Int.le_of_lt hpos) hq
  omega

/-- **Dual of Conjecture 24a (Codomain congruence lifting)**:
    The codomain residue of `f₂ ∘ f₁` lifts the codomain residue of `f₂`:
    `(f₂ ∘ f₁).codRes % 2^{f₂.a} = f₂.codRes`. -/
theorem compose_codRes_modEq (f2 f1 : ReverseMap) :
    (f2.compose f1).codRes % ((2 ^ f2.a : Nat) : Int) = f2.codRes := by
  have hcod : (f2.compose f1).InCodomain (f2.compose f1).codRes := codRes_inCodomain _
  have hf2 : f2.InCodomain (f2.compose f1).codRes := ((compose_inCodomain_iff f2 f1 _).mp hcod).1
  exact (inCodomain_iff_modEq f2 _).mp hf2

/-- **Dual of Conjecture 24a (Codomain monotonicity)**:
    The canonical codomain residue never decreases under right-composition:
    `f₂.codRes ≤ (f₂ ∘ f₁).codRes`. -/
theorem compose_codRes_ge (f2 f1 : ReverseMap) :
    f2.codRes ≤ (f2.compose f1).codRes := by
  have hmod := compose_codRes_modEq f2 f1
  have hnonneg : 0 ≤ (f2.compose f1).codRes := codRes_nonneg _
  have hpos : (0 : Int) < ((2 ^ f2.a : Nat) : Int) := two_pow_pos_int f2.a
  have hq : 0 ≤ (f2.compose f1).codRes / ((2 ^ f2.a : Nat) : Int) :=
    Int.ediv_nonneg hnonneg (Int.le_of_lt hpos)
  have hdiv := Int.mul_ediv_add_emod (f2.compose f1).codRes ((2 ^ f2.a : Nat) : Int)
  have hmul : 0 ≤ ((2 ^ f2.a : Nat) : Int) * ((f2.compose f1).codRes / ((2 ^ f2.a : Nat) : Int)) :=
    Int.mul_nonneg (Int.le_of_lt hpos) hq
  omega

end ReverseMap

end CollatzLean
