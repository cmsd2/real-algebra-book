import Mathlib

/-!
# Chapter 5: Resultants and discriminants

Machine-checked versions of results chapter 5 proves by hand, each named by
its label in `chapters/05-resultants.qmd`.

Mathlib's `Polynomial.resultant f g` is the determinant of a Sylvester matrix
of size `deg f + deg g`. Its matrix is the transpose of the book's, with the
rows and the two blocks of columns listed in the opposite order; the two
reversals cancel, so the determinants agree (the hidden checks in the chapter
compare the two numerically). Mathlib's `Polynomial.discr` agrees with
`def-discriminant` by `discr_def` below.
-/

namespace RealAlgebraBook.Ch05

open Polynomial

section Field

variable {K : Type*} [Field K]

/-- The step from Mathlib's `IsCoprime` to the book's wording in
`thm-common-factor`: over a field, two polynomials fail to be coprime exactly
when they have a common divisor of positive degree. -/
theorem not_isCoprime_iff {f g : K[X]} (hf : f ≠ 0) :
    ¬ IsCoprime f g ↔ ∃ h : K[X], 0 < h.natDegree ∧ h ∣ f ∧ h ∣ g := by
  constructor
  · intro hfg
    by_contra! H
    apply hfg
    refine isCoprime_of_dvd f g (fun h => hf h.1) fun z hz hz0 hzf hzg => ?_
    have hdeg : z.natDegree = 0 := by
      by_contra hne
      exact (H z (Nat.pos_of_ne_zero hne) hzf).elim hzg
    apply hz
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hz0, hdeg]
    rfl
  · rintro ⟨h, hdeg, hhf, hhg⟩ hfg
    have hu := hfg.isUnit_of_dvd' hhf hhg
    rw [isUnit_iff_degree_eq_zero] at hu
    have h0 : h ≠ 0 := by rintro rfl; simp at hdeg
    rw [degree_eq_natDegree h0] at hu
    exact absurd (by exact_mod_cast hu) hdeg.ne'

/-- `thm-common-factor`: for nonzero polynomials over a field (so with nonzero
leading coefficients), the resultant vanishes exactly when the polynomials
have a common factor of positive degree. -/
theorem resultant_eq_zero_iff_common_factor {f g : K[X]} (hf : f ≠ 0) :
    resultant f g = 0 ↔ ∃ h : K[X], 0 < h.natDegree ∧ h ∣ f ∧ h ∣ g := by
  rw [resultant_eq_zero_iff, ← not_isCoprime_iff hf]
  simp [hf]

/-- `thm-common-factor`, used as the book uses it first: a common root forces
the resultant to vanish. -/
theorem resultant_eq_zero_of_common_root {f g : K[X]} (hf : f ≠ 0) {r : K}
    (hfr : f.eval r = 0) (hgr : g.eval r = 0) : resultant f g = 0 := by
  rw [resultant_eq_zero_iff_common_factor hf]
  exact ⟨X - C r, by simp, dvd_iff_isRoot.mpr hfr, dvd_iff_isRoot.mpr hgr⟩

end Field

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `thm-resultant-combination`: over any commutative ring, for example a
polynomial ring in the parameters, `Res(f, g) = u f + v g` with
`deg u < deg g` and `deg v < deg f`, provided `f` and `g` are not both
constants. -/
theorem resultant_eq_combination (f g : R[X]) (h : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) :
    ∃ u v : R[X], u.degree < g.natDegree ∧ v.degree < f.natDegree ∧
      C (resultant f g) = u * f + v * g := by
  obtain ⟨p, q, hp, hq, e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl h
  exact ⟨p, q, hp, hq, by rw [← e, mul_comm p, mul_comm q]⟩

/-- `thm-resultant-specialisation`: substituting values for the parameters
(any ring homomorphism `φ`) commutes with taking the resultant, provided
neither leading coefficient is sent to zero. -/
theorem resultant_specialisation (φ : R →+* S) (f g : R[X])
    (hf : φ f.leadingCoeff ≠ 0) (hg : φ g.leadingCoeff ≠ 0) :
    resultant (f.map φ) (g.map φ) = φ (resultant f g) := by
  have h1 := natDegree_map_of_leadingCoeff_ne_zero φ hf
  have h2 := natDegree_map_of_leadingCoeff_ne_zero φ hg
  calc resultant (f.map φ) (g.map φ)
      = resultant (f.map φ) (g.map φ) f.natDegree g.natDegree := by rw [h1, h2]
    _ = φ (resultant f g) := resultant_map_map f g _ _ φ

/-- `def-discriminant`: Mathlib's discriminant satisfies
`lc(f) · disc(f) = (-1)^(m(m-1)/2) Res(f, f')` for `deg f = m ≥ 1`, which is the
book's definition multiplied through by `lc(f)`. -/
theorem discr_def [CharZero R] [IsDomain R] {f : R[X]} (hf : 0 < f.natDegree) :
    f.leadingCoeff * discr f =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * resultant f (derivative f) := by
  have h := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp hf)
  rw [resultant, natDegree_derivative] at *
  rw [h, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- `thm-discriminant-repeated`, the quadratic case: `disc(ax² + bx + c) = b² - 4ac`. -/
theorem discr_quadratic {a b c : R} (ha : a ≠ 0) :
    discr (C a * X ^ 2 + C b * X + C c) = b ^ 2 - 4 * a * c := by
  have hdeg : (C a * X ^ 2 + C b * X + C c).degree = 2 := by
    compute_degree!
  rw [discr_of_degree_eq_two hdeg]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

/-- `thm-discriminant-repeated`, the cubic case: `disc(x³ + px + q) = -4p³ - 27q²`. -/
theorem discr_depressed_cubic (p q : R) :
    discr (X ^ 3 + C p * X + C q) = -4 * p ^ 3 - 27 * q ^ 2 := by
  nontriviality R
  have hdeg : (X ^ 3 + C p * X + C q : R[X]).degree = 3 := by
    compute_degree!
  rw [discr_of_degree_eq_three hdeg]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

end Ring

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- `lem-res-scalar`: scaling the first polynomial by a nonzero constant `c`
multiplies the resultant by `c ^ deg g`. -/
theorem resultant_C_mul_left_of_ne_zero {c : R} (hc : c ≠ 0) (f g : R[X]) :
    resultant (C c * f) g = c ^ g.natDegree * resultant f g := by
  rw [show (C c * f).natDegree = f.natDegree from natDegree_C_mul hc]
  exact resultant_C_mul_left (f := f) (g := g) (m := f.natDegree) (n := g.natDegree) c

/-- `lem-res-scalar`, second statement: scaling the second polynomial by a
nonzero constant `d` multiplies the resultant by `d ^ deg f`. -/
theorem resultant_C_mul_right_of_ne_zero {d : R} (hd : d ≠ 0) (f g : R[X]) :
    resultant f (C d * g) = d ^ f.natDegree * resultant f g := by
  rw [show (C d * g).natDegree = g.natDegree from natDegree_C_mul hd]
  exact resultant_C_mul_right (f := f) (g := g) (m := f.natDegree) (n := g.natDegree) d

/-- `lem-res-product`: the resultant is multiplicative in its second argument.
The book proves it over `ℂ`; Mathlib proves it over any commutative ring, and
over an integral domain the degrees add. -/
theorem resultant_mul_right_of_ne_zero (f : R[X]) {g h : R[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    resultant f (g * h) = resultant f g * resultant f h := by
  have e := resultant_mul_right f g h f.natDegree le_rfl
  rwa [← natDegree_mul hg hh] at e

/-- `lem-res-product`: the resultant is multiplicative in its first argument. -/
theorem resultant_mul_left_of_ne_zero {f g : R[X]} (hf : f ≠ 0) (hg : g ≠ 0) (h : R[X]) :
    resultant (f * g) h = resultant f h * resultant g h := by
  have e := resultant_mul_left f g h h.natDegree le_rfl
  rwa [← natDegree_mul hf hg] at e

/-- `cor-res-monomial`: `Res(f, c yᵏ) = (-1)^(m k) c^m f(0)^k` for `c ≠ 0`,
where `m = deg f` and `f(0)` is the constant coefficient. -/
theorem resultant_C_mul_X_pow (f : R[X]) {c : R} (hc : c ≠ 0) (k : ℕ) :
    resultant f (C c * X ^ k) = (-1) ^ (f.natDegree * k) * c ^ f.natDegree * f.coeff 0 ^ k := by
  have hk : (C c * X ^ k : R[X]).natDegree = k := by
    rw [natDegree_C_mul hc, natDegree_X_pow]
  have e := resultant_C_mul_right (f := f) (g := (X ^ k : R[X])) (m := f.natDegree) (n := k) c
  rw [resultant_X_pow_right f _ k le_rfl] at e
  rw [hk, e]
  ring

end Domain

section Complex

/-- `thm-resultant-roots`: over `ℂ`, if `f` has leading coefficient `a` and
roots `r₁, …, r_m`, and `g` has leading coefficient `b` and roots
`s₁, …, s_n` (listed with multiplicity), then
`Res(f, g) = a^n b^m ∏ᵢ ∏ⱼ (rᵢ - sⱼ)`. -/
theorem resultant_eq_prod_roots {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    resultant f g = f.leadingCoeff ^ g.natDegree * g.leadingCoeff ^ f.natDegree *
      ((f.roots ×ˢ g.roots).map fun ij => ij.1 - ij.2).prod := by
  set a := f.leadingCoeff
  set b := g.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr hg
  set f₁ := C a⁻¹ * f
  set g₁ := C b⁻¹ * g
  have hf₁ : f₁.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ ha)
  have hg₁ : g₁.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hb)
  have ef : f = C a * f₁ := by
    simp only [f₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
  have eg : g = C b * g₁ := by
    simp only [g₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hb, C_1, one_mul]
  have df : f.natDegree = f₁.natDegree := by rw [ef, natDegree_C_mul ha]
  have dg : g.natDegree = g₁.natDegree := by rw [eg, natDegree_C_mul hb]
  have rf : f.roots = f₁.roots := by rw [ef, roots_C_mul _ ha]
  have rg : g.roots = g₁.roots := by rw [eg, roots_C_mul _ hb]
  have key : resultant f₁ g₁ = ((f₁.roots ×ˢ g₁.roots).map fun ij => ij.1 - ij.2).prod :=
    resultant_eq_prod_roots_sub f₁ g₁ hf₁ hg₁ (IsAlgClosed.splits f₁)
      (IsAlgClosed.splits g₁)
  calc resultant f g
      = resultant (C a * f₁) (C b * g₁) f₁.natDegree g₁.natDegree := by
        rw [← ef, ← eg, ← df, ← dg]
    _ = a ^ g₁.natDegree * (b ^ f₁.natDegree * resultant f₁ g₁) := by
        rw [resultant_C_mul_left, resultant_C_mul_right]
    _ = _ := by rw [key, rf, rg, df, dg]; ring

/-- `thm-discriminant-repeated`: a nonzero complex polynomial has discriminant
zero exactly when it has a repeated root, that is, a root `r` with
`(x - r)²` dividing it. -/
theorem discr_eq_zero_iff_repeated_root {f : ℂ[X]} (hf : f ≠ 0) :
    discr f = 0 ↔ ∃ r : ℂ, (X - C r) ^ 2 ∣ f := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0, discr_C]
    simp only [one_ne_zero, false_iff, not_exists]
    intro r hr
    have := natDegree_le_of_dvd hr (by rw [← eq_C_of_natDegree_eq_zero h0]; exact hf)
    rw [← eq_C_of_natDegree_eq_zero h0, h0, natDegree_pow, natDegree_X_sub_C] at this
    lia
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hd : derivative f ≠ 0 := derivative_ne_zero.mpr hpos.ne'
  have hdisc : discr f = 0 ↔ resultant f (derivative f) = 0 := by
    have e := discr_def hpos
    constructor
    · intro h
      rw [h, mul_zero] at e
      have := e.symm
      simpa using this
    · intro h
      rw [h, mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hlc
  rw [hdisc, resultant_eq_zero_iff_common_factor hf]
  constructor
  · rintro ⟨h, hdeg, hhf, hhd⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root h (by
      have h0 : h ≠ 0 := by rintro rfl; simp at hdeg
      rw [degree_eq_natDegree h0]; exact_mod_cast hdeg.ne')
    refine ⟨r, ?_⟩
    have hm : 1 < f.rootMultiplicity r := by
      rw [one_lt_rootMultiplicity_iff_isRoot hf]
      exact ⟨(dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hr) hhf)),
        (dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hr) hhd))⟩
    exact (le_rootMultiplicity_iff hf).mp hm
  · rintro ⟨r, hr⟩
    have hm : 2 ≤ f.rootMultiplicity r := (le_rootMultiplicity_iff hf).mpr hr
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hf).mp hm
    exact ⟨X - C r, by simp, dvd_iff_isRoot.mpr h1, dvd_iff_isRoot.mpr h2⟩

end Complex

end RealAlgebraBook.Ch05
