import Mathlib

/-!
# Chapter 2: Polynomials over a field

Machine-checked versions of results chapter 2 proves by hand, each named by its label in the
chapter's .qmd file. Mathlib's `gcd` on `K[X]` is the normalized (monic) gcd of the book.
-/

open Polynomial

namespace RealAlgebraBook.Ch02

variable {K : Type*} [Field K]

/-- `thm-division`, existence: dividing `f` by a nonzero `g` leaves a remainder that is zero
or of smaller degree than `g` (Mathlib's `degree ⊥ = ⊥` covers the zero remainder). -/
theorem division_exists (f : K[X]) {g : K[X]} (hg : g ≠ 0) :
    f = g * (f / g) + f % g ∧ degree (f % g) < degree g :=
  ⟨(EuclideanDomain.div_add_mod f g).symm, degree_mod_lt f hg⟩

/-- `thm-division`, uniqueness: the quotient and remainder are determined by `f` and `g`. -/
theorem division_unique {f g q r : K[X]} (hg : g ≠ 0) (h : f = g * q + r)
    (hr : degree r < degree g) : q = f / g ∧ r = f % g := by
  have hq : q = f / g := by
    by_contra hne
    have hsub : g * (q - f / g) = f % g - r := by
      have := EuclideanDomain.div_add_mod f g
      linear_combination -h - this
    have h1 : degree g ≤ degree (g * (q - f / g)) := by
      rw [degree_mul]
      exact le_add_of_nonneg_right (zero_le_degree_iff.mpr (sub_ne_zero.mpr hne))
    have h2 : degree (f % g - r) < degree g :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_mod_lt f hg) hr)
    rw [hsub] at h1
    exact absurd h1 (not_le.mpr h2)
  refine ⟨hq, ?_⟩
  have := EuclideanDomain.div_add_mod f g
  rw [← hq] at this
  linear_combination -h - this

variable [DecidableEq K]

/-- `def-gcd-poly`: Mathlib's `gcd` of polynomials over a field is monic unless it is zero,
which happens only when both inputs are zero. -/
theorem gcd_monic {f g : K[X]} (h : gcd f g ≠ 0) : (gcd f g).Monic := by
  rw [← normalize_gcd]
  exact monic_normalize h

/-- `thm-bezout-poly`: the monic gcd is a combination `u f + v g`. -/
theorem bezout (f g : K[X]) : ∃ u v : K[X], gcd f g = u * f + v * g := by
  obtain ⟨x, y, h⟩ := exists_gcd_eq_mul_add_mul f g
  exact ⟨x, y, by rw [h]; ring⟩

/-- `thm-repeated-root-derivative`: a root `r` of a nonzero `f` has multiplicity at least two
exactly when `f(r) = f'(r) = 0`, that is, exactly when `r` is a root of `gcd(f, f')`. -/
theorem repeated_root_iff {f : K[X]} (hf : f ≠ 0) (r : K) :
    (1 < f.rootMultiplicity r ↔ f.eval r = 0 ∧ (derivative f).eval r = 0) ∧
      (1 < f.rootMultiplicity r ↔ (gcd f (derivative f)).eval r = 0) :=
  ⟨one_lt_rootMultiplicity_iff_isRoot hf, one_lt_rootMultiplicity_iff_isRoot_gcd hf⟩

omit [DecidableEq K] in
/-- `lem-poly-multiplicity-derivative`: the multiplicity of a root drops by one under
differentiation, in characteristic zero. -/
theorem rootMultiplicity_derivative [CharZero K] {f : K[X]} {r : K} (hr : f.eval r = 0) :
    (derivative f).rootMultiplicity r = f.rootMultiplicity r - 1 :=
  derivative_rootMultiplicity_of_root hr

end RealAlgebraBook.Ch02

namespace RealAlgebraBook.Ch02

/-- `thm-real-factorisation`: an irreducible real polynomial has degree one, or degree two and
no real root. -/
theorem real_irreducible {p : ℝ[X]} (hp : Irreducible p) :
    p.natDegree = 1 ∨ (p.natDegree = 2 ∧ ∀ x : ℝ, p.eval x ≠ 0) := by
  by_cases hroot : ∃ x, p.eval x = 0
  · obtain ⟨x, hx⟩ := hroot
    left
    exact natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hp hx)
  · push Not at hroot
    have hle := hp.natDegree_le_two
    have hpos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
    rcases (show p.natDegree = 1 ∨ p.natDegree = 2 by omega) with h1 | h2
    · exfalso
      obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr h1)
      exact hroot x hx
    · exact Or.inr ⟨h2, hroot⟩

/-- `thm-cauchy-bound`: every complex root `z` of a nonzero polynomial satisfies
`|z| < 1 + A` whenever `|aᵢ| ≤ A |aₙ|` for every `i < n`, that is, for
`A = max |aᵢ / aₙ|`. -/
theorem cauchy_bound {f : ℂ[X]} (hf : f ≠ 0) {z : ℂ} (hz : f.eval z = 0) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ i < f.natDegree, ‖f.coeff i‖ ≤ A * ‖f.leadingCoeff‖) :
    ‖z‖ < 1 + A := by
  have h := IsRoot.norm_lt_cauchyBound hf hz
  have hlc : 0 < ‖f.leadingCoeff‖₊ := by
    simpa [nnNorm_pos] using leadingCoeff_ne_zero.mpr hf
  set A' : NNReal := ⟨A, hA0⟩
  have hsup : (Finset.range f.natDegree).sup (‖f.coeff ·‖₊) ≤ A' * ‖f.leadingCoeff‖₊ := by
    refine Finset.sup_le fun i hi => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    exact hA i (Finset.mem_range.mp hi)
  have hb : cauchyBound f ≤ A' + 1 := by
    rw [cauchyBound]
    gcongr
    rwa [div_le_iff₀ hlc]
  have h' : ‖z‖₊ < A' + 1 := h.trans_le hb
  have h'' : (‖z‖₊ : ℝ) < ((A' + 1 : NNReal) : ℝ) := by exact_mod_cast h'
  have hA1 : ((A' + 1 : NNReal) : ℝ) = 1 + A := by
    rw [NNReal.coe_add, NNReal.coe_one, add_comm]; rfl
  rw [hA1] at h''
  exact h''

end RealAlgebraBook.Ch02
