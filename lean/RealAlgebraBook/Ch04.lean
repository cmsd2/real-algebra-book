import Mathlib
import TauCeti.Algebra.Polynomial.Thom.Interval

/-!
# Chapter 4: Real algebraic numbers

Minimal polynomials come from Mathlib (`minpoly`). Thom's lemma and the properties of Thom
encodings come from TauCeti, which proves them over any real closed field; here they are
specialized to `ℝ`, with polynomial Rolle supplied by
`TauCeti.RealClosure.polynomialRolle_of_isRealClosed`. TauCeti writes `derivativeSign f x k` for
the sign of the `k`th derivative of `f` at `x`.
-/

open Polynomial Set

namespace RealAlgebraBook.Ch04

/-- `def-minimal-polynomial`: the minimal polynomial of an algebraic real number over `ℚ` is
monic and irreducible, and it divides every rational polynomial with that root. -/
theorem minpoly_spec {α : ℝ} (hα : IsIntegral ℚ α) :
    (minpoly ℚ α).Monic ∧ Irreducible (minpoly ℚ α) ∧
      ∀ p : ℚ[X], aeval α p = 0 → minpoly ℚ α ∣ p :=
  ⟨minpoly.monic hα, minpoly.irreducible hα, fun _ hp => minpoly.dvd ℚ α hp⟩

/-- `def-minimal-polynomial`, uniqueness: a monic irreducible rational polynomial with root `α`
is the minimal polynomial of `α`. -/
theorem minpoly_unique {α : ℝ} {p : ℚ[X]} (hirr : Irreducible p) (hp : aeval α p = 0)
    (hm : p.Monic) : p = minpoly ℚ α :=
  minpoly.eq_of_irreducible_of_monic hirr hp hm

/-- `thm-thom-lemma`: for any choice `σ` of signs for `f, f', f'', …`, the set of points where
the derivatives take these signs is an interval (`OrdConnected`): it contains every point between
two of its points. Derivatives of order above `deg f` are zero, so only finitely many entries of
`σ` matter. -/
theorem thom_lemma (f : ℝ[X]) (σ : ℕ → SignType) :
    OrdConnected {x : ℝ | ∀ k, SignType.sign ((derivative^[k] f).eval x) = σ k} := by
  have h := ordConnected_preimage_derivativeSign f
    TauCeti.RealClosure.polynomialRolle_of_isRealClosed σ
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff, derivativeSign_def]

/-- `thm-thom-lemma`, the full form: the set is empty, a single point, or an open interval
`(a, b)` with `a` possibly `-∞` and `b` possibly `+∞`. -/
theorem thom_lemma_shape (f : ℝ[X]) (σ : ℕ → SignType) :
    (derivativeSign f ⁻¹' {σ}).Subsingleton ∨
      ∃ (a : WithBot ℝ) (b : WithTop ℝ), derivativeSign f ⁻¹' {σ} = {x : ℝ | a < x ∧ x < b} :=
  preimage_derivativeSign_subsingleton_or_eq_Ioo f σ

/-- `def-thom-encoding`: two roots of a nonzero real polynomial at which every derivative of
positive order has the same sign are equal. -/
theorem thom_encoding_determines_root {f : ℝ[X]} (hf : f ≠ 0) {r s : ℝ}
    (hr : f.eval r = 0) (hs : f.eval s = 0)
    (h : ∀ k, 0 < k → SignType.sign ((derivative^[k] f).eval r) =
      SignType.sign ((derivative^[k] f).eval s)) : r = s :=
  eq_of_derivativeSign_eq f TauCeti.RealClosure.polynomialRolle_of_isRealClosed hf hr hs h

/-- `cor-thom-order`: if the derivatives of order above `k` have equal signs at `r` and `s` and
the `k`th derivative does not, then `r < s` is decided by the sign of the `(k + 1)`st derivative
and the two signs of the `k`th. -/
theorem thom_order (f : ℝ[X]) {r s : ℝ} {k : ℕ}
    (hne : derivativeSign f r k ≠ derivativeSign f s k)
    (htail : ∀ j, k < j → derivativeSign f r j = derivativeSign f s j) :
    (r < s ↔
      (derivativeSign f r (k + 1) = 1 ∧ derivativeSign f r k < derivativeSign f s k) ∨
      (derivativeSign f r (k + 1) = -1 ∧ derivativeSign f s k < derivativeSign f r k)) :=
  lt_iff_derivativeSign f TauCeti.RealClosure.polynomialRolle_of_isRealClosed hne htail

end RealAlgebraBook.Ch04
