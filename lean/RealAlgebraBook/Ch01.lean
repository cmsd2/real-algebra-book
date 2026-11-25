import Mathlib

/-!
# Chapter 1: Signs on the real line

Machine-checked versions of results chapter 1 proves by hand, each named
by its label in the chapter's .qmd file.
-/

namespace RealAlgebraBook.Ch01

open Polynomial Set

/-- The case `x ≤ y` of `thm-sign-between-roots`. An interval of `ℝ` is an
`OrdConnected` set: it contains `[x, y]` whenever it contains `x` and `y`. -/
theorem sign_between_roots_of_le (f : ℝ[X]) {s : Set ℝ} (hs : s.OrdConnected)
    (hroot : ∀ z ∈ s, f.eval z ≠ 0) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
    0 < f.eval x * f.eval y := by
  have hsub : Icc x y ⊆ s := hs.out hx hy
  have hcont : ContinuousOn (fun z => f.eval z) (Icc x y) :=
    f.continuous.continuousOn
  have hfx := hroot x hx
  have hfy := hroot y hy
  rcases lt_or_gt_of_ne hfx with h1 | h1 <;> rcases lt_or_gt_of_ne hfy with h2 | h2
  · exact mul_pos_of_neg_of_neg h1 h2
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hxy hcont ⟨h1.le, h2.le⟩
    exact absurd hc0 (hroot c (hsub hc))
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxy hcont ⟨h2.le, h1.le⟩
    exact absurd hc0 (hroot c (hsub hc))
  · exact mul_pos h1 h2

/-- `thm-sign-between-roots`: if a real polynomial `f` has no root in an
interval `s`, then `f` takes values of the same sign at any two points of
`s`: their product is positive. -/
theorem sign_between_roots (f : ℝ[X]) {s : Set ℝ} (hs : s.OrdConnected)
    (hroot : ∀ z ∈ s, f.eval z ≠ 0) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) :
    0 < f.eval x * f.eval y := by
  rcases le_total x y with hxy | hxy
  · exact sign_between_roots_of_le f hs hroot hx hy hxy
  · rw [mul_comm]
    exact sign_between_roots_of_le f hs hroot hy hx hxy

/-- `thm-sign-between-roots`, in terms of the sign function: `f` has one
sign throughout an interval that contains none of its roots. -/
theorem sign_eq_between_roots (f : ℝ[X]) {s : Set ℝ} (hs : s.OrdConnected)
    (hroot : ∀ z ∈ s, f.eval z ≠ 0) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) :
    SignType.sign (f.eval x) = SignType.sign (f.eval y) := by
  have h := sign_between_roots f hs hroot hx hy
  rcases lt_or_gt_of_ne (hroot x hx) with h1 | h1
  · have h2 : f.eval y < 0 := by nlinarith
    rw [sign_neg h1, sign_neg h2]
  · have h2 : 0 < f.eval y := by nlinarith
    rw [sign_pos h1, sign_pos h2]

/-- `thm-cells-sign-invariant` on an interval cell: a finite set of real
polynomials, none of which has a root in the interval `s`, is
sign-invariant on `s` (`def-sign-invariant`). -/
theorem sign_invariant_of_no_roots (F : Finset ℝ[X]) {s : Set ℝ} (hs : s.OrdConnected)
    (hroot : ∀ f ∈ F, ∀ z ∈ s, f.eval z ≠ 0) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) :
    ∀ f ∈ F, SignType.sign (f.eval x) = SignType.sign (f.eval y) :=
  fun f hf => sign_eq_between_roots f hs (hroot f hf) hx hy

/-- The unbounded cells are intervals too, so the theorem applies to them. -/
example (f : ℝ[X]) (r : ℝ) (hroot : ∀ z ∈ Iio r, f.eval z ≠ 0) {x y : ℝ}
    (hx : x < r) (hy : y < r) :
    SignType.sign (f.eval x) = SignType.sign (f.eval y) :=
  sign_eq_between_roots f ordConnected_Iio hroot hx hy

end RealAlgebraBook.Ch01
