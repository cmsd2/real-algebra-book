import Mathlib

/-!
# Appendix B: Exact and approximate computation

Machine-checked versions of results appendix B proves by hand, each named
by its label in the appendix's .qmd file.
-/

namespace RealAlgebraBook.AppB

variable {E : Type*} [NormedAddCommGroup E]

/-- `thm-numerical-cluster`, part 1: if any two distinct members of
`roots` are at least `δ` apart (root separation), and `r'`, `s'` are
within `ε` of the roots `r`, `s`, then `‖r' - s'‖ < δ - 2ε` forces
`r = s`. In the book `roots` is the set of complex roots of a polynomial
with integer coefficients and `E` is `ℂ`. -/
theorem eq_of_close (roots : Set E) {δ ε : ℝ}
    (hsep : ∀ r ∈ roots, ∀ s ∈ roots, r ≠ s → δ ≤ ‖r - s‖)
    {r s r' s' : E} (hr : r ∈ roots) (hs : s ∈ roots)
    (her : ‖r' - r‖ ≤ ε) (hes : ‖s' - s‖ ≤ ε) (hclose : ‖r' - s'‖ < δ - 2 * ε) :
    r = s := by
  by_contra hne
  have h1 := hsep r hr s hs hne
  have h2 : ‖r - s‖ ≤ ‖r - r'‖ + ‖r' - s‖ := norm_sub_le_norm_sub_add_norm_sub r r' s
  have h3 : ‖r' - s‖ ≤ ‖r' - s'‖ + ‖s' - s‖ := norm_sub_le_norm_sub_add_norm_sub r' s' s
  have h4 : ‖r - r'‖ = ‖r' - r‖ := norm_sub_rev r r'
  linarith

/-- `thm-numerical-cluster`, part 2: approximations more than `2ε` apart
approximate different roots. -/
theorem ne_of_far {ε : ℝ} {r s r' s' : E} (her : ‖r' - r‖ ≤ ε) (hes : ‖s' - s‖ ≤ ε)
    (hfar : 2 * ε < ‖r' - s'‖) : r ≠ s := by
  rintro rfl
  have h : ‖r' - s'‖ ≤ ‖r' - r‖ + ‖r - s'‖ := norm_sub_le_norm_sub_add_norm_sub r' r s'
  have h' : ‖r - s'‖ = ‖s' - r‖ := norm_sub_rev r s'
  linarith

/-- `thm-numerical-cluster`, consequence: with `2ε < τ ≤ δ - 2ε`, two
approximations are closer than `τ` exactly when they approximate the same
root, so clustering at tolerance `τ` is correct. -/
theorem close_iff_eq (roots : Set E) {δ ε τ : ℝ}
    (hsep : ∀ r ∈ roots, ∀ s ∈ roots, r ≠ s → δ ≤ ‖r - s‖)
    (hτ1 : 2 * ε < τ) (hτ2 : τ ≤ δ - 2 * ε)
    {r s r' s' : E} (hr : r ∈ roots) (hs : s ∈ roots)
    (her : ‖r' - r‖ ≤ ε) (hes : ‖s' - s‖ ≤ ε) :
    ‖r' - s'‖ < τ ↔ r = s := by
  constructor
  · intro h
    exact eq_of_close roots hsep hr hs her hes (lt_of_lt_of_le h hτ2)
  · intro h
    by_contra hge
    push Not at hge
    exact ne_of_far her hes (lt_of_lt_of_le hτ1 hge) h

end RealAlgebraBook.AppB
