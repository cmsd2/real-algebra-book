import Mathlib

/-!
# Chapter 10: Cylindrical decomposition of the plane

Machine-checked versions of results chapter 10 proves by hand, each named
by its label in the chapter's .qmd file.
-/

namespace RealAlgebraBook.Ch10

open Polynomial

/-- The heart of `lem-cad-plane-no-vanishing`, which gives part 1 of
`thm-projection-plane`: a polynomial in `y` with coefficients in `ℝ[x]`
whose coefficients have no common non-unit factor (`IsPrimitive`) does not
vanish identically over any real point `x = a`. If it did, `x - a` would
divide every coefficient. -/
theorem map_eval_ne_zero_of_isPrimitive (f : ℝ[X][X]) (hf : f.IsPrimitive) (a : ℝ) :
    f.map (evalRingHom a) ≠ 0 := by
  intro h
  have hroot : ∀ n, (f.coeff n).IsRoot a := by
    intro n
    have := congrArg (fun p => p.coeff n) h
    simpa [coeff_map] using this
  have hdvd : C (X - C a) ∣ f := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    exact dvd_iff_isRoot.mpr (hroot n)
  exact not_isUnit_X_sub_C a (hf _ hdvd)

/-- The number of cells of a CAD of the plane whose stacks have `k₁, k₂, …`
sections is `∑ (2 kᵢ + 1) = 2 ∑ kᵢ + (number of base cells)`. -/
theorem cells_sum (ks : List ℕ) :
    (ks.map fun k => 2 * k + 1).sum = 2 * ks.sum + ks.length := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [ih]; ring

/-- `exr-ch9-odd`: a CAD of the plane has `2m + 1` base cells, an odd
number, so it has an odd number of cells. -/
theorem cells_odd (ks : List ℕ) (h : Odd ks.length) :
    Odd (ks.map fun k => 2 * k + 1).sum := by
  rw [cells_sum]
  exact Even.add_odd (even_two_mul _) h

/-- `exm-circle-line`: stacks with 1, 2, 3, 2, 3, 3, 3, 2, 3, 2, 1
sections give 3, 5, 7, 5, 7, 7, 7, 5, 7, 5, 3 cells, 61 in all. -/
example : ([1, 2, 3, 2, 3, 3, 3, 2, 3, 2, 1].map fun k => 2 * k + 1)
    = [3, 5, 7, 5, 7, 7, 7, 5, 7, 5, 3] ∧
    ([1, 2, 3, 2, 3, 3, 3, 2, 3, 2, 1].map fun k => 2 * k + 1).sum = 61 := by
  decide

/-- `exm-cusp-circle`: crossing counts 0, 1, 2, 3, 4, 2, 4, 3, 2 give
51 cells. -/
example : ([0, 1, 2, 3, 4, 2, 4, 3, 2].map fun k => 2 * k + 1).sum = 51 := by
  decide

end RealAlgebraBook.Ch10
