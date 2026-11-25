import Mathlib

/-!
# Chapter 6: Subresultants

Machine-checked versions of results from `chapters/06-subresultants.qmd`.

Mathlib has no subresultants, so this file defines the principal
subresultant coefficients `psc_j(f, g)` (`def-psc`) directly. The book's
matrix has rows `x^(n-j-1) f, …, f, x^(m-j-1) g, …, g` and columns
`x^(m+n-j-1), …, x^j`. The matrix below is its transpose with the rows and
the columns each listed in the opposite order, laid out as Mathlib lays out
its Sylvester matrix; the two reversals cancel, so the determinant is the
same.
-/

namespace RealAlgebraBook.Ch06

open Polynomial

variable {R : Type*} [CommRing R]

/-- The square matrix of `def-psc`, transposed: column `k` of the first block
holds the coefficients of `x^k g` and column `k` of the second block those of
`x^k f`, and row `i` holds the coefficients of `x^(i+j)`. -/
noncomputable def pscMatrix (f g : R[X]) (j : ℕ) :
    Matrix (Fin ((f.natDegree - j) + (g.natDegree - j)))
      (Fin ((f.natDegree - j) + (g.natDegree - j))) R :=
  Matrix.of fun i c =>
    Fin.addCases (fun k : Fin (f.natDegree - j) => (X ^ (k : ℕ) * g).coeff (i + j))
      (fun k : Fin (g.natDegree - j) => (X ^ (k : ℕ) * f).coeff (i + j)) c

/-- `def-psc`: the `j`-th principal subresultant coefficient of `f` and `g`.
The book uses it for `0 ≤ j < min(deg f, deg g)`; the Lean definition makes
sense for every `j`. -/
noncomputable def psc (f g : R[X]) (j : ℕ) : R := (pscMatrix f g j).det

/-- `def-psc`: the zeroth principal subresultant coefficient is the resultant. -/
theorem psc_zero (f g : R[X]) : psc f g 0 = resultant f g := by
  unfold psc resultant
  congr 1
  ext i c
  simp only [pscMatrix, sylvester, Matrix.of_apply, Fin.addCases, add_zero,
    coeff_X_pow_mul', Set.mem_Icc, Nat.sub_zero, Fin.val_castLT, Fin.val_subNat,
    eq_rec_constant]
  split_ifs <;> first
    | rfl
    | (exfalso; lia)
    | (apply coeff_eq_zero_of_natDegree_lt; lia)

/-- `thm-gcd-degree-psc` for `j = 0`: over a field, for nonzero `f` and `g`,
the gcd has degree `0` exactly when `psc_0(f, g) ≠ 0`. -/
theorem gcd_natDegree_eq_zero_iff {K : Type*} [Field K] [DecidableEq K] {f g : K[X]}
    (hf : f ≠ 0) :
    (EuclideanDomain.gcd f g).natDegree = 0 ↔ psc f g 0 ≠ 0 := by
  rw [psc_zero, ne_eq, resultant_eq_zero_iff, not_and_or, not_not]
  have hgcd : EuclideanDomain.gcd f g ≠ 0 := by
    rw [ne_eq, EuclideanDomain.gcd_eq_zero_iff]; exact fun h => hf h.1
  constructor
  · intro h
    right
    rw [← EuclideanDomain.gcd_isUnit_iff, isUnit_iff_degree_eq_zero,
      degree_eq_natDegree hgcd, h]
    rfl
  · rintro (h | h)
    · exact absurd (Or.inl hf) h
    · have hu := (EuclideanDomain.gcd_isUnit_iff).mpr h
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hgcd] at hu
      exact_mod_cast hu

/-- The determinant of `def-psc` taken one step beyond the book's range
`j < min(m, n)`: if `deg g ≤ deg f`, then at `j = n` it is `lc(g)^(m-n)`, with
`m = deg f` and `n = deg g`, which is the coefficient `R_n` of the subresultant
chain in `thm-subresultant-chain`. The matrix is triangular with `lc(g)` on its
diagonal. -/
theorem psc_natDegree_right (f g : R[X]) :
    psc f g g.natDegree = g.leadingCoeff ^ (f.natDegree - g.natDegree) := by
  unfold psc
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [pscMatrix, Matrix.of_apply, Fin.addCases]
    rw [Finset.prod_congr rfl (g := fun _ => g.leadingCoeff)]
    · simp
    · intro i _
      have hi : (i : ℕ) < f.natDegree - g.natDegree := by have := i.2; lia
      simp only [hi, dite_true, coeff_X_pow_mul', Fin.val_castLT]
      rw [leadingCoeff]
      split_ifs
      · congr 1
        lia
      · lia
  · intro i c hci
    have hc : (c : ℕ) < f.natDegree - g.natDegree := by have := c.2; lia
    simp only [pscMatrix, Matrix.of_apply, Fin.addCases, hc, dite_true, coeff_X_pow_mul']
    simp only [Fin.lt_def, id, Fin.val_castLT] at hci ⊢
    split_ifs
    · apply coeff_eq_zero_of_natDegree_lt
      lia
    · rfl

end RealAlgebraBook.Ch06
