import Mathlib

/-!
# Appendix A: Determinants

Machine-checked versions of the appendix's results, each named by its label
in `chapters/a-determinants.qmd`. Mathlib defines the determinant of a square
matrix over any commutative ring; the statements below put its results in the
form the appendix uses, with rows and columns indexed by `Fin n`.
-/

namespace RealAlgebraBook.AppA

open Matrix Equiv

variable {R : Type*} [CommRing R]

/-- `def-determinant`: the determinant is the sum, over all permutations `σ`,
of `sgn σ · a_{1σ(1)} ⋯ a_{nσ(n)}`. Mathlib's definition multiplies down the
columns instead; the two agree because a matrix and its transpose have the
same determinant. -/
theorem det_eq_sum_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.det = ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : R) * ∏ i, A i (σ i) := by
  rw [← det_transpose, det_apply']
  rfl

/-- `thm-laplace`, along a row: `det A = ∑ⱼ (-1)^(i+j) a_{ij} det A_{ij}`,
where `A_{ij}` deletes row `i` and column `j`. -/
theorem laplace_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    A.det = ∑ j : Fin (n + 1),
      (-1) ^ (i + j : ℕ) * A i j * (A.submatrix i.succAbove j.succAbove).det :=
  det_succ_row A i

/-- `thm-laplace`, down a column. -/
theorem laplace_column {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    A.det = ∑ i : Fin (n + 1),
      (-1) ^ (i + j : ℕ) * A i j * (A.submatrix i.succAbove j.succAbove).det :=
  det_succ_column A j

/-- The entries of the adjugate, as `thm-adjugate` defines them: the `(i, j)`
entry is the cofactor `(-1)^(i+j) det A_{ji}`, with the indices exchanged. -/
theorem adjugate_entry {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    adjugate A i j = (-1) ^ (i + j : ℕ) * (A.submatrix j.succAbove i.succAbove).det := by
  rw [adjugate_fin_succ_eq_det_submatrix, add_comm (j : ℕ)]

/-- `thm-adjugate`: `A adj(A) = adj(A) A = det(A) I` over any commutative ring,
for example a polynomial ring. -/
theorem mul_adjugate_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A * adjugate A = A.det • (1 : Matrix (Fin n) (Fin n) R) ∧
      adjugate A * A = A.det • (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨mul_adjugate A, adjugate_mul A⟩

/-- `thm-adjugate`, the form chapter 5 uses: multiplying `A` by column `k` of
its adjugate gives `det A` times the `k`-th standard basis vector. -/
theorem mulVec_adjugate_col {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    A *ᵥ (adjugate A).col k = A.det • Pi.single k 1 := by
  rw [← mulVec_single_one, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

/-- `thm-det-zero-dependent`: over a field, `det A = 0` exactly when
`A x = 0` has a nonzero solution `x`. -/
theorem det_eq_zero_iff_exists_mulVec {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.det = 0 ↔ ∃ x ≠ 0, A *ᵥ x = 0 :=
  exists_mulVec_eq_zero_iff.symm

/-- `thm-det-zero-dependent`: over a field, `det A = 0` exactly when the
columns of `A` are linearly dependent. -/
theorem det_eq_zero_iff_cols_dependent {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.det = 0 ↔ ¬ LinearIndependent K A.col := by
  rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]

/-- `lem-det-transpose`: a matrix and its transpose have the same determinant. -/
theorem det_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Aᵀ.det = A.det :=
  det_transpose A

end RealAlgebraBook.AppA
