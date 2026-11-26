import Mathlib
import RealAlgebraBook.Ch01

/-!
# Chapter 11: Cylindrical decomposition in n variables

Machine-checked versions of results chapter 11 proves by hand, each named
by its label in the chapter's .qmd file.
-/

namespace RealAlgebraBook.Ch11

open Polynomial

/-- `thm-cad-exists` for `n = 1`: for finitely many nonzero real
polynomials there is a finite set `S` of points (their real roots) such
that every polynomial has constant sign on every interval that avoids
`S`. The cells of the line are such intervals, and its point cells are
trivially sign-invariant. -/
theorem exists_sign_invariant_decomposition (F : Finset ℝ[X]) (hF : ∀ f ∈ F, f ≠ 0) :
    ∃ S : Finset ℝ, ∀ s : Set ℝ, s.OrdConnected → (∀ z ∈ s, z ∉ S) →
      ∀ f ∈ F, ∀ x ∈ s, ∀ y ∈ s, SignType.sign (f.eval x) = SignType.sign (f.eval y) := by
  refine ⟨F.biUnion fun f => f.roots.toFinset, ?_⟩
  intro s hs hS f hf x hx y hy
  refine RealAlgebraBook.Ch01.sign_eq_between_roots f hs ?_ hx hy
  intro z hz h0
  apply hS z hz
  rw [Finset.mem_biUnion]
  exact ⟨f, hf, Multiset.mem_toFinset.mpr ((mem_roots (hF f hf)).mpr h0)⟩

/-- `exr-ch10-odd`: if a decomposition has an odd number of cells and each
of them carries a stack with an odd number of cells, the cells of all the
stacks together are odd in number. -/
theorem odd_sum_of_odd {ι : Type*} (s : Finset ι) (c : ι → ℕ) (hs : Odd s.card)
    (hc : ∀ i ∈ s, Odd (c i)) : Odd (∑ i ∈ s, c i) := by
  rw [Nat.odd_iff] at hs ⊢
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun i hi => Nat.odd_iff.mp (hc i hi))]
  simpa using hs

end RealAlgebraBook.Ch11
