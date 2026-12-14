module

public import Proof.Reduction
public import Proof.Spectral

/-!
# Trace tails and the positive semidefinite order

Clip the eigenvalues at the first omitted one. In any orthonormal basis the leading
diagonal entries of the clipped matrix cannot sum to more than the clipped leading
eigenvalues. The complementary diagonal sum must therefore cover the spectral tail.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}
variable {A R : Matrix (Fin n) (Fin n) ℂ}

lemma trace_re_eq_sum_eigenvalues (h : A.IsHermitian) :
    (trace A).re = ∑ i, h.eigenvalues i := by
  rw [h.trace_eq_sum_eigenvalues, Complex.re_sum]
  rfl

lemma re_trace_eq_sum_diag (A : Matrix (Fin n) (Fin n) ℂ) :
    (trace A).re = ∑ i, (A i i).re := by simp [trace, Complex.re_sum]

lemma eigen_cutoff (hA : A.PosSemidef) (r : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ i ∈ headIndices n r, c ≤ hA.1.eigenvalues i) ∧
      (∀ i ∈ (headIndices n r)ᶜ, hA.1.eigenvalues i ≤ c) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  by_cases hr : r < Fintype.card (Fin n)
  · let j : Fin (Fintype.card (Fin n)) := ⟨r, hr⟩
    refine ⟨hA.1.eigenvalues₀ j, ?_, ?_, ?_⟩
    · simpa [e, IsHermitian.eigenvalues] using hA.eigenvalues_nonneg (e j)
    · intro i hi
      have hi' : (e.symm i).val < r := (Finset.mem_filter.mp hi).2
      exact hA.1.eigenvalues₀_antitone (show e.symm i ≤ j from hi'.le)
    · intro i hi
      have hi' : r ≤ (e.symm i).val := le_of_not_gt fun h =>
        Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact hA.1.eigenvalues₀_antitone (show j ≤ e.symm i from hi')
  · refine ⟨0, le_rfl, fun i _ => hA.eigenvalues_nonneg i, fun i hi => ?_⟩
    exact (Finset.mem_compl.mp hi (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_lt_of_le (e.symm i).isLt (le_of_not_gt hr)⟩)).elim

/-- Sum of diagonal entries in the last slots of an arbitrary unitary basis. -/
noncomputable def lastDiag (U : unitary (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) : ℝ :=
  ∑ i ∈ (headIndices n r)ᶜ, (Unitary.conjStarAlgAut ℂ _ (star U) A i i).re

lemma lastDiag_self (hA : A.IsHermitian) (r : ℕ) :
    lastDiag hA.eigenvectorUnitary A r = tailEigenvalueSum A hA r := by
  rw [lastDiag, tail_eq_sum_compl, hA.conjStarAlgAut_star_eigenvectorUnitary]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_apply_eq]
  rfl

lemma diag_mono (U : unitary (Matrix (Fin n) (Fin n) ℂ))
    (h : (A - R).PosSemidef) (i : Fin n) :
    (Unitary.conjStarAlgAut ℂ _ (star U) R i i).re ≤
      (Unitary.conjStarAlgAut ℂ _ (star U) A i i).re := by
  have hp : (Unitary.conjStarAlgAut ℂ _ (star U) (A - R)).PosSemidef := by
    rw [Unitary.conjStarAlgAut_star_apply]
    rw [Matrix.star_eq_conjTranspose]
    exact h.conjTranspose_mul_mul_same (U : Matrix (Fin n) (Fin n) ℂ)
  have h0 := re_diag_nonneg hp i
  rwa [map_sub, Matrix.sub_apply, Complex.sub_re, sub_nonneg] at h0

lemma lastDiag_mono (U : unitary (Matrix (Fin n) (Fin n) ℂ))
    (h : (A - R).PosSemidef) (r : ℕ) : lastDiag U R r ≤ lastDiag U A r :=
  Finset.sum_le_sum fun i _ => diag_mono U h i

lemma tail_le_lastDiag (hA : A.PosSemidef) (r : ℕ) (U : unitary (Matrix (Fin n) (Fin n) ℂ)) :
    tailEigenvalueSum A hA.1 r ≤ lastDiag U A r := by
  obtain ⟨c, -, hc1, hc2⟩ := eigen_cutoff hA r
  let S := headIndices n r
  let x := fun i => min c (hA.1.eigenvalues i)
  let Y := inBasis hA.1.eigenvectorUnitary x
  have hY : (A - Y).PosSemidef := by
    have h := inBasis_psd hA.1.eigenvectorUnitary (fun i => hA.1.eigenvalues i - x i)
      (fun i => sub_nonneg.mpr (min_le_right _ _))
    rw [inBasis_sub, inBasis_self hA.1] at h
    exact h
  have hC : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Y).PosSemidef := by
    have h := inBasis_psd hA.1.eigenvectorUnitary (fun i => c - x i)
      (fun i => sub_nonneg.mpr (min_le_left _ _))
    rw [inBasis_sub _ (fun _ => c) x, inBasis_const] at h
    exact h
  let Z := Unitary.conjStarAlgAut ℂ _ (star U) Y
  have ht : (∑ i ∈ S, x i) + ∑ i ∈ Sᶜ, x i =
      (∑ i ∈ S, (Z i i).re) + ∑ i ∈ Sᶜ, (Z i i).re := by
    rw [Finset.sum_add_sum_compl, Finset.sum_add_sum_compl, ← re_trace_eq_sum_diag,
      ← trace_inBasis hA.1.eigenvectorUnitary x]
    unfold Z
    have hU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      U.property.2
    rw [Unitary.conjStarAlgAut_star_apply, trace_mul_cycle, hU, Matrix.one_mul]
  have h1 : ∑ i ∈ S, (Z i i).re ≤ ∑ i ∈ S, x i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := diag_mono U hC i
    rw [map_smul, map_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re] at h
    exact h.trans_eq (min_eq_left (hc1 _ hi)).symm
  have h2 : ∑ i ∈ Sᶜ, x i = tailEigenvalueSum A hA.1 r := by
    rw [tail_eq_sum_compl]
    exact Finset.sum_congr rfl fun i hi => min_eq_right (hc2 _ hi)
  refine le_trans ?_ (lastDiag_mono U hY r)
  change tailEigenvalueSum A hA.1 r ≤ ∑ i ∈ Sᶜ, (Z i i).re
  linarith

lemma tailEigenvalueSum_mono (hA : A.PosSemidef) (hR : R.PosSemidef)
    (h : (A - R).PosSemidef) (r : ℕ) :
    tailEigenvalueSum R hR.1 r ≤ tailEigenvalueSum A hA.1 r := by
  rw [← lastDiag_self hA.1]
  exact (tail_le_lastDiag hR r _).trans (lastDiag_mono _ h r)

end Proof
