/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Facts about the trace (supporting)

Facts the paper uses without stating them: the expected residual trace is the expectation of the
trace, the eigenvalue tail `τ_r` of a positive-semidefinite matrix is nonnegative, and `e_r(A) > 0`
when `r ≤ rank A`. The strict inequality `rank A > r` gives `τ_r(A) > 0` because the number
of positive eigenvalues equals the rank.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The expected residual trace is the expectation of the trace. -/
theorem expectedResidualTrace_eq_expectation (k : ℕ) (R : Matrix (Fin n) (Fin n) ℂ) :
    expectedResidualTrace k R = expectation (fun R => (trace R).re) k R := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    simp only [expectedResidualTrace, expectation, ih]
    split_ifs <;> simp

/-- The eigenvalue tail of a positive-semidefinite matrix is nonnegative. -/
theorem tailEigenvalueSum_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (r : ℕ) :
    0 ≤ tailEigenvalueSum A hA.1 r := by
  unfold tailEigenvalueSum
  refine Finset.sum_nonneg fun j _ => ?_
  have h := hA.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)
  simpa [IsHermitian.eigenvalues] using h

/-- `e_r(A) > 0` when `r ≤ rank A`: at least `r` eigenvalues are positive. -/
theorem esymmEigenvalues_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hr : r ≤ A.rank) : 0 < esymmEigenvalues A hA.1 r := by
  classical
  set P := Finset.univ.filter (fun i => hA.1.eigenvalues i ≠ 0) with hP
  have hcard : r ≤ P.card := by
    rw [hP, ← Fintype.card_subtype, ← hA.1.rank_eq_card_non_zero_eigs]; exact hr
  obtain ⟨T, hTP, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hTpos : 0 < ∏ j ∈ T, hA.1.eigenvalues j := by
    refine Finset.prod_pos fun j hj => ?_
    have hne : hA.1.eigenvalues j ≠ 0 := (Finset.mem_filter.mp (hTP hj)).2
    exact lt_of_le_of_ne (hA.eigenvalues_nonneg j) (Ne.symm hne)
  refine hTpos.trans_le (Finset.single_le_sum (f := fun T => ∏ j ∈ T, hA.1.eigenvalues j)
    (fun T _ => Finset.prod_nonneg fun j _ => hA.eigenvalues_nonneg j) ?_)
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩

/-- `τ_r(A) > 0` when `rank A > r`: the eigenvalue of index `r` (zero-based) is positive. -/
theorem tailEigenvalueSum_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hr : r < A.rank) : 0 < tailEigenvalueSum A hA.1 r := by
  have hrn : r < Fintype.card (Fin n) := by
    simpa using hr.trans_le (Matrix.rank_le_width A)
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) with he
  have hnonneg : ∀ j, 0 ≤ hA.1.eigenvalues₀ j := fun j => by
    have h := hA.eigenvalues_nonneg (e j)
    simpa [IsHermitian.eigenvalues, he] using h
  set j0 : Fin (Fintype.card (Fin n)) := ⟨r, hrn⟩ with hj0
  have hpos : 0 < hA.1.eigenvalues₀ j0 := by
    by_contra hle
    push Not at hle
    have hzero : ∀ j : Fin (Fintype.card (Fin n)), r ≤ (j : ℕ) → hA.1.eigenvalues₀ j = 0 :=
      fun j hj => le_antisymm ((hA.1.eigenvalues₀_antitone (show j0 ≤ j from hj)).trans hle)
        (hnonneg j)
    have hrank : A.rank ≤ r := by
      rw [hA.1.rank_eq_card_non_zero_eigs]
      have hlt : ∀ i : {i // hA.1.eigenvalues i ≠ 0}, ((e.symm i.val : Fin _) : ℕ) < r := by
        intro i
        by_contra h
        push Not at h
        exact i.property (by simpa [IsHermitian.eigenvalues, he] using hzero _ h)
      calc Fintype.card {i // hA.1.eigenvalues i ≠ 0} ≤ Fintype.card (Fin r) :=
            Fintype.card_le_of_injective (fun i => ⟨(e.symm i.val : ℕ), hlt i⟩) fun a b hab => by
              apply Subtype.ext; apply e.symm.injective; apply Fin.ext
              simpa using congrArg Fin.val hab
        _ = r := Fintype.card_fin r
    omega
  unfold tailEigenvalueSum
  exact hpos.trans_le (Finset.single_le_sum (fun j _ => hnonneg j) (by simp [hj0]))

end Proof
