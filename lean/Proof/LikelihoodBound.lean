/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ConditionalMean
public import Proof.GaussianSum

/-!
# Likelihood bound (paper, Proposition 1.3)

If `rank A > r`, then `∑_{|S| = r, ν(S) > 0} μ(S)² / ν(S) ≤ e^{7r}`.

Proved here from the Occupation bound (3.1), the Conditional mean (4.1) and the Gaussian sum (5.1),
applied with `B = B₀` to the family of supported sets, together with the facts the paper's proof
states about `B₀`: `0 ⪯ B₀ ⪯ I` and `tr B₀ ≤ 2r` by diagonalizing `A`.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The zero regularizer can occur for r = 0 or when the tail vanishes.
Lean returns zero for the inverse of a singular matrix. -/
lemma ridgeMatrix_zero_reg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hz : tailEigenvalueSum A hA.1 r / r = 0) :
    ridgeMatrix A hA.1 r = 0 ∨ ridgeMatrix A hA.1 r = 1 := by
  simp only [ridgeMatrix, hz, Complex.ofReal_zero, zero_smul, add_zero]
  rcases Matrix.nonsing_inv_cancel_or_zero A with h | h
  · exact Or.inr h.2
  · exact Or.inl (by rw [h, Matrix.mul_zero])

/-- `B₀ ⪰ 0`. -/
theorem ridgeMatrix_posSemidef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (r : ℕ) :
    (ridgeMatrix A hA.1 r).PosSemidef := by
  rcases (div_nonneg (tailEigenvalueSum_nonneg hA r) (Nat.cast_nonneg r)).eq_or_lt with h | h
  · rcases ridgeMatrix_zero_reg hA h.symm with he | he
    · rw [he]; exact PosSemidef.zero
    · rw [he]; exact PosSemidef.one
  rw [ridgeMatrix, ridge_spectral hA h]
  exact inBasis_psd _ _ fun i => div_nonneg (hA.eigenvalues_nonneg i)
    (add_nonneg (hA.eigenvalues_nonneg i) h.le)

/-- `B₀ ⪯ I`. -/
theorem one_sub_ridgeMatrix_posSemidef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (r : ℕ) : (1 - ridgeMatrix A hA.1 r).PosSemidef := by
  rcases (div_nonneg (tailEigenvalueSum_nonneg hA r) (Nat.cast_nonneg r)).eq_or_lt with h | h
  · rcases ridgeMatrix_zero_reg hA h.symm with he | he
    · rw [he, sub_zero]; exact PosSemidef.one
    · rw [he, sub_self]; exact PosSemidef.zero
  rw [ridgeMatrix, ridge_spectral hA h, ← inBasis_one hA.1.eigenvectorUnitary, ← inBasis_sub]
  refine inBasis_psd _ _ fun i => sub_nonneg.mpr ?_
  exact div_le_one_of_le₀ (le_add_of_nonneg_right h.le)
    (add_nonneg (hA.eigenvalues_nonneg i) h.le)

/-- `tr B₀ ≤ r + (r/τ) ∑_{j > r} λ_j(A) = 2r` when `1 ≤ r < rank A`. -/
theorem trace_ridgeMatrix_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hr : 1 ≤ r) (hrank : r < A.rank) : (trace (ridgeMatrix A hA.1 r)).re ≤ 2 * r := by
  let ξ := tailEigenvalueSum A hA.1 r / r
  have hτ := tailEigenvalueSum_pos hA hrank
  have hξ : 0 < ξ := div_pos hτ (by exact_mod_cast (show 0 < r from hr))
  let f := fun i => hA.1.eigenvalues i / (hA.1.eigenvalues i + ξ)
  have h1 : ∑ i ∈ headIndices n r, f i ≤ (r : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ headIndices n r, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => div_le_one_of_le₀ (le_add_of_nonneg_right hξ.le)
          (add_nonneg (hA.eigenvalues_nonneg i) hξ.le)
      _ ≤ r := by simpa using (Nat.cast_le (α := ℝ)).mpr (card_headIndices_le n r)
  have h2 : ∑ i ∈ (headIndices n r)ᶜ, f i ≤ (r : ℝ) := by
    calc
      _ ≤ ∑ i ∈ (headIndices n r)ᶜ, hA.1.eigenvalues i / ξ :=
        Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hA.eigenvalues_nonneg i) hξ
          (le_add_of_nonneg_left (hA.eigenvalues_nonneg i))
      _ = r := by
        rw [← Finset.sum_div, ← tail_eq_sum_compl]
        unfold ξ
        field_simp
  rw [ridgeMatrix, ridge_spectral hA hξ, trace_inBasis,
    ← Finset.sum_add_sum_compl (headIndices n r),
    two_mul]
  exact add_le_add h1 h2

/-- The numerical step: `4^{r-1} e^r (8e²)^r ≤ e^{7r}`, since `32 ≤ e⁴`. -/
theorem likelihood_constant (r : ℕ) :
    (4 : ℝ) ^ (r - 1) * Real.exp r * (8 * Real.exp 2) ^ r ≤ Real.exp (7 * r) := by
  have h4 : (4 : ℝ) ^ (r - 1) ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
  have he : Real.exp r = Real.exp 1 ^ r := by rw [← Real.exp_natCast_mul, mul_one]
  have h7 : Real.exp (7 * r) = Real.exp 7 ^ r := by rw [← Real.exp_natCast_mul, mul_comm]
  have h32 : (32 : ℝ) ≤ Real.exp 4 := by
    have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1) zero_le_one
      norm_num at this ⊢; linarith
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]
    calc (32 : ℝ) ≤ (5 / 2) ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have key : 4 * Real.exp 1 * (8 * Real.exp 2) ≤ Real.exp 7 := by
    have h : Real.exp 7 = Real.exp 4 * Real.exp 1 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h]
    nlinarith [Real.exp_pos 1, Real.exp_pos 2, mul_pos (Real.exp_pos 1) (Real.exp_pos 2)]
  calc (4 : ℝ) ^ (r - 1) * Real.exp r * (8 * Real.exp 2) ^ r
      ≤ 4 ^ r * Real.exp 1 ^ r * (8 * Real.exp 2) ^ r := by
        rw [he]; gcongr
    _ = (4 * Real.exp 1 * (8 * Real.exp 2)) ^ r := by rw [← mul_pow, ← mul_pow]
    _ ≤ Real.exp 7 ^ r := by gcongr
    _ = Real.exp (7 * r) := h7.symm

open scoped Classical in
/-- **Proposition 1.3 (Likelihood bound).** If `rank A > r`, then
`∑_{|S| = r, ν(S) > 0} μ(S)² / ν(S) ≤ e^{7r}`. -/
theorem likelihood_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hrank : r < A.rank) :
    ∑ S ∈ (Finset.univ.powersetCard r).filter (fun S => 0 < volumeLaw A hA.1 S),
      pivotLaw A S ^ 2 / volumeLaw A hA.1 S ≤ Real.exp (7 * r) := by
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst r
    simp [Finset.sum_filter, volumeLaw, esymmEigenvalues, pivotLaw, orderWeight, principal]
  set F := (Finset.univ.powersetCard r).filter (fun S => 0 < volumeLaw A hA.1 S) with hFdef
  set G := F.filter (fun S => 0 < pivotLaw A S) with hGdef
  have memG : ∀ S ∈ G, S.card = r ∧ 0 < volumeLaw A hA.1 S ∧ 0 < pivotLaw A S := by
    intro S hS
    simp only [hGdef, hFdef, Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact ⟨hS.1.1.2, hS.1.2, hS.2⟩
  -- Sets with `μ(S) = 0` contribute nothing.
  have h1 : ∑ S ∈ F, pivotLaw A S ^ 2 / volumeLaw A hA.1 S =
      ∑ S ∈ G, pivotLaw A S ^ 2 / volumeLaw A hA.1 S := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S hSF hSG => ?_
    have hle : pivotLaw A S ≤ 0 :=
      not_lt.mp fun h => hSG (Finset.mem_filter.mpr ⟨hSF, h⟩)
    have h0 : pivotLaw A S = 0 := le_antisymm hle (pivotLaw_nonneg hA S)
    simp [h0]
  -- Lemmas 3.1 and 4.1, set by set.
  have h2 : ∀ S ∈ G, pivotLaw A S ^ 2 / volumeLaw A hA.1 S ≤
      (4 ^ (r - 1) * Real.exp r) * ∏ i ∈ S, (rootMean A S i i).re := by
    intro S hS
    obtain ⟨hcard, hν, hμ⟩ := memG S hS
    have hrankS : S.card < A.rank := hcard ▸ hrank
    have hprod : 0 ≤ ∏ i ∈ S, (rootMean A S i i).re := by
      refine Finset.prod_nonneg fun i hi => ?_
      have hpos := (rootMean_posDef hA hrankS hμ).diag_pos (i := ⟨i, hi⟩)
      exact (Complex.lt_def.mp hpos).1.le
    rw [div_le_iff₀ hν]
    calc pivotLaw A S ^ 2
        ≤ 4 ^ (r - 1) * (det (principal (rootMean A S) S)).re *
            ∏ j ∈ S, (rootMean A S j j).re := occupation_bound hA hcard hrank hμ
      _ ≤ 4 ^ (r - 1) * (Real.exp r * volumeLaw A hA.1 S) *
            ∏ j ∈ S, (rootMean A S j j).re := by
          gcongr
          exact conditionalMean_det_le hA hcard hrank hμ
      _ = 4 ^ (r - 1) * Real.exp r * (∏ i ∈ S, (rootMean A S i i).re) *
            volumeLaw A hA.1 S := by ring
  -- Lemma 5.1 with `B = B₀`.
  have h3 : ∑ S ∈ G, ∏ i ∈ S, (rootMean A S i i).re ≤ (8 * Real.exp 2) ^ r := by
    refine gaussian_sum (ridgeMatrix_posSemidef hA r) (one_sub_ridgeMatrix_posSemidef hA r)
      (trace_ridgeMatrix_le hA hr hrank) G (fun S hS => ⟨(memG S hS).1, ?_⟩) (fun S => rootMean A S)
      (fun S hS => ?_) (fun S hS => ?_)
    · obtain ⟨hcard, -, hμ⟩ := memG S hS
      exact principal_ridgeMatrix_posDef hA hcard hrank hμ
    · obtain ⟨hcard, -, hμ⟩ := memG S hS
      exact rootMean_posDef hA (hcard ▸ hrank) hμ
    · obtain ⟨hcard, -, hμ⟩ := memG S hS
      exact conditionalMean_trace_le hA hcard hrank hμ
  have hc : 0 ≤ (4 : ℝ) ^ (r - 1) * Real.exp r := by positivity
  calc ∑ S ∈ F, pivotLaw A S ^ 2 / volumeLaw A hA.1 S
      = ∑ S ∈ G, pivotLaw A S ^ 2 / volumeLaw A hA.1 S := h1
    _ ≤ ∑ S ∈ G, (4 ^ (r - 1) * Real.exp r) * ∏ i ∈ S, (rootMean A S i i).re :=
        Finset.sum_le_sum h2
    _ = (4 ^ (r - 1) * Real.exp r) * ∑ S ∈ G, ∏ i ∈ S, (rootMean A S i i).re := by
        rw [Finset.mul_sum]
    _ ≤ (4 ^ (r - 1) * Real.exp r) * (8 * Real.exp 2) ^ r := by gcongr
    _ ≤ Real.exp (7 * r) := likelihood_constant r

end Proof
