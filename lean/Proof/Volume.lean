module

public import Proof.Potential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The volume-sampling potential

Eliminating the two blocks in opposite orders gives
`det A_SS P(R(S)) = P(A) det (A(I+tA)⁻¹)_SS`. Sum principal minors in an
eigenbasis. In the resulting expansion, a set U occurs once per r-subset of U.
Split U into an r-subset and a disjoint tail set to sum the remaining weights.
-/

@[expose] public section

namespace Proof

open Matrix Finset
open scoped ComplexOrder

variable {n r : ℕ}

lemma sum_principal_inBasis (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (x : Fin n → ℝ)
    (hrn : r ≤ n) :
    ∑ S ∈ univ.powersetCard r, (principal (inBasis U x) S).det.re =
      ∑ S ∈ univ.powersetCard r, ∏ i ∈ S, x i := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (x i : ℂ)
  have hp : (inBasis U x).charpoly = D.charpoly := by
    rw [inBasis, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc,
      U.property.1, Matrix.one_mul]
  have h := congrArg (fun p : Polynomial ℂ => p.coeff (Fintype.card (Fin n) - r)) hp
  have hr : r ≤ Fintype.card (Fin n) := by simpa using hrn
  rw [charpoly_coeff_eq_sum_minors _ r hr, charpoly_coeff_eq_sum_minors _ r hr] at h
  have he := congrArg Complex.re (mul_left_cancel₀ (by simp : (-1 : ℂ) ^ r ≠ 0) h)
  rw [Complex.re_sum, Complex.re_sum] at he
  refine he.trans (sum_congr rfl fun S _ => ?_)
  unfold D
  rw [submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
  simp only [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re, prod_coe_sort]

lemma sum_principal_eq_esymm {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hrn : r ≤ n) :
    ∑ S ∈ univ.powersetCard r, (principal A S).det.re = esymmEigenvalues A hA r := by
  have h := sum_principal_inBasis hA.eigenvectorUnitary hA.eigenvalues hrn
  rw [inBasis_self hA] at h
  exact h

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Expand all unused factors and reindex by the union U. -/
lemma complete_subset (x : ι → ℝ) (t : ℝ) {S : Finset ι} (hS : S.card = r) :
    (∏ i ∈ S, x i) * ∏ i ∈ Sᶜ, (1 + t * x i) =
      ∑ U : Finset ι with S ⊆ U, t ^ (U.card - r) * ∏ i ∈ U, x i := by
  rw [prod_one_add, Finset.mul_sum]
  refine sum_bij' (fun T _ => S ∪ T) (fun U _ => U \ S) ?_ ?_ ?_ ?_ ?_
  · intro T _
    exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · intro U _
    exact mem_powerset.mpr fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  · intro T hT
    exact union_sdiff_cancel_left (disjoint_left.mpr fun i hi hit =>
      mem_compl.mp (mem_powerset.mp hT hit) hi)
  · exact fun U hU => union_sdiff_of_subset (mem_filter.mp hU).2
  · intro T hT
    have hd : Disjoint S T :=
      disjoint_left.mpr fun i hi hit => mem_compl.mp (mem_powerset.mp hT hit) hi
    rw [prod_mul_distrib, prod_const, prod_union hd, card_union_of_disjoint hd, hS,
      Nat.add_sub_cancel_left, mul_left_comm]

/-- A term indexed by U occurs once for every possible original S ⊆ U. -/
lemma sum_complete_subset (x : ι → ℝ) (t : ℝ) (r : ℕ) :
    ∑ S ∈ univ.powersetCard r, (∏ i ∈ S, x i) * ∏ i ∈ Sᶜ, (1 + t * x i) =
      ∑ U : Finset ι, ((U.powersetCard r).card : ℝ) *
        (t ^ (U.card - r) * ∏ i ∈ U, x i) := by
  let w := fun U : Finset ι => t ^ (U.card - r) * ∏ i ∈ U, x i
  calc
    _ = ∑ S ∈ univ.powersetCard r, ∑ U : Finset ι with S ⊆ U, w U :=
      sum_congr rfl fun S hS => complete_subset x t (mem_powersetCard.mp hS).2
    _ = ∑ U : Finset ι, ∑ _S ∈ U.powersetCard r, w U := by
      apply Finset.sum_comm' (f := fun _ U => w U)
      intro S U
      simp [and_comm]
    _ = _ := by simp [w]

/-- Charge U to one pair with union U. Different U use disjoint fibers. -/
lemma completed_weight_bound {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t)
    {H : Finset ι} (hH : H.card ≤ r) :
    ∑ U : Finset ι, ((U.powersetCard r).card : ℝ) *
        (t ^ (U.card - r) * ∏ i ∈ U, x i) ≤
      2 ^ r * (∑ S ∈ univ.powersetCard r, ∏ i ∈ S, x i) *
        ∏ i ∈ Hᶜ, (1 + 2 * t * x i) := by
  let F := (univ : Finset ι).powersetCard r ×ˢ Hᶜ.powerset
  let w : Finset ι × Finset ι → ℝ := fun p =>
    2 ^ r * (∏ i ∈ p.1, x i) * ∏ i ∈ p.2, (2 * t * x i)
  have hw : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun i _ => hx i))
      (prod_nonneg fun i _ => mul_nonneg (by positivity) (hx i))
  have he : ∑ p ∈ F, w p = 2 ^ r * (∑ S ∈ univ.powersetCard r, ∏ i ∈ S, x i) *
      ∏ i ∈ Hᶜ, (1 + 2 * t * x i) := by
    rw [Finset.mul_sum, Finset.sum_mul, prod_one_add]
    unfold F
    rw [sum_product]
    refine sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
  rw [← he, ← sum_fiberwise F (fun p => p.1 ∪ p.2) w]
  refine sum_le_sum fun U _ => ?_
  rcases lt_or_ge U.card r with hu | hu
  · rw [powersetCard_eq_empty.mpr hu, card_empty, Nat.cast_zero, zero_mul]
    exact sum_nonneg fun p _ => hw p
  obtain ⟨S, hHS, hSU, hs⟩ := exists_subsuperset_card_eq (inter_subset_left (s₁ := U) (s₂ := H))
    ((card_le_card inter_subset_right).trans hH) hu
  have ht' : U \ S ⊆ Hᶜ := by
    intro i hi
    obtain ⟨hiu, his⟩ := mem_sdiff.mp hi
    exact mem_compl.mpr fun h => his (hHS (mem_inter.mpr ⟨hiu, h⟩))
  have hp : (S, U \ S) ∈ F.filter (fun p => p.1 ∪ p.2 = U) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hs⟩,
      mem_powerset.mpr ht'⟩, union_sdiff_of_subset hSU⟩
  refine le_trans ?_ (single_le_sum (f := w) (fun p _ => hw p) hp)
  have hcount : ((U.powersetCard r).card : ℝ) ≤ 2 ^ U.card := by
    have hsub : U.powersetCard r ⊆ U.powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    exact_mod_cast (card_le_card hsub).trans_eq (card_powerset U)
  refine (mul_le_mul_of_nonneg_right hcount
    (mul_nonneg (pow_nonneg ht _) (prod_nonneg fun i _ => hx i))).trans_eq ?_
  dsimp only [w]
  rw [prod_mul_distrib, prod_const, card_sdiff_of_subset hSU, hs, mul_pow,
    ← prod_sdiff hSU (f := x)]
  have hp2 : (2 : ℝ) ^ U.card = 2 ^ r * 2 ^ (U.card - r) := by
    rw [← pow_add, Nat.add_sub_of_le hu]
  rw [hp2]
  ring

lemma damped_weight_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hrn : r ≤ n) {t : ℝ} (ht : 0 ≤ t) (htτ : t * tailEigenvalueSum A hA.1 r = r) :
    potential t A * ∑ S ∈ univ.powersetCard r, (principal (damped t A) S).det.re ≤
      Real.exp (3 * r) * esymmEigenvalues A hA.1 r := by
  let x := hA.1.eigenvalues
  let H := headIndices n r
  have hx : ∀ i, 0 ≤ x i := hA.eigenvalues_nonneg
  have hpos : ∀ i, 0 < 1 + t * x i := fun i =>
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hx i))
  have htail : ∏ i ∈ Hᶜ, (1 + 2 * t * x i) ≤ Real.exp (2 * r) := by
    refine (Real.prod_one_add_le_exp_sum _ (fun i => mul_nonneg
      (show 0 ≤ 2 * t by positivity) (hx i))).trans_eq ?_
    rw [← Finset.mul_sum, mul_assoc, ← tail_eq_sum_compl hA.1, htτ]
  have h2 : (2 : ℝ) ^ r ≤ Real.exp r := by
    refine (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le r).trans_eq ?_
    rw [← Real.exp_natCast_mul, mul_one]
  rw [damped_spectral hA ht, sum_principal_inBasis _ _ hrn, potential_eq_prod hA.1, Finset.mul_sum]
  calc
    _ = ∑ S ∈ univ.powersetCard r, (∏ i ∈ S, x i) * ∏ i ∈ Sᶜ, (1 + t * x i) := by
      refine sum_congr rfl fun S _ => ?_
      rw [prod_div_distrib, ← prod_mul_prod_compl S (fun i => 1 + t * x i)]
      have hn := (prod_pos (fun i (_ : i ∈ S) => hpos i)).ne'
      change (∏ i ∈ S, (1 + t * x i)) * (∏ i ∈ Sᶜ, (1 + t * x i)) *
        ((∏ i ∈ S, x i) / ∏ i ∈ S, (1 + t * x i)) = _
      field_simp
    _ ≤ 2 ^ r * esymmEigenvalues A hA.1 r * ∏ i ∈ Hᶜ, (1 + 2 * t * x i) := by
      rw [sum_complete_subset]
      exact completed_weight_bound hx ht (card_headIndices_le n r)
    _ ≤ Real.exp r * esymmEigenvalues A hA.1 r * Real.exp (2 * r) := by
      have hE : 0 ≤ esymmEigenvalues A hA.1 r :=
        sum_nonneg fun S _ => prod_nonneg fun i _ => hx i
      exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hE) htail
        (prod_nonneg fun i _ => add_nonneg zero_le_one (mul_nonneg (by positivity) (hx i)))
        (mul_nonneg (Real.exp_pos _).le hE)
    _ = _ := by rw [mul_right_comm, ← Real.exp_add, show (r : ℝ) + 2 * r = 3 * r by ring]

end Proof
