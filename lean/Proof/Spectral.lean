module

public import Proof.TraceFacts

/-!
# Real diagonal entries in a unitary basis

We use the same basis to control the ridge regularization and its trace. All spectral
expressions use ordinary scalar functions on the eigenvalues, including at zero.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (U : unitary (Matrix ι ι ℂ))

noncomputable def inBasis (x : ι → ℝ) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (x i : ℂ))

lemma inBasis_self {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    inBasis h.eigenvectorUnitary h.eigenvalues = A := by
  exact h.spectral_theorem.symm

lemma inBasis_one : inBasis U (fun _ => 1) = 1 := by
  unfold inBasis
  simp only [Complex.ofReal_one, diagonal_one, map_one]

lemma inBasis_add (x y : ι → ℝ) :
    inBasis U (fun i => x i + y i) = inBasis U x + inBasis U y := by
  unfold inBasis
  rw [← map_add, diagonal_add]
  simp only [Complex.ofReal_add]

lemma inBasis_sub (x y : ι → ℝ) :
    inBasis U (fun i => x i - y i) = inBasis U x - inBasis U y := by
  unfold inBasis
  rw [← map_sub, diagonal_sub]
  simp only [Complex.ofReal_sub]

lemma inBasis_mul (x y : ι → ℝ) :
    inBasis U (fun i => x i * y i) = inBasis U x * inBasis U y := by
  unfold inBasis
  rw [← map_mul, diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

lemma inBasis_smul (a : ℝ) (x : ι → ℝ) :
    inBasis U (fun i => a * x i) = (a : ℂ) • inBasis U x := by
  unfold inBasis
  rw [← map_smul, ← diagonal_smul]
  simp only [Complex.ofReal_mul]
  rfl

lemma inBasis_const (a : ℝ) : inBasis U (fun _ => a) = (a : ℂ) • 1 := by
  simpa only [mul_one, inBasis_one] using inBasis_smul U a (fun _ => 1)

lemma inBasis_inv (x : ι → ℝ) (hx : ∀ i, x i ≠ 0) :
    (inBasis U x)⁻¹ = inBasis U (fun i => (x i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← inBasis_mul]
  simp only [mul_inv_cancel₀ (hx _), inBasis_one]

lemma inBasis_psd (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) : (inBasis U x).PosSemidef := by
  rw [inBasis, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (U : Matrix ι ι ℂ) := Unitary.isUnit_coe
  apply hU.posSemidef_star_right_conjugate_iff.mpr
  exact posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hx i)

lemma trace_inBasis (x : ι → ℝ) : (trace (inBasis U x)).re = ∑ i, x i := by
  rw [inBasis, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, trace_diagonal, Complex.re_sum]
  simp

variable {n : ℕ}

/-- The regularized inverse is diagonal in the original eigenbasis, even for singular A. -/
lemma ridge_spectral {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {ξ : ℝ} (hξ : 0 < ξ) :
    A * (A + (ξ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      inBasis hA.1.eigenvectorUnitary (fun i => hA.1.eigenvalues i / (hA.1.eigenvalues i + ξ)) := by
  have he := inBasis_self hA.1
  have hd := inBasis_const hA.1.eigenvectorUnitary ξ
  have hi : ∀ i, hA.1.eigenvalues i + ξ ≠ 0 := fun i =>
    (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hξ).ne'
  have h := inBasis_mul hA.1.eigenvectorUnitary hA.1.eigenvalues
    (fun i => (hA.1.eigenvalues i + ξ)⁻¹)
  rw [← inBasis_inv _ _ hi, inBasis_add _ hA.1.eigenvalues (fun _ => ξ), hd, he] at h
  simpa only [div_eq_mul_inv] using h.symm

/-- The indices in the first r slots of Mathlib's decreasing list. -/
noncomputable def headIndices (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i).val < r

lemma card_headIndices_le (n r : ℕ) : (headIndices n r).card ≤ r := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hlt : ∀ i : ↥(headIndices n r), (e.symm i.val).val < r :=
    fun i => (Finset.mem_filter.mp i.property).2
  have hinj : Function.Injective (fun i : ↥(headIndices n r) => (⟨_, hlt i⟩ : Fin r)) := by
    intro i j h
    apply Subtype.ext
    apply e.symm.injective
    exact Fin.ext (congrArg (@Fin.val r) h)
  simpa using Fintype.card_le_of_injective _ hinj

lemma tail_eq_sum_compl {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (r : ℕ) :
    tailEigenvalueSum A hA r = ∑ i ∈ (headIndices n r)ᶜ, hA.eigenvalues i := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  unfold headIndices tailEigenvalueSum
  rw [Finset.compl_filter, Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e]
  simp [e, IsHermitian.eigenvalues]

end Proof
