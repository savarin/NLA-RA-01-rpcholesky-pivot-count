module

public import Proof.Terminal

/-!
# The determinant of the conditional mean

Compare the degree-r term in the determinant potential to the full determinant.
The terminal residual contributes at most its trace in the tangent inequality.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n r : ℕ} {A E F : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)} {t ξ : ℝ}

lemma esymm_term_le (hA : A.PosSemidef) (ht : 0 ≤ t) (r : ℕ) :
    t ^ r * esymmEigenvalues A hA.1 r ≤ potential t A := by
  rw [potential_eq_prod hA.1, Finset.prod_one_add, esymmEigenvalues, Finset.mul_sum]
  calc
    _ = ∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, t * hA.1.eigenvalues i := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1)
      (fun _ _ _ => Finset.prod_nonneg fun i _ => mul_nonneg ht (hA.eigenvalues_nonneg i))

lemma potential_add_le (hF : F.PosSemidef) (hE : E.PosSemidef) (ht : 0 ≤ t) :
    potential t (F + E) ≤ potential t F * Real.exp (t * (trace E).re) := by
  let H := 1 + t • F
  have hH : H.PosDef := PosDef.one.add_posSemidef (hF.smul ht)
  have h1 : (1 - H⁻¹).PosSemidef := by
    have he := pd_mul_inv hH
    change (1 + t • F) * H⁻¹ = 1 at he
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at he
    rw [show 1 - H⁻¹ = t • (F * H⁻¹) by rw [eq_comm, eq_sub_iff_add_eq']; exact he]
    exact (damped_psd hF ht).smul ht
  have h2 : (trace (H⁻¹ * E)).re ≤ (trace E).re := by
    simpa only [Matrix.one_mul] using trace_mul_mono_left hE h1
  have h3 : (trace (H⁻¹ * (H + t • E))).re - Fintype.card (Fin n) ≤ t * (trace E).re := by
    rw [Matrix.mul_add, pd_inv_mul hH, Matrix.mul_smul, trace_add, trace_one, trace_smul,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.natCast_re]
    linarith [mul_le_mul_of_nonneg_left h2 ht]
  rw [potential, smul_add, ← add_assoc]
  exact (det_tangent hH (hH.posSemidef.add (hE.smul ht))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (Complex.lt_def.mp hH.det_pos).1.le)

lemma det_terminal_weight (hA : A.IsHermitian) (hp : (principal A S).PosDef) (hξ : 0 < ξ) :
    ξ ^ S.card * potential ξ⁻¹ (A - setResidual A S) =
      (principal A S).det.re * (meanWeight A S ξ).det.re := by
  let X := extensionMatrix A S
  let G := principal A S
  let B := (columns A S)ᴴ
  have hx : G * Xᴴ = B := by
    have h := congrArg Matrix.conjTranspose (extension_mul hp)
    rw [conjTranspose_mul, hp.1.eq] at h
    exact h
  have he : G * meanWeight A S ξ =
      (ξ : ℂ) • (1 + B * ((ξ⁻¹ : ℝ) • X)) := by
    change G * (Xᴴ * X + (ξ : ℂ) • G⁻¹) = _
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hx, Matrix.mul_smul, pd_mul_inv hp, Matrix.mul_smul,
      smul_add, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    have heξ : (ξ : ℂ) * ((ξ⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hξ.ne', Complex.ofReal_one]
    erw [heξ, one_smul, add_comm]
  rw [terminal_part hA, potential, ← det_mul_re hp.posSemidef, he, det_smul,
    Fintype.card_coe, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Matrix.smul_mul,
    det_one_add_mul_comm]

lemma esymm_le_weight (hA : A.PosSemidef) (hp : (principal A S).PosDef) (hξ : 0 < ξ)
    (hc : ξ * S.card = (trace (setResidual A S)).re) :
    esymmEigenvalues A hA.1 S.card ≤
      (principal A S).det.re * (meanWeight A S ξ).det.re * Real.exp S.card := by
  let E := setResidual A S
  have hE := setResidual_posSemidef hA hp
  have hF : (A - E).PosSemidef := by
    unfold E
    rw [terminal_part hA.1, extensionMatrix]
    exact hp.inv.posSemidef.mul_mul_conjTranspose_same _
  have h1 := potential_add_le hF hE (inv_nonneg.mpr hξ.le)
  rw [show A - E + setResidual A S = A from sub_add_cancel _ _, ← hc,
    inv_mul_cancel_left₀ hξ.ne'] at h1
  have h2 := (esymm_term_le hA (inv_nonneg.mpr hξ.le) S.card).trans h1
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hξ.le S.card)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ.ne', one_pow, one_mul,
    ← mul_assoc, det_terminal_weight hA.1 hp hξ] at h3
  exact h3

end Proof
