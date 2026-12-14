module

public import Proof.Spectral
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Trace and determinant comparisons for positive matrices

The exponential bound applies even when the two factors do not commute.
Use cyclicity to work with a positive semidefinite congruence.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

lemma coe_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z := by
  exact Complex.ext rfl (Complex.le_def.mp hz).2

variable {ι : Type} [Fintype ι]
variable {X Y W : Matrix ι ι ℂ}

lemma psd_factor (hX : X.PosSemidef) :
    ∃ C : Matrix ι ι ℂ, C.PosSemidef ∧ C * C = X := by
  classical
  let x := fun i => Real.sqrt (hX.1.eigenvalues i)
  refine ⟨inBasis hX.1.eigenvectorUnitary x, inBasis_psd _ _ (fun i => Real.sqrt_nonneg _), ?_⟩
  rw [← inBasis_mul]
  have hx : (fun i => x i * x i) = hX.1.eigenvalues :=
    funext fun i => Real.mul_self_sqrt (hX.eigenvalues_nonneg i)
  rw [hx, inBasis_self hX.1]

lemma trace_mul_psd (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (trace (X * Y)).re := by
  obtain ⟨C, hC, he⟩ := psd_factor hX
  have h := (hY.conjTranspose_mul_mul_same C).trace_nonneg
  rw [hC.1.eq, trace_mul_cycle, he] at h
  exact (Complex.le_def.mp h).1

lemma trace_mul_mono (hW : W.PosSemidef) (h : (Y - X).PosSemidef) :
    (trace (W * X)).re ≤ (trace (W * Y)).re := by
  have hh := trace_mul_psd hW h
  rwa [Matrix.mul_sub, trace_sub, Complex.sub_re, sub_nonneg] at hh

lemma trace_mul_mono_left (hW : W.PosSemidef) (h : (Y - X).PosSemidef) :
    (trace (X * W)).re ≤ (trace (Y * W)).re := by
  rw [trace_mul_comm X, trace_mul_comm Y]
  exact trace_mul_mono hW h

variable [DecidableEq ι]

lemma pd_inv_mul (hX : X.PosDef) : X⁻¹ * X = 1 :=
  Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX.det_pos.ne')

lemma pd_mul_inv (hX : X.PosDef) : X * X⁻¹ = 1 :=
  Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX.det_pos.ne')

lemma det_mul_re (hX : X.PosSemidef) (Y : Matrix ι ι ℂ) :
    (X * Y).det.re = X.det.re * Y.det.re := by
  rw [det_mul, ← coe_re_of_nonneg hX.det_nonneg, Complex.re_ofReal_mul, Complex.ofReal_re]

lemma det_le_exp_trace (hX : X.PosSemidef) :
    X.det.re ≤ Real.exp ((trace X).re - Fintype.card ι) := by
  rw [hX.1.det_eq_prod_eigenvalues, hX.1.trace_eq_sum_eigenvalues]
  change (∏ i, (hX.1.eigenvalues i : ℂ)).re ≤
    Real.exp ((∑ i, (hX.1.eigenvalues i : ℂ)).re - Fintype.card ι)
  rw [← Complex.ofReal_prod, Complex.ofReal_re, ← Complex.ofReal_sum, Complex.ofReal_re]
  calc
    _ ≤ ∏ i, Real.exp (hX.1.eigenvalues i - 1) := by
      refine Finset.prod_le_prod₀ (fun i _ => hX.eigenvalues_nonneg i) fun i _ => ?_
      simpa using Real.add_one_le_exp (hX.1.eigenvalues i - 1)
    _ = _ := by rw [← Real.exp_sum, Finset.sum_sub_distrib]; simp

lemma det_mul_le_exp_trace (hW : W.PosSemidef) (hX : X.PosSemidef) :
    W.det.re * X.det.re ≤ Real.exp ((trace (W * X)).re - Fintype.card ι) := by
  obtain ⟨C, hC, he⟩ := psd_factor hW
  have h := det_le_exp_trace (hX.conjTranspose_mul_mul_same C)
  rw [hC.1.eq, trace_mul_cycle, he, det_mul, det_mul, mul_right_comm, ← det_mul, he,
    ← det_mul, det_mul_re hW] at h
  exact h

lemma det_tangent (hY : Y.PosDef) (hX : X.PosSemidef) :
    X.det.re ≤ Y.det.re * Real.exp ((trace (Y⁻¹ * X)).re - Fintype.card ι) := by
  have hid := det_mul_re hY.posSemidef Y⁻¹
  rw [pd_mul_inv hY, det_one, Complex.one_re] at hid
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (det_mul_le_exp_trace hY.inv.posSemidef hX) (Complex.le_def.mp hY.posSemidef.det_nonneg).1)
  rw [← mul_assoc, ← hid, one_mul]

lemma det_mono_pd (hY : Y.PosDef) (hX : X.PosSemidef) (h : (Y - X).PosSemidef) :
    X.det.re ≤ Y.det.re := by
  have ht := trace_mul_mono hY.inv.posSemidef h
  rw [pd_inv_mul hY, trace_one, Complex.natCast_re] at ht
  refine (det_tangent hY hX).trans ?_
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht))
    (Complex.le_def.mp hY.posSemidef.det_nonneg).1).trans_eq (mul_one _)

end Proof
