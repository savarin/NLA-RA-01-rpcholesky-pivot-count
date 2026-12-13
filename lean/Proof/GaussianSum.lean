/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gaussian sum (paper, Lemma 5.1)

Let `0 ⪯ B ⪯ I_n` with `tr B ≤ 2r`. On any family of `r`-sets `S` with `B_SS ≻ 0`, let `M_S ≻ 0`
satisfy `tr(B_SS⁻¹ M_S) ≤ r`. Then `∑_S ∏_{i ∈ S} (M_S)_ii ≤ (8e²)^r`.

The paper's proof draws one circular complex Gaussian `g` of covariance `B`, shared by all sets,
and changes covariance set by set (KL divergence of complex Gaussians, Jensen), then bounds
`𝔼 e_r(|g_1|², …, |g_n|²)` by `2^r 𝔼 exp(‖g‖²/2) = 2^r det(I - B/2)⁻¹`. Here `M_S` is any matrix
whose `S × S` block is the `M_S` of the paper; entries outside the block play no role. Open in
Lean; Mathlib has no complex Gaussian vectors yet, and the identity `𝔼 ∏ |g_i|² = per B_SS` may be
the easier route.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- **Lemma 5.1 (Gaussian sum).** -/
theorem gaussian_sum {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosSemidef) (hBI : (1 - B).PosSemidef)
    {r : ℕ} (htr : (trace B).re ≤ 2 * r) (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, S.card = r ∧ (principal B S).PosDef)
    (M : Finset (Fin n) → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ S ∈ F, (principal (M S) S).PosDef)
    (hMB : ∀ S ∈ F, (trace ((principal B S)⁻¹ * principal (M S) S)).re ≤ r) :
    ∑ S ∈ F, ∏ i ∈ S, (M S i i).re ≤ (8 * Real.exp 2) ^ r := by
  sorry

end Proof
