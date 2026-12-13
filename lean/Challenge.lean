/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Optimal pivot count for RPCholesky trace approximation (Challenge)

OpenProblemsInNLA, RA-01 (catalog revision `a80a92e7`). For a Hermitian positive-semidefinite
`A ∈ ℂ^{n×n}` the exact-arithmetic RPCholesky residuals are `R₀ = A` and, while `R_t ≠ 0`,
`R_{t+1} = R_t - R_t(:,j) R_t(j,:) / (R_t)_{jj}`, where the pivot `j` is drawn with probability
`(R_t)_{jj} / tr R_t`; a zero residual stays zero. With the eigenvalues ordered
`λ₁(A) ≥ ⋯ ≥ λₙ(A)`, `τ_r(A) = ∑_{j > r} λ_j(A)`.

The catalog asks for one universal constant `C ≥ 1` with `𝔼 tr R_k ≤ (1 + ε) τ_r(A)` at
`k = min n ⌈C r / ε⌉`, for every `n`, every such `A`, every integer `1 ≤ r ≤ n` and every
`0 < ε < 1`. The theorem below answers it with `C = 19`. The expectation over the adaptive pivots
is a finite sum, written below as the recursion `expectedResidualTrace`.

This is the only Lean file a reader has to trust: it imports only Mathlib, defines inline every
term it uses, and leaves exactly one proof hole, for the theorem listed in `comparator.json`.
-/

@[expose] public section

namespace NLA.RA01

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- One exact-arithmetic RPCholesky update at pivot `j`: `R - R(:,j) R(j,:) / R j j`. -/
noncomputable def pivotStep (R : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  R - (R j j)⁻¹ • vecMulVec (fun a => R a j) (fun b => R j b)

open scoped Classical in
/-- `expectedResidualTrace k R` is `𝔼 tr R_k` for RPCholesky started from `R₀ = R`. While the
residual is nonzero, the pivot `j` is drawn with probability `(R_t)_{jj} / tr R_t`; a zero residual
stays zero. -/
noncomputable def expectedResidualTrace : ℕ → Matrix (Fin n) (Fin n) ℂ → ℝ
  | 0, R => (trace R).re
  | k + 1, R =>
      if R = 0 then 0
      else ∑ j, ((R j j).re / (trace R).re) * expectedResidualTrace k (pivotStep R j)

/-- `τ_r(A) = ∑_{j > r} λ_j(A)`, the sum of the eigenvalues after the `r` largest. Mathlib's
`IsHermitian.eigenvalues₀` lists the eigenvalues in decreasing order (`eigenvalues₀_antitone`);
with zero-based indices the eigenvalues after the `r` largest are those with index `j ≥ r`. -/
noncomputable def tailEigenvalueSum (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => r ≤ (j : ℕ)),
    hA.eigenvalues₀ j

/-- **RA-01 with `C = 19`.** For every Hermitian positive-semidefinite `A ∈ ℂ^{n×n}`, every
integer `1 ≤ r ≤ n` and every `0 < ε < 1`, `k = min n ⌈19 r / ε⌉` steps of RPCholesky give
`𝔼 tr R_k ≤ (1 + ε) τ_r(A)`. -/
theorem rpcholesky_universal_pivot_count :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (r : ℕ) (ε : ℝ),
      1 ≤ r → r ≤ n → 0 < ε → ε < 1 →
        expectedResidualTrace (min n ⌈19 * (r : ℝ) / ε⌉₊) A ≤
          (1 + ε) * tailEigenvalueSum A hA.1 r := by
  sorry

end NLA.RA01
