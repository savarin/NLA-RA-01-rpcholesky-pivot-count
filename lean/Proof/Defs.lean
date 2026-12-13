/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Shared definitions

The three definitions of the statement, repeated from `Challenge.lean` (the RPCholesky update, the
expected residual trace `𝔼 tr R_k`, the eigenvalue tail `τ_r`), and the expectation `𝔼 f(R_k)` of
any function of the residual, which the proofs of the paper's Section 6 will need.

Then the two laws on `r`-sets that Proposition 1.3 compares: the pivot law `μ(S)` (the probability
that the first `|S|` pivots are the elements of `S`, in some order) and volume sampling
`ν(S) = det A_SS / e_r(A)`.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- One exact-arithmetic RPCholesky update at pivot `j`: `R - R(:,j) R(j,:) / R j j`. The same
definition as in `Challenge.lean`. -/
noncomputable def pivotStep (R : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  R - (R j j)⁻¹ • vecMulVec (fun a => R a j) (fun b => R j b)

open scoped Classical in
/-- `expectedResidualTrace k R` is `𝔼 tr R_k` for RPCholesky started from `R₀ = R`. While the
residual is nonzero, the pivot `j` is drawn with probability `(R_t)_{jj} / tr R_t`; a zero residual
stays zero. The same definition as in `Challenge.lean`. -/
noncomputable def expectedResidualTrace : ℕ → Matrix (Fin n) (Fin n) ℂ → ℝ
  | 0, R => (trace R).re
  | k + 1, R =>
      if R = 0 then 0
      else ∑ j, ((R j j).re / (trace R).re) * expectedResidualTrace k (pivotStep R j)

/-- `τ_r(A) = ∑_{j > r} λ_j(A)`, the sum of the eigenvalues after the `r` largest. Mathlib's
`IsHermitian.eigenvalues₀` lists the eigenvalues in decreasing order (`eigenvalues₀_antitone`);
with zero-based indices the eigenvalues after the `r` largest are those with index `j ≥ r`. The
same definition as in `Challenge.lean`. -/
noncomputable def tailEigenvalueSum (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => r ≤ (j : ℕ)),
    hA.eigenvalues₀ j

open scoped Classical in
/-- `expectation f k R` is `𝔼 f(R_k)` for RPCholesky started from `R₀ = R`. -/
noncomputable def expectation (f : Matrix (Fin n) (Fin n) ℂ → ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℂ → ℝ
  | 0, R => f R
  | k + 1, R =>
      if R = 0 then f 0
      else ∑ j, ((R j j).re / (trace R).re) * expectation f k (pivotStep R j)

/-! ### The two laws on pivot sets (paper, Sections 1 and 3) -/

/-- The principal submatrix `X_SS`, indexed by the elements of `S`. -/
def principal (X : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) : Matrix S S ℂ :=
  X.submatrix (↑) (↑)

/-- The paper's `Z` (Section 3). `orderWeight d R J` sums, over all orders `(i₁, …, i_d)` of the
labels in `J`, the probability that RPCholesky started at `R` pivots on `i₁, …, i_d` in this order:
the product of the weights `(R_t)_{i_t i_t} / tr R_t` along the path. It is used with `d = |J|`, and
satisfies the paper's recursion `Z = ∑_{i ∈ J} Γ_ii Z_i`, with `Z = 1` on the empty path. -/
noncomputable def orderWeight : ℕ → Matrix (Fin n) (Fin n) ℂ → Finset (Fin n) → ℝ
  | 0, _, _ => 1
  | d + 1, R, J =>
      ∑ i ∈ J, ((R i i).re / (trace R).re) * orderWeight d (pivotStep R i) (J.erase i)

/-- The pivot law `μ(S)`: the probability that the first `|S|` pivots of RPCholesky started at `A`
are the elements of `S`, in some order. It is `Z` at the root of the tree of orders of `S`. -/
noncomputable def pivotLaw (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) : ℝ :=
  orderWeight S.card A S

/-- `e_r(A)`: the elementary symmetric polynomial of degree `r` in the eigenvalues of `A`. -/
noncomputable def esymmEigenvalues (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (r : ℕ) :
    ℝ :=
  ∑ T ∈ Finset.univ.powersetCard r, ∏ j ∈ T, hA.eigenvalues j

/-- Volume sampling `ν(S) = det A_SS / e_r(A)`, with `r = |S|`. -/
noncomputable def volumeLaw (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Finset (Fin n)) : ℝ :=
  (det (principal A S)).re / esymmEigenvalues A hA S.card

end Proof
