# Independent audit of the RA-01 proof

1. **Verdict.** Correct as checked: complete, with the scope matching the catalog question
   exactly.
2. **What was read.** `RA-01.tex`, the written proof that `paper/paper.tex` ports, SHA-256
   `64281a49d46aea5b386ff70f63c1bf46e908d4ebf9d1b5b66e80e2dd60bf4412`, before this repository
   existed.
3. **Who.** An AI subagent (Claude) started with no prior context, which took no part in writing
   the proof; it read the earlier line-by-line review only after forming its own view, and found
   no disagreement. Record: `review-nla-ra01-mi30-20261212.txt`, SHA-256 `7847c781…`.
4. **What was checked.** By hand: each link of the chain, the Occupation bound, both claims of
   the Conditional mean lemma, the Gaussian sum (through
   `log 𝔼_P F ≥ 𝔼_Q log F − D_KL(Q‖P)`, summed by linearity with no correlation between sets
   assumed), and the drift, contraction and final count. Numerically: every pivot order
   enumerated exactly for 160 random real and complex positive-semidefinite matrices (`n ≤ 6`,
   `r ≤ 4`); every inequality held, and one apparent violation was rounding error that vanished
   in 60-digit arithmetic. Two steps are terse but valid: `e_{r+j}/e_r ≤ τ^j/j!` uses an
   injection of tail indices, and `𝔼 log Exp(1) = −γ ≥ −1` is used without comment.
5. **What was not checked.** The port in `paper/paper.tex`, including its page-one example and
   figure; novelty. The numerical scripts were not kept. No formal verification.
