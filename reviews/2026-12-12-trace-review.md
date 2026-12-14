# Line-by-line review of the RA-01 proof

1. **Verdict.** Correct: the argument establishes the full RA-01 bound with C = 19; no
   mathematical corrections required.
2. **What was read.** `RA-01.tex`, the written proof that `paper/paper.tex` ports, SHA-256
   `64281a49d46aea5b386ff70f63c1bf46e908d4ebf9d1b5b66e80e2dd60bf4412`, lines 1–183, against the
   catalog entry (README SHA-256 `ada18293…`, catalog revision `a80a92e`) and the manuscript it
   builds on (SHA-256 `ae4d35e2…`). This repository did not exist yet, so the review has no
   revision here.
3. **Who.** An AI reviewer in the session that produced the proof, independent of the agent that
   wrote it. Record, not included in this repository: `reviews/RA-01.txt` of that session, SHA-256
   `f554ffec…`.
4. **What was checked**, by hand, block by block: the scope against the catalog statement; the
   reduction (rank drops by one, exhaustion, positive minors on supported sets); the entropy
   recursion behind the Occupation bound, including `0 < x_j < 1`, the KL grouping and the
   `log 4` increment; both claims of the Conditional mean lemma; the Gaussian sum (a singular
   global covariance allowed, one Gaussian for every set, no independence assumed); the constant
   `exp((3 + 5 log 2) r) ≤ e^{7r}`; the potential, contraction and drift phases, and
   `10r + ⌈9r/ε⌉ ≤ ⌈19r/ε⌉` with truncation at `n`.
5. **What was not checked.** The port in `paper/paper.tex`, including its page-one example and
   figure; optimality of 19 (not claimed); priority. No formal verification.
