# Dominating and unbounded families in the computable Cichoń diagram

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/cofinal-schnorr-tests/tree/277d63b4f1db13d69af586ab32e952b0e3c228d4)

[Paper page](https://ghoulrabbit.github.io/cofinal-schnorr-tests/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Which Muchnik reductions in Cichoń’s diagram for computable families reverse? McDonald, Question 5.2

Exactly the arrows within one level reverse. In increasing order the levels are (1) Add(N), (2) Cov(N), (3) B, Non(M), Non(MC), Add(M), Add(MC), and (4) D, Non(N), Cov(M), Cov(MC), Cof(M), Cof(MC), Cof(N). N denotes Schnorr null sets. M and MC denote Baire and Cantor meagre sets. Each row of a solution is computable individually. Null additivity is Medvedev equivalent to families escaping eventual capture by any one computable trace. One such family has a join that is not even weakly Schnorr engulfing. A cover of the computable points by individually computable null codes can have hyperimmune-free degree. The two meagre covering and two meagre additivity reversals are proved at the Muchnik level.

[McDonald, Figure 8 and Question 5.2](https://arxiv.org/pdf/2607.17512#page=44) · [Brendle, Brooke-Taylor, Ng and Nies, Theorem 3](https://www.cs.auckland.ac.nz/~nies/papersnew/BrendleBrookeNgNies_Cichon_recursion_theory.pdf) · [Monin and Nies, Section V](https://doi.org/10.1109/LICS.2015.60)

## McDonald 问题 5.2 中，Cichoń 图上可计算族之间的哪些 Muchnik 归约可以反转？

十四个问题恰好分成严格有序的四层。按从弱到强的顺序，四层分别由 Schnorr 零集的可加性、零集的覆盖性、无界函数族、支配函数族代表。原图中两端同层的箭头恰好可以反转。逐行可计算与整列统一可计算的差别贯穿证明。初版给出两组一致归约，第二版补齐全图的 Muchnik 分类及各层间的严格分离。

## Formal verification

The Lean files verify clopen measure and entry estimates, scheduling and prediction from finite packets of holes, the marker dichotomy, trace bounds, and a positive closed set refinement under explicit hypotheses. The full degree classification, computability and choice arguments are proved in the paper.

Lean 4.19.0 rebuilt all 22 modules in an empty object directory. The verification record reports the axiom dependencies of 82 declarations. [Main file](lean/ClockMain.lean) · [Scope and reproduction](lean/README.md)

## Citation

Zirun Nie. Dominating and unbounded families in the computable Cichoń diagram. Preprint, version 2, 2026-12-12. https://ghoulrabbit.github.io/cofinal-schnorr-tests/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/cofinal-schnorr-tests/tree/277d63b4f1db13d69af586ab32e952b0e3c228d4).
