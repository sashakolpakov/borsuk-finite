# Mathematical review and priority search

These are AI-assisted checks of the three drafts as of 26 December 2026.
They have not undergone independent human peer review. Each note records
specific attempts to find errors, citations, and the scope of the formal proofs.

| Claim | Closest prior result located | Question on which the claimed advance depends |
| --- | --- | --- |
| [Real lines](real.md), $b_{\rm fin}(44)\ge46$ and a rational-line transfer for all $n\ge7$ | [Ibiapina et al.](https://arxiv.org/abs/2610.27523) prove the real measurable cap bound. [Davies](https://arxiv.org/abs/2610.12301) treats Euclidean distance graphs. | Can one realize the measurable independence ratio with finite sets of rational lines while retaining exact orthogonality? |
| [Quaternionic lines](quaternionic.md), $b_{\rm fin}(44)\ge52$ | [Glazyrin, pp. 1–2](https://arxiv.org/pdf/2612.36563#page=1) already obtains 52 in dimension 44 for unrestricted sets. [Nowicki and Eve, Corollary 12](https://doi.org/10.5281/zenodo.25199613) supply the projective cap inequality. | Does transfer of four simultaneous bilinear zeros work all the way down to quaternionic order five? |
| [Matrix pairings](matrices.md), $\log b_{\rm fin}(d)\ge d^{1/2+\delta}$ eventually for some $\delta>0$ | [Korsky](https://hexagonmath.org/pdf/2612.05775v1) gives this growth for compact sets. [Akhiiarov et al.](https://arxiv.org/abs/2610.39460v3) give finite constructions on the square-root scale. | Can one transfer the weighted Gaussian obstruction to a finite sample with exact matrix pairings? The paper also relies on Korsky's Lemma 3.1. |

For a fixed dimension the strongest of the two proposed bounds here is 52.
The reason to retain the real argument is the separate rational-line theorem
and its lower analytic complexity. The lowest-dimensional *finite*
benchmark located in this search was
[Grinsztajn's construction in dimension 63](https://github.com/maaxgrin/borsuk-63-counterexample).
Dimension 44 would improve that benchmark. No explicit 44-dimensional point
list or feasible bound on its size is provided.

## Public repository check

The inventory below includes file and directory names. Where the GitHub
recursive tree response was truncated, the search descended into subtrees.
It also covered the top-level README, CONTENTS and history files where
present. The case-insensitive terms included Borsuk, Witsenhausen,
quaternionic, double cap and orthogonality graph.

| Public snapshot | Tree entries | Finding |
| --- | ---: | --- |
| [openai/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2) | 259,105 | [Entry 156](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/156.md) gives a compact example in dimension nine. Its finite case analysis is internal to the proof. |
| [anthropics/formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) | 7,587 | No matching finite Borsuk result in the inventory or README. |

To repeat the name scan in a clone, replace the revision below with the
appropriate full commit ID from the table links.

~~~sh
git ls-tree -r -t --name-only "$revision" > paths.txt
wc -l paths.txt
grep -Ei 'borsuk|witsenhausen|quaternionic|double.?cap|orthogonality.graph' paths.txt
~~~

These checks do not cover every text and PDF in those trees or any private
work. The three detailed notes also cover arXiv, Hexagon and other indexed
sources. No earlier public proof of the three proposed **finite** results was
located. That finding is provisional, especially given the dates of the closest
preprints. It establishes neither correctness nor priority.
