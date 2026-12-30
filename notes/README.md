# Research notes and proof reviews

The [current real manuscript](../manuscript/finite44.pdf) gives the
dimension-44 construction. The material here covers a related counting
problem, exploratory constructions and reviews of earlier drafts.
The [geometry and proof overview](overview.md) compares the four
constructions and explains the role of the transfer theorem.

## Counting complete bipartite configurations

[Complete bipartite configurations on rational lines in nine-space](bicliques44.pdf)
([TeX source](bicliques44.tex)) counts twenty distinct rational lines
arranged in two ordered lists of ten. Every line on the first list is
perpendicular to every line on the second. The primitive integer
representative of each line has length at most $B$.

The count uses the full ball of rational lines before any congruence
restrictions. It grows as a positive constant times $B^{90}$. The
note describes the eight components of the configuration variety,
proves an explicit error bound and identifies $O(B^8)$ vertices
that account for all but $O(B^{89})$ copies.

Run the [small-height checker](../verification/exact/bicliques44.py)
from the repository root with Python 3.10 or later.

~~~sh
python3 -B verification/exact/bicliques44.py
~~~

At $B=\sqrt{2}$, two independent recursions count labeled copies of
$K_{10,10}$ by the two span dimensions. At $B=2$, the program checks
smaller configurations including $K_{2,2}$.

## Further investigations

The [research index](research/README.md) collects constructions below
dimension 44, coloring bounds and limits on proofs by weighted
independence. It distinguishes the open questions from the proved
bounds and links to the individual calculations and replay commands.

## Mathematical review of the revision

The [version 2 audit](audit/real-v2.md) checks the quantitative argument,
records the corrections made before submission and identifies the
hypotheses in the formal proof at submission. The
[statement index](../verification/Hexagon.md) gives the current proofs
for all fifteen numbered results.

## Lean report for the revision

The [Theorem 1 audit](audit/theorem-one-lean.txt) checks the exact
cardinality, count and Euclidean obstruction for the published sieve.
The [point count report](point-count-lean.txt) records the theorem
statements, their hypotheses and the axiom audit for the new library.
The [verification guide](../verification/README.md) gives the commands
to regenerate it and replay the proofs.

## Historical reviews

The [audit index](audit/README.md) records the checks and priority
search from 26 December 2026. Its [real review](audit/real.md) and
[companion calculation](audit/real-inputs.md) use section and theorem
numbers from the [archived repository PDF of the original real paper](../manuscript/hexagon-v1/finite44.pdf).
This is the version in the [submission commit](https://github.com/sashakolpakov/borsuk-finite/tree/a8cb74dae4ceedfe35a20eb86a3a433ecd490498).
The [publication metadata](audit/finite44-hexagon.json) gives the
[Hexagon v1 record](https://hexagonmath.org/abs/2612.08623v1),
the original revisions and the hashes of the deposited files.

The [quaternionic review](audit/quaternionic.md) and
[matrix review](audit/matrices.md) describe the scope of the formal
arguments. The [saved Lean report](audit/lean.txt) records the
declarations and axiom dependencies checked at the time. See the
[project overview](../README.md) for current verification instructions.
