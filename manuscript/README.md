# Manuscripts

The [real paper](finite44.pdf) is version 3. Page 20 describes the Lean
proofs of all fifteen numbered results and links to the
[statement index](../verification/Hexagon.md). The mathematical results
are unchanged from [Hexagon v2](https://hexagonmath.org/abs/2612.08623v2).
The [version 3 audit](../notes/audit/real-v3.md) records the comparison.
See the [v1 archive](hexagon-v1/published.pdf) for the original paper.
The rational point count on page one applies to the 46-part construction
with real lines. The
[52-part construction](quaternionic.pdf) uses quaternionic lines.

## Reading the revision

| Section | TeX file | Content |
| --- | --- | --- |
| 1 | [finite44.tex](finite44.tex) | Projector variety, configuration equations, ordered count and Boolean quotient |
| 2–6 | [transfer.tex](transfer.tex) | Transfer from spherical measure to finite sets of rational lines, and the original existence argument |
| 7 | [height.tex](height.tex) | Height sieve, sixteen truncations, local incidence estimate |
| 8 | [bipartite.tex](bipartite.tex) | Components and count of the complete bipartite incidence variety. The [companion note](../notes/bicliques44.pdf) gives the error term. |
| 9 | [selection.tex](selection.tex) | Counting exceptional samples, the decimal estimate and deterministic selection |
| 10 | [weighted.tex](weighted.tex) | Lower bound on the number of lines needed for a weighted independence proof |
| 11 | [consequences.tex](consequences.tex) | Coloring of rational lines and asymptotic bounds |
| A | [cap-proof.tex](cap-proof.tex) | The projective cap inequality and its equality case, shared with the quaternionic paper |

Appendix A bounds the measure of a family of lines with no perpendicular
pair. In real dimension nine this bound is $1-177/(128\sqrt2)<1/45$.
Section 7 applies it sphere by sphere to bound the volume of centers
that have no perpendicular partner of the same norm.

See the [Lean results](../verification/README.md) and
[exact computations](../verification/exact/README.md) for the scope
of the checks. The other papers have separate entry points.

| Paper | Source | PDF |
| --- | --- | --- |
| Quaternionic projectors | [quaternionic.tex](quaternionic.tex) | [PDF](quaternionic.pdf) |
| Complex projectors | [complex.tex](complex.tex) | [PDF](complex.pdf) |
| Matrix pairings | [matrices.tex](matrices.tex) | [PDF](matrices.pdf) |

## Building the papers

Run from the repository root with Python 3 and pdfLaTeX. The first command
rebuilds the real paper. The second builds all four papers. Each runs
pdfLaTeX twice in a temporary directory and copies the resulting PDFs here.

~~~sh
python3 -B manuscript/build.py
python3 -B manuscript/build.py --all
~~~

For a single-file TeX version of the current real paper, expand the
local inputs into a new file outside the repository. To compile it,
run pdfLaTeX twice on that file.

~~~sh
python3 -B manuscript/build.py --single > /tmp/finite44.tex
~~~

## Version 3

Hexagon received version 3 on 30 December 2026. The
[submission record](../notes/audit/finite44-hexagon-v3.json) identifies
the [manuscript commit](https://github.com/sashakolpakov/borsuk-finite/tree/c6ef4d6818143b56e278fed6573f9519badf2f9a)
and the [proof commit](https://github.com/sashakolpakov/borsuk-finite/tree/0f9ddc1810f541b562eb2f837feb0f710895ee4f/verification).
Use the export command above at the manuscript commit to reproduce the
deposited source.

## Version 2

The [publication record](../notes/audit/finite44-hexagon-v2.json) gives the
source hash for version 2, the manuscript commit and the revision checked
in Lean. To reproduce the submitted file, run the export command above
from the [audited commit](https://github.com/sashakolpakov/borsuk-finite/tree/14b524eaf12e9bfb4d539065ed2f247c4314c754).

## Hexagon v1 archive

The [published PDF](hexagon-v1/published.pdf) and
[single-file source](hexagon-v1/published.tex) are the deposited files
for [2612.08623v1](https://hexagonmath.org/abs/2612.08623v1).
The [original entry point](hexagon-v1/finite44.tex),
[original appendix](hexagon-v1/cap-proof.tex) and
[repository PDF](hexagon-v1/finite44.pdf) preserve the files from the
[submission commit](https://github.com/sashakolpakov/borsuk-finite/tree/a8cb74dae4ceedfe35a20eb86a3a433ecd490498).
The two PDFs have different publication metadata.

The following command verifies the deposited files against the
[recorded SHA-256 hashes](../notes/audit/finite44-hexagon.json).
It also checks that expanding the archived split source reproduces
the deposited TeX byte for byte.

~~~sh
python3 -B manuscript/build.py --check-archive
~~~
