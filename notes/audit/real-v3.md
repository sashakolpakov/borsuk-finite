# Dimension 44, version 3

Version 3 records the formalization completed after the publication of
[version 2](https://hexagonmath.org/abs/2612.08623v2). The
[statement index](../../verification/Hexagon.md) connects all fifteen
numbered results to Lean declarations. The
[version 2 review](real-v2.md) and [proof notes](real-v2-lean.md) cover
the mathematics and the differences between the arguments.

## What changed

The date and abstract on page 1 and the verification and version notes
on page 20 have changed. The link to the proof of Theorem 2 on page 3
now points to the same proof revision as the verification section.
The source comparison with the [deposited version 2 TeX](https://hexagonmath.org/src/2612.08623v2)
found no other changes. In particular, all fifteen numbered statement
blocks and the mathematical proofs are byte-for-byte unchanged.

## Proof revision

The [clean build](https://github.com/sashakolpakov/borsuk-finite/actions/runs/52849196880)
of [0f9ddc1](https://github.com/sashakolpakov/borsuk-finite/tree/0f9ddc1810f541b562eb2f837feb0f710895ee4f/verification)
passed with Lean 4.35.0. The [Theorem 1 check](theorem-one-lean.txt)
records the exact statements for the published sieve and the Euclidean
obstruction. Only `propext`, `Classical.choice` and `Quot.sound` occur
in their axiom dependencies. Lean checks formal statements, and the
formal proofs sometimes use different arguments from the text.

## Source and PDF

The [export command](../../manuscript/README.md#building-the-papers)
produced a 94,145-byte file with SHA-256
`05af13a0fae8053324170ee01bb856ba3b44804148dedd28b6a88fa6c690b4b9`.
The modular and single-file sources compiled without warnings. Across
23 pages the extracted text, rendered pages at 120 dpi and destinations
of all 130 links agreed.

## Hexagon submission

The [submission record](finite44-hexagon-v3.json) identifies the
[manuscript revision](https://github.com/sashakolpakov/borsuk-finite/tree/c6ef4d6818143b56e278fed6573f9519badf2f9a).
Hexagon received `2612.08623v3` on 30 December 2026. The source check
returned no warnings. The final TeX pass had no warnings, and the
server preview matched the repository PDF in text, rendering at 120 dpi
and link destinations. The revision preserves the authorship,
human-understanding and license declarations from version 2.
