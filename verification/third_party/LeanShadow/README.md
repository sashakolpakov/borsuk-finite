# LeanShadow source subset

This directory contains the 134 Lean files needed by the real cap and
incidence proofs, drawn from [LeanShadow at 19deb3ed](https://github.com/allenibiapina/LeanShadow/tree/19deb3ed555cc8404958c1804f9b29898a918d10).
The authors are Allen Ibiapina, Carlos Gomes, Alan Pio, Samuel Belo and
Ernandes Ferreira. Their [Apache 2.0 license](LICENSE) applies to this code.

The original project targets Lean 4.33.0. The following modules carry
compatibility edits for Lean and mathlib 4.35.0, marked at the top of
each file.

* ConstantMarginalBound
* SignedKernelBound
* IncidenceTwoStep
* OrthogonalHaar
* OrthogonalIncidence
* ZonalKernelCompactness
* OrthogonalStabilizer

These files are built as a local Lean library using the parent project's
Lake configuration. The adapter for dimension nine is in
[FiniteBorsuk/DoubleCap.lean](../../FiniteBorsuk/DoubleCap.lean).
This subset only concerns the **real** sphere.
