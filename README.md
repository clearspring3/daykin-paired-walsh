# A paired Walsh bound for the minimum degree of three-wise union families

> **Prior work correction (January 1, 2027).** Our v1.0.0 literature review missed an earlier 13/180 estimate and RosyStorm’s formally verified sharp 1/16 result. [Read the correction and sources](PRIOR_ART.md).

Research draft for mathematical review. Start with [the paper](paper.pdf) and the standalone [Lean proof](Daykin.lean).

For every finite nonempty ground set of size n, if no three members of a family cover it, allowing repetitions, some point occurs in at most

    (2√2 − 11/4) · 2^n

members. This improves the coefficient 63/736 from [Frankl and Wang, Section 4](https://arxiv.org/pdf/2612.09658). The value of this proof is its short paired Walsh argument. Stronger results predate this release.

The argument pairs Walsh coefficients across one coordinate. The indicator of the section avoiding that coordinate has its own vanishing cubic moment. This controls a mixed term in the original spectrum. The theorem is independent of finite search results, numerical optimization and external size bounds.

## Formal replay

The proof imports only Mathlib. Use Lean 4.35.0 and the Mathlib revision in lakefile.toml. With elan, git and network access for the initial dependency setup, run from this directory

    lake update
    lake exe cache get
    lake env bash verify.sh

The local verification used the pinned Lean compiler with an existing Mathlib build at the revision specified in lakefile.toml. A fresh dependency download was not tested. Compare the two axiom reports with lean.log. Both use only propext, Classical.choice and Quot.sound.

The compiled module was also replayed with leanchecker --verbose Daykin using the same toolchain. The replay exited successfully. To repeat, first build with lake build Daykin and then run lake env leanchecker --verbose Daykin.

The statement of Daykin.three_union quantifies over every finite nonempty type and every finite family of its finite subsets. The hypothesis quantifies over A, B and C independently. The conclusion counts the original members containing a point. Daykin.strict_improvement checks the comparison of real constants. The Lean file is the complete proof.

## Supplementary checks

    python3 check_examples.py
    sha256sum --check SHA256SUMS

The standard-library Python program checks 835 eligible increasing families through five points, including empty families, and six threshold examples. It uses exact fractions and a direct Walsh character table. These examples are supplementary to the formal proof. The example output is in examples.log.

To build the paper run pdflatex twice on paper.tex. The source uses mathpazo and microtype.

ClearSpring is the project attribution in this draft. An AI assistant contributed to the argument, code, testing and writing. Independent review is welcome.

## Statement audit

[StatementCheck.lean](StatementCheck.lean) restates the problem on Fin n using an explicit point missed by each triple and a normalized count. It imports the theorem and checks that the theorem implies this independent formulation. This is a check of the translation, not a second proof. See [the audit](AUDIT.md) for scope.

## Licensing

Copyright © 2027 ClearSpring.

- The Lean proofs, Python and shell scripts, and build configuration are available under the [MIT License](LICENSE-MIT.txt).
- The manuscript, including its PDF and LaTeX source, documentation, citation metadata and verification logs are available under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0.txt).

For attribution, credit ClearSpring, cite the work and version, link to the repository and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and indicate any changes.
