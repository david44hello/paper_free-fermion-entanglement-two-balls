# Third-party code

This folder vendors two Apache-2.0 Lean 4 developments under `FreeFermionEntanglement/External/`, used internally as proof building blocks. The challenge file `RegistryChallenge.lean` imports Mathlib only and does not import `FreeFermionEntanglement.External`.

## 1. Brunn–Minkowski inequality in $\mathbb{R}^d$

- **Files:** `FreeFermionEntanglement/External/AmbientBasic.lean`, `FreeFermionEntanglement/External/BrunnMinkowski.lean`, `FreeFermionEntanglement/External/BrunnMinkowski/Core.lean`, and the six files in `FreeFermionEntanglement/External/PrekopaLeindler/`.
- **Upstream repository:** <https://github.com/mathschaeffner/EllipticRegularityLean>
- **License:** Apache License, Version 2.0 (see [LICENSE](LICENSE))
- **Modifications:** Module and import paths rewritten for `FreeFermionEntanglement.External` and updated to the Lean 4.35.0 module header format (`module`, `public import`, `@[expose] public section`). Each modified file carries a top notice line.

## 2. Macbeath–Kemperman torus sumset inequality

- **File:** `FreeFermionEntanglement/External/TorusSumset.lean`
- **Upstream repository:** <https://github.com/google-deepmind/formal-papers> (`PaperLib/MeasureTheory/Group/TorusSumset.lean`)
- **License:** Apache License, Version 2.0 (see [LICENSE](LICENSE))
- **Modifications:** Adapted into `FreeFermionEntanglement.External` with Lean 4.35.0 module headers (`module`, `public import`, `@[expose] public section`). The file carries a top notice line.
