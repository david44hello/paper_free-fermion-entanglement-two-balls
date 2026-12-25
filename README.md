# Two Balls Minimize Free-Fermion Entanglement Across Every Region and Fermi Sea, up to a Constant Factor

Lean 4 proofs of the main theorems and corollaries of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25627286](https://doi.org/10.5281/zenodo.25627286)). Theorem 1.1, Corollary 1.4, and Theorem 1.5(a)–(c) are proved unconditionally from Lean's three standard axioms, with no external results assumed (on $`\mathbb{R}^d`$, $`\mathcal{V}(A, B)`$ and $`\mathcal{V}_{\mathrm{dpp}}(A, b)`$ are defined directly by their Hilbert–Schmidt kernel integral formulas). Corollaries 1.2 and 1.3, Theorem 1.6, and the Section 7 two-ball upper bound are proved in the same library from named published results and abstract hypothesis interfaces.

For measurable sets $`A, B \subset \mathbb{R}^d`$ of finite positive volume, let $`T = P_A Q_B P_A`$ be the Fourier concentration operator with trace $`X = (2\pi)^{-d} |A| |B|`$ and variance $`\mathcal{V}(A, B) = \mathrm{Tr}(T - T^2)`$. The paper proves that $`\mathcal{V}(A, B) \ge c_d X^{1 - 1/d} \log(2 + X)`$ for $`X \ge 1`$ without any regularity assumption on the boundaries (matching the upper bound $`\mathcal{V}(B_A, B_B) \le C_d X^{1 - 1/d} \log(2 + X)`$ for two balls of the same volume product $`X \ge 1`$ up to a dimension-dependent constant factor), together with the analogous lower bounds for translation-invariant determinantal point processes and on the integer lattice $`\mathbb{Z}^d`$, and the sharp Widom leading constant for piecewise-smooth domains in $`d \ge 2`$.

What is in this repository:

- [`lean`](lean/README.md): the Lean 4 proofs. The page there says what is proved, what is assumed and what is not in Lean.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
