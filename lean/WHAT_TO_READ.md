# What to read

## The short way

1. `FreeFermionEntanglement/Paper/Statements.lean` holds all 14 headline statements of the paper (Theorems 1.1, 1.5, and 1.6, Corollaries 1.2, 1.3, and 1.4, the pointwise scalar entropy bounds behind equation (1.2), affine invariance, and the Section 7 two-ball upper bound). `RegistryChallenge.lean` states the five unconditional theorems compared by the registry (`theorem_1_1`, `corollary_1_4`, `theorem_1_5_a`, `theorem_1_5_b`, `theorem_1_5_c`) together with all definitions they use, in one self-contained file.
2. `FreeFermionEntanglement/Defs/Basic.lean` holds all definitions used by the library statements, plus the named published-result hypothesis interfaces used by Corollaries 1.2 and 1.3, Theorem 1.6, and the Section 7 two-ball upper bound.
3. `CLAIM_MAP.tsv` lists each result of the paper, its Lean declaration name, its scope class (`PROVED` or `NOT FORMALIZED`), whether it is compared by `comparator.json`, and any differences in formulation.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The objects

| Paper | Lean |
| --- | --- |
| $\mathbb{R}^d$ with Euclidean inner product and Lebesgue measure | `Rd d := EuclideanSpace ℝ (Fin d)` |
| $\mathbb{Z}^d$ and torus $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$ | `Zd d := Fin d → ℤ` and `Td d := UnitAddTorus (Fin d)` (rescaled by $(2\pi)^{-1}$ so $\mathrm{vol}(\mathbb{T}^d) = 1$) |
| $X = (2\pi)^{-d} \mathrm{vol}(A)\,\mathrm{vol}(B)$ on $\mathbb{R}^d$ | `X_cont A B` |
| $\phi_E(h) = \mathrm{vol}(E \setminus (E + h))$ and $S_E(\varepsilon) = \{h : \phi_E(h) \le \varepsilon\}$ | `phi_cont`, `S_cont` on $\mathbb{R}^d$; `phi_lat`, `S_lat` on $\mathbb{Z}^d$; `phi_torus`, `S_torus` on $\mathbb{T}^d$ |
| $\widehat{\mathbf{1}_B}(h) = \int_B e^{-i p \cdot h}\,dp$ and $\widehat{f}(h)$ | `hatInd_cont B h`, `hatFn_cont f h` on $\mathbb{R}^d$; `hatInd_torus B h` on $\mathbb{T}^d$ |
| $\mathcal{V}(A, B) = \mathrm{Tr}(T - T^2) = \lVert(1 - P_A) Q_B P_A\rVert_{\mathrm{HS}}^2$ | `V_cont A B` on $\mathbb{R}^d$ (explicit Hilbert–Schmidt double integral); `V_lat A B` on $\mathbb{Z}^d$ (trace of finite matrix $T_A - T_A^2$) |
| $X = (2\pi)^{-d} \mathrm{vol}(A) \int b$ and $\mathrm{Tr}(T - T^2)$ for a DPP symbol $0 \le b \le 1$ | `X_dpp A b`, `TrT2_dpp A b`, `V_dpp A b` |
| $X = (2\pi)^{-d} \mathrm{card}(A) \min(\mathrm{vol}(B), (2\pi)^d - \mathrm{vol}(B))$ on the lattice | `X_lat A B := A.card * min (volume.real B) (1 - volume.real B)` |
| Stabilizer $G = \{p \in \mathbb{T}^d : \phi_B(p) = 0\}$ and boundary bonds $\partial A$ | `stabilizer_torus B`, `boundaryEdges A` |
| Rényi entropies $h_\alpha(t)$, $h_\infty(t)$, $\mathsf{S}_\alpha$, $\mathsf{S}_\infty$ | `renyiH`, `renyiHInf`, `S_alpha_ennreal`, `S_inf_ennreal` |
| Boundary integral $J(A, B)$ and projection body $\Pi K$ | `J_measures`, `supportFun`, `projSupportFun`, `projBody` |

**Torus normalization.** On $\mathbb{T}^d$, Mathlib's `UnitAddTorus (Fin d)` has period $1$ and Haar probability measure $\mathrm{volume}(\mathbb{T}^d) = 1$, corresponding to the paper's $(\mathbb{R}/2\pi\mathbb{Z})^d$ rescaled by $(2\pi)^{-1}$. Under this identification, `volume.real B` equals $(2\pi)^{-d} |B|$, `hatInd_torus B h` equals $(2\pi)^{-d} \widehat{\mathbf{1}_B}(h)$, and `X_lat A B` and `V_lat A B` agree identically with the paper's definitions.

**Default values.** In Lean, a Bochner integral of a non-integrable function returns `0`, and `volume.real s` returns `0` when `volume s = ⊤`. In all continuum statements (`theorem_1_1`, `corollary_1_2`, `corollary_1_3`, `corollary_1_4`, `affine_invariance_V`, `balls_upper_bound`), the sets $A, B$ are explicitly assumed measurable with finite positive volume, and in `corollary_1_4` the symbol $b$ is explicitly assumed measurable, integrable, and bounded in $[0, 1]$, so every integral in `hatInd_cont`, `hatFn_cont`, `V_cont`, `X_dpp`, and `TrT2_dpp` is proved well-defined and finite in the library (`ContinuumFourier.lean`, `DPP.lean`). On the lattice, $A$ is a `Finset` and $B \subset \mathbb{T}^d$ is measurable inside a probability space, so `hatInd_torus` and the finite matrix trace `V_lat` are always well-defined without junk values. In `corollary_1_3`, the supremum over $x \in \mathbb{R}$ is bounded above by $6 / \sqrt{\mathcal{V}(A, B)}$ both pointwise and via `sSup`.

**Operator definition of $\mathcal{V}$.** Rather than constructing unbounded-domain trace-class operators on $L^2(\mathbb{R}^d)$, `V_cont A B` is defined directly by the Hilbert–Schmidt kernel formula $(2\pi)^{-2d} \int_A \int_{A^c} |\widehat{\mathbf{1}_B}(y - x)|^2\,dx\,dy$ (the identity $\|(1 - P_A) Q_B P_A\|_{\mathrm{HS}}^2$ from Section 3 of the paper), and `V_dpp A b` by $X_{\mathrm{dpp}} - (2\pi)^{-2d} \int_A \int_A |\widehat{b}(y - x)|^2\,dx\,dy$. On $\mathbb{Z}^d$, `V_lat A B` is defined directly as $\mathrm{Re}\,\mathrm{Tr}(T_{A, B} - T_{A, B}^2)$ for the finite $|A| \times |A|$ matrix `T_lat A B`.

## What is assumed

None of the five theorems compared by `comparator.json` (`theorem_1_1`, `corollary_1_4`, `theorem_1_5_a`, `theorem_1_5_b`, `theorem_1_5_c`) assumes any external result.

The additional library theorems outside `comparator.json` (`corollary_1_2`, `corollary_1_3`, `theorem_1_6_*`, `balls_upper_bound`) take published literature results as explicit Lean hypotheses (zero custom axioms; the mass and projection-integral hypotheses on $\sigma$ are written directly in `theorem_1_6_ball_equality`). The compared theorems assume no step of the paper. Some short steps are not proved in Lean: on $\mathbb{R}^d$, $X = \mathrm{Tr}\,T$ and the kernel formulas for $\mathrm{Tr}(T - T^2)$ (both for $P_A Q_B P_A$ and for $P_A b(-i\nabla) P_A$) are taken as definitions, and $\sum \lambda_k(1 - \lambda_k) = \mathcal{V}$ and the existence of $K_A$ for the surface measure of $A$ are part of the hypotheses of the conditional library statements.

| Name in Lean | Result | Source | Used in |
| --- | --- | --- | --- |
| `ContinuumSpectralData A B` | Trace-class spectral decomposition of $T_{A, B} = P_A Q_B P_A$: eigenvalues $\lambda_k \in [0, 1]$ with $\sum \lambda_k = X$ and $\sum \lambda_k(1 - \lambda_k) = \mathcal{V}(A, B)$ | Standard Hilbert–Schmidt / trace-class spectral theory | `corollary_1_2`, `corollary_1_3` |
| `HKPVParticleLaw lam F_N` | Particle count $\mathcal{N}_A$ has the law of $\sum_k \xi_k$ with independent $\mathrm{Bernoulli}(\lambda_k)$ | J. B. Hough, M. Krishnapur, Y. Peres, B. Virág, Probab. Surv. 3 (2006), Theorem 7 | `corollary_1_3` |
| `BerryEsseenBound6` | Berry–Esseen inequality for finite sums of independent centered real random variables with explicit constant $6$ | W. Feller, Vol. II (1971), Section XVI.5 | `corollary_1_3` |
| `SharpDomainData d A` | Outward unit normal surface measure $\mu_A$ on $S^{d-1}$ and Minkowski existence body $K_A$ satisfying $d\,\mathrm{vol}(K_A) = \int h_{K_A}\,d\mu_A$ and Wulff's inequality | R. Schneider, Convex Bodies (2014), §8.2; F. Maggi, Sets of Finite Perimeter (2012), Ch. 20 | `theorem_1_6_J_bound`, `theorem_1_6_widom` |
| `MinkowskiMixedVolumeBound` | Minkowski mixed-volume inequality $\int h_{\Pi K_B}\,d\mu_A \ge d\,\mathrm{vol}(K_A)^{1 - 1/d}\,\mathrm{vol}(\Pi K_B)^{1/d}$ | R. Schneider, Convex Bodies (2014), §7.2 | `theorem_1_6_J_bound`, `theorem_1_6_widom` |
| `PettyProjectionBound` | Petty's projection-volume inequality $\mathrm{vol}(\Pi K) \ge \omega_{d-1}^d \omega_d^{2-d} \mathrm{vol}(K)^{d-1}$ | In dimension two Lean assumes the bound that the paper derives by rotating the difference body through a right angle and applying Brunn–Minkowski; Chen–Feng–Li–Xi–Xu (2026, $d = 3$); [openai/math](https://github.com/openai/math) (2026, $d \ge 4$) | `theorem_1_6_J_bound`, `theorem_1_6_widom` |
| `WidomAsymptoticData` | Widom–Sobolev–Leschke–Spitzer asymptotics (eq. (1.4)) for $\mathcal{V}(tA, B)$ and $\mathsf{S}_\alpha(tA, B)$ as $t \to \infty$ | A. V. Sobolev (2013, 2015); H. Leschke, A. V. Sobolev, W. Spitzer (2014) | `theorem_1_6_widom` |
| `UnitBallFourierDecay d` | Decay bound $\lvert\widehat{\mathbf{1}_{B(0, 1)}}(h)\rvert^2 \le C (\max(1, \lVert h\rVert))^{-(d+1)}$ (proved unconditionally for $d = 1$ in `unitBallFourierDecay_one`) | Classical Bessel-function asymptotics | `balls_upper_bound` |

`FreeFermionEntanglement/Witnesses.lean` proves two conditional non-vacuity witnesses: `exists_continuumSpectralData_unit_X` shows `ContinuumSpectralData A B` is nonempty whenever $X = 1$ and $0 < \mathcal{V}(A, B) < 1$, and `sharpDomainData_unitBall_witness` shows that the unit ball satisfies `SharpDomainData`, `MinkowskiMixedVolumeBound`, and `PettyProjectionBound` with equality given a finite sphere measure $\sigma$ with mass $d\omega_d$ and $\int \lvert u \cdot v\rvert\,d\sigma(v) = 2\omega_{d-1}$ (no witness is proved for the other inputs).

## Proof architecture and checks

- `FreeFermionEntanglement/External/`: vendored Apache-2.0 proofs of the Brunn–Minkowski inequality in $\mathbb{R}^d$ (via Prékopa–Leindler) and the Macbeath–Kemperman torus sumset inequality (see [THIRD_PARTY.md](THIRD_PARTY.md)).
- `FreeFermionEntanglement/Proofs/LogScale.lean`: shared Section 4 dyadic min-sum bound and AM–GM telescoping ratio bound.
- `FreeFermionEntanglement/Proofs/ContinuumFourier.lean` and `Theorem11.lean`: Sections 2–4 on $\mathbb{R}^d$, proving Lemma 2.1, Plancherel, Lemma 3.1, Proposition 3.2, eq. (3.3), and Theorem 1.1.
- `FreeFermionEntanglement/Proofs/DPP.lean`: Section 5 layer-cake Tonelli proof of Corollary 1.4 directly via $\mathbb{R}_{\ge 0}^\infty$ integrals without needing $L^2$ convexity abstractions.
- `FreeFermionEntanglement/Proofs/EntropyAndCLT.lean`: pointwise scalar entropy inequalities behind eq. (1.2) and Corollaries 1.2 and 1.3.
- `FreeFermionEntanglement/Proofs/LatticeCore.lean` and `LatticeFixedSea.lean`: compact Macbeath inequality on $\mathbb{T}^d$, lattice Lemma 2.1, Lemma 3.1, Proposition 3.2, Theorem 1.5(a), and Section 6 Smith normal form / parallelotope thickening proofs of Theorem 1.5(b) and (c).
- `FreeFermionEntanglement/Proofs/SharpConstant.lean` and `BallsUpper.lean`: Theorem 1.6 and Section 7 affine invariance and two-ball upper bound.

**Verification checks:**
- `Lean 4` (`lake build` and `./scripts/check.sh`): builds the full library and verifies via `scripts/audit.py` that every mapped declaration in `CLAIM_MAP.tsv` depends only on Lean's three standard axioms.
- `Comparator` (`lake comparator`): builds `RegistryChallenge` and `RegistrySolution` inside a sandbox, checks that the five compared declarations match definitionally and use only the three standard axioms, and invokes `nanoda`.
- `nanoda`: independent external Lean type checker run alongside `Comparator` on the exported proof terms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
