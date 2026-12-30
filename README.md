# Free Fermions Are Least Entangled When Region and Fermi Sea Are Balls, up to a Constant Factor

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/LGNTM.BGFFC  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25811118  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25627286  
**Hexagon Math:** https://hexagonmath.org/2612.07838

## Abstract

Can a clever region, or a clever Fermi sea, avoid the entanglement that a ball has in a free Fermi gas? We prove that no choice can, up to a constant factor. Earlier lower bounds treat one shape of the region at a time. For every region in R^d and every set of occupied momenta, measurable and of finite volume, the variance of the number of particles in the region, the entanglement entropy and all Rényi entropies are at least c_d X^{1-1/d} log(2+X). Here X ≥ 1 is the mean number of particles in the region, and c_d > 0 depends only on d. This is the order for two balls. It follows that the number of particles is asymptotically Gaussian whenever its mean tends to infinity. If the Fermi sea is a ball, then every large region has at least 88 percent of the variance of a ball of the same volume for d = 2, and 91 percent for d = 3. On the lattice we prove a lower bound of the same order for all finite regions, with a constant that depends on the Fermi sea, unless the Fermi sea decouples the lattice into chains or layers. If fixed sets with regular boundaries are dilated, two balls have the smallest leading term at the same X. For d ≥ 3 this uses an inequality for projection bodies that Petty conjectured in 1971 and that was proved in 2026.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/tree/main/lean (the 5 unconditional main theorems are checked with lake comparator and nanoda 0.4.32). Theorem 1.1, Corollary 1.4, and Theorem 1.5(a)–(c) are compared in RegistryChallenge.lean and comparator.json and proved unconditionally from Lean's three standard axioms, with no external theorem assumptions, no custom axioms, and no native_decide (Brunn–Minkowski in R^d and the Macbeath–Kemperman torus sumset inequality are proved inside FreeFermionEntanglement/External/ and checked by Lean's kernel; on R^d, V(A, B) and V_dpp(A, b) are defined directly by their Hilbert–Schmidt kernel double integrals, and on Z^d, V(A, B) is defined directly as the trace of the finite matrix T_{A,B} - T_{A,B}^2). In the same library (outside comparator.json), the pointwise scalar entropy inequalities behind eq. (1.2), affine invariance of V(A, B), 1D unit-ball Fourier decay, Lemma 2.1, Lemma 3.1, Proposition 3.2, and eq. (3.3) are proved unconditionally, while Corollaries 1.2 and 1.3, Theorem 1.6, and the Section 7 two-ball upper bound for d >= 2 are proved in conditional form (no custom axioms) from the following hypotheses (not formalized in Lean): ContinuumSpectralData, HKPVParticleLaw, BerryEsseenBound6, SharpDomainData (stating the properties of mu_A and K_A without tying mu_A to the boundary of A in Lean), MinkowskiMixedVolumeBound, PettyProjectionBound, WidomAsymptoticData, unit-sphere surface-measure hypotheses, and UnitBallFourierDecay d (unconditional for d = 1), together with two conditional non-vacuity witnesses. For Theorem 1.6 in dimension two, Lean assumes the projection bound; the paper's own proof identifies the projection body of K with K - K rotated through a right angle and then applies Brunn-Minkowski to obtain at least four times the area of K. Version 3 keeps the same theorem, corollary, lemma, and proposition numbers and equations (1.1)–(1.5) and (3.1)–(3.3) as version 2, with the proof of Theorem 1.5(b) completed in Appendix A, Theorem 1.6 proved in Appendix B, and the numerical constants for discs and squares moved from Section 1.6 to Section 8. Not formalized: Theorem 1.7 and its proof in Appendix C, Remarks 3.3 and 6.1, the Section 1.5 sentence on sets of finite perimeter, Figures 1–3, Table 1, and Section 8 (Conjecture 8.1, Open Questions 8.2–8.5, and the numerical constants for discs and squares); eq. (1.1) and the Corollary 1.4 variance as operator-trace identities on L^2(R^d), eq. (1.3) as a boundary integral over ∂A × ∂B, and eq. (1.4) as a theorem; the trace-entropy inequalities (1.2) for 0 < X < 1 and on Z^d; the lattice central limit theorem remark after Corollary 1.3 and the Section 7 remark on the entropy order of two balls; the counterexamples, sharpness remarks, and equality characterization for d >= 3 in Sections 1.1, 1.4, and 1.5; and the proof of UnitBallFourierDecay d for d >= 2.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000238&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_free-fermion-entanglement-two-balls/

## Contents

- `paper/free_fermion_entanglement_v3.pdf`: the paper (v3, 18 pages).
- `paper/free_fermion_entanglement_v3.tex`: its LaTeX source.
- `paper/figures/fig1_variance_floor.pdf, paper/figures/fig2_sharp_constant.pdf, paper/figures/fig3_almost_periods.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 11:00:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981549** (`2026-12-25 11:52:22 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 16:00:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981574** (`2026-12-25 16:39:42 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:30:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982368** (`2026-12-30 22:36:42 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
