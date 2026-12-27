# Two Balls Minimize Free-Fermion Entanglement Across Every Region and Fermi Sea, up to a Constant Factor

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/LGNTM.BGFFC  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25634064  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25627286

## Abstract

Let A and B be measurable sets in R^d with finite volume, and let T be the operator that restricts a function to A, then its Fourier transform to B, and then the function to A again. Its trace is X = (2π)^{-d} |A| |B|. We prove Tr(T - T^2) ≥ c_d X^{1-1/d} log(2+X) (for X ≥ 1) for all such sets, without any condition on their boundaries. For two balls the order is the right one. For free fermions in R^d this means: for every region A and every Fermi sea B with a mean number X ≥ 1 of particles in A, the variance of the number of particles in A and the entanglement entropy (as well as every Rényi entropy S_α, 0 < α < ∞) of A are at least of the order that they have for two balls with the same X, up to a constant factor depending only on d (and on α). It follows that the number of particles is asymptotically Gaussian for every sequence of regions with X → ∞. On the lattice Z^d we prove the lower bound c_B |A|^{1-1/d} log(2+|A|) for all finite regions A, if the Fermi sea B is fixed and is invariant under only finitely many translations (whereas over all lattice pairs (A, B), the universal lower bound is of order log(2+X), which is sharp). For cubes this was known. For fixed sets in R^d with piecewise smooth boundaries we find the sharp constant: the leading term of the entropy in Widom's formula is smallest for two balls. This is a consequence of the lower bound for the volume of projection bodies that Petty conjectured in 1971 and that was proved for d ≥ 3 in 2026. The proof of the first bound takes two pages. It uses the inequality of Brunn and Minkowski for the sets of the almost-periods of A and B.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/tree/main/lean (the 5 unconditional main theorems are checked with lake comparator and nanoda 0.4.32). Theorem 1.1, Corollary 1.4, and Theorem 1.5(a)–(c) are compared in RegistryChallenge.lean and comparator.json and proved unconditionally from Lean's three standard axioms, with no external theorem assumptions, no custom axioms, and no native_decide (Brunn–Minkowski in R^d and the Macbeath–Kemperman torus sumset inequality are proved inside FreeFermionEntanglement/External/ and checked by Lean's kernel; on R^d, V(A, B) and V_dpp(A, b) are defined directly by their Hilbert–Schmidt kernel double integrals, and on Z^d, V(A, B) is defined directly as the trace of the finite matrix T_{A,B} - T_{A,B}^2). In the same library (outside comparator.json), the pointwise scalar entropy inequalities behind eq. (1.2), affine invariance of V(A, B), 1D unit-ball Fourier decay, Lemma 2.1, Lemma 3.1, Proposition 3.2, and eq. (3.3) are proved unconditionally, while Corollaries 1.2 and 1.3, Theorem 1.6, and the Section 7 two-ball upper bound for d >= 2 are proved in conditional form (no custom axioms) from the following hypotheses (not formalized in Lean): ContinuumSpectralData, HKPVParticleLaw, BerryEsseenBound6, SharpDomainData (stating the properties of mu_A and K_A without tying mu_A to the boundary of A in Lean), MinkowskiMixedVolumeBound, PettyProjectionBound, WidomAsymptoticData, unit-sphere surface-measure hypotheses, and UnitBallFourierDecay d (unconditional for d = 1), together with two conditional non-vacuity witnesses. For Theorem 1.6 in dimension two, Lean assumes the projection bound. The paper’s own proof identifies the projection body of `K` with `K − K` rotated through a right angle and then applies Brunn–Minkowski to obtain at least four times the area of `K`. Not formalized: eq. (1.1) and the Corollary 1.4 variance as operator-trace identities on L^2(R^d), eq. (1.3) as a boundary integral over ∂A × ∂B, and eq. (1.4) as a theorem; the trace-entropy inequalities (1.2) for 0 < X < 1 and on Z^d; the lattice central limit theorem remark after Corollary 1.3 and the Section 7 remark on the entropy order of two balls; the counterexamples, sharpness remarks, equality characterization for d >= 3, and numerical subleading constants in Sections 1.1, 1.4, 1.5, and 1.6; and the proof of UnitBallFourierDecay d for d >= 2.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000238&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_free-fermion-entanglement-two-balls/

## Contents

- `paper/free_fermion_entanglement_v2.pdf`: the paper (v2, 11 pages).
- `paper/free_fermion_entanglement_v2.tex`: its LaTeX source.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
