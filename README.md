# Two Balls Minimize Free-Fermion Entanglement Across Every Region and Fermi Sea, up to a Constant Factor

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/LGNTM.BGFFC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25627287  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25627286

## Abstract

Let A and B be measurable sets in R^d with finite volume, and let T be the operator that restricts a function to A, then its Fourier transform to B, and then the function to A again. Its trace is X = (2π)^{-d} |A| |B|. We prove Tr(T - T^2) ≥ c_d X^{1-1/d} log(2+X) (for X ≥ 1) for all such sets, without any condition on their boundaries. For two balls the order is the right one. For free fermions in R^d this means: for every region A and every Fermi sea B with a mean number X ≥ 1 of particles in A, the variance of the number of particles in A and the entanglement entropy (as well as every Rényi entropy S_α, 0 < α < ∞) of A are at least of the order that they have for two balls with the same X, up to a constant factor depending only on d (and on α). It follows that the number of particles is asymptotically Gaussian for every sequence of regions with X → ∞. On the lattice Z^d we prove the lower bound c_B |A|^{1-1/d} log(2+|A|) for all finite regions A, if the Fermi sea B is fixed and is invariant under only finitely many translations (whereas over all lattice pairs (A, B), the universal lower bound is of order log(2+X), which is sharp). For cubes this was known. For fixed sets in R^d with piecewise smooth boundaries we find the sharp constant: the leading term of the entropy in Widom's formula is smallest for two balls. This is a consequence of the lower bound for the volume of projection bodies that Petty conjectured in 1971 and that was proved for d ≥ 3 in 2026. The proof of the first bound takes two pages. It uses the inequality of Brunn and Minkowski for the sets of the almost-periods of A and B.

## Contents

- `paper/free_fermion_entanglement_v1.pdf`: the paper (v1, 11 pages).
- `paper/free_fermion_entanglement_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 11:00:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981549** (`2026-12-25 11:52:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
