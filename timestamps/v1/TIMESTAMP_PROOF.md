# Cryptographic Timestamp Proof — paper_free-fermion-entanglement-two-balls (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_free-fermion-entanglement-two-balls (v1)`
- **Proof Package Generated:** `2026-12-25 11:00:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2fe771532bc6ccdf93ee7310e53b4a31e4dbe7e943100132854b81a906135fbe`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 11:00:20 UTC** (signed by DigiCert, serial `0xE17A33AA93FE8CCA2EB019DFE55352ED`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 11:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `free_fermion_entanglement_v1.pdf` | 431,017 | `8ff745fb7b1681b4476e248495ccc1f1473154e394fb58ddce9092da08bce96a` |
| `free_fermion_entanglement_v1.tex` | 44,987 | `c5fbae6db99395fff4d81f9d80f8647d396522a533db2751a431232f0633a070` |
| `free_fermion_entanglement_v1_source.zip` | 15,584 | `0abbd10e0a879397759183cb2032246fe85a8dde57c226574638c6226e116a95` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2fe771532bc6ccdf93ee7310e53b4a31e4dbe7e943100132854b81a906135fbe`) at **`2026-12-25 11:00:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `free_fermion_entanglement_v1.pdf.tsr` certifies `free_fermion_entanglement_v1.pdf` (SHA-256 `8ff745fb7b1681b4476e248495ccc1f1473154e394fb58ddce9092da08bce96a`) at **`2026-12-25 11:00:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2fe771532bc6ccdf93ee7310e53b4a31e4dbe7e943100132854b81a906135fbe`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `free_fermion_entanglement_v1.pdf.ots` certifies `free_fermion_entanglement_v1.pdf` (SHA-256 `8ff745fb7b1681b4476e248495ccc1f1473154e394fb58ddce9092da08bce96a`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25627287
- **GitHub:** https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25627287`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_free-fermion-entanglement-two-balls`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_free-fermion-entanglement-two-balls (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `free_fermion_entanglement_v1.pdf` and `free_fermion_entanglement_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
