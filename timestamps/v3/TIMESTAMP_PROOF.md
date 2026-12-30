# Cryptographic Timestamp Proof — paper_free-fermion-entanglement-two-balls (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_free-fermion-entanglement-two-balls (v3)`
- **Proof Package Generated:** `2026-12-30 22:30:14 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `bb68a3d3bb1fbb3a5e7bcce18b24f56c340ed274117ee2761903a726df768c7d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 22:30:08 UTC** (signed by DigiCert, serial `0x8D26054ED8DE1C72B8E9FA33D7A40909`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 22:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `free_fermion_entanglement_v3.pdf` | 1,341,225 | `3f8ae13676fdddc30a9bdf55a28e3ad2266e58a093e22372273328d78de428a5` |
| `free_fermion_entanglement_v3.tex` | 72,651 | `13bee2b4810d3d244c01592ae14149f9859f5eacfe09dc23661513ab21c7b48a` |
| `free_fermion_entanglement_v3_source.zip` | 2,088,267 | `2275e0259187378a3b63e2df23b9e19a80be5f63990004f27ebb4fceb52a5ae9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `bb68a3d3bb1fbb3a5e7bcce18b24f56c340ed274117ee2761903a726df768c7d`) at **`2026-12-30 22:30:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `free_fermion_entanglement_v3.pdf.tsr` certifies `free_fermion_entanglement_v3.pdf` (SHA-256 `3f8ae13676fdddc30a9bdf55a28e3ad2266e58a093e22372273328d78de428a5`) at **`2026-12-30 22:30:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `bb68a3d3bb1fbb3a5e7bcce18b24f56c340ed274117ee2761903a726df768c7d`) — **Pending Bitcoin confirmation — submitted 2026-12-30 22:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `free_fermion_entanglement_v3.pdf.ots` certifies `free_fermion_entanglement_v3.pdf` (SHA-256 `3f8ae13676fdddc30a9bdf55a28e3ad2266e58a093e22372273328d78de428a5`) — **Pending Bitcoin confirmation — submitted 2026-12-30 22:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25811118
- **GitHub:** https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25811118`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_free-fermion-entanglement-two-balls`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error timed out>))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `free_fermion_entanglement_v3.pdf` and `free_fermion_entanglement_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
