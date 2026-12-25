# Cryptographic Timestamp Proof — paper_free-fermion-entanglement-two-balls (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_free-fermion-entanglement-two-balls (v2)`
- **Proof Package Generated:** `2026-12-25 16:00:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ba7e22f1bc8e414e4d17ba28de8e28698c64912e031823afa7f5394ca4a39e50`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 16:00:21 UTC** (signed by DigiCert, serial `0x37D82C6DE2B1C3A55B89C83A936138AA`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 16:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `free_fermion_entanglement_v2.pdf` | 434,962 | `3604a3afd0fdc0b9332ebcfbafee7a732709455da0aacb8dcf051445627f899c` |
| `free_fermion_entanglement_v2.tex` | 45,450 | `9f90947450d2232749eb1f61a96e35b97c67ed0838add30a24043b35714e48ef` |
| `free_fermion_entanglement_v2_source.zip` | 15,669 | `44defd7beb035b62ac7dc54f7e091fcb2c6ebcb70862fed29e9480ef85cbae40` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ba7e22f1bc8e414e4d17ba28de8e28698c64912e031823afa7f5394ca4a39e50`) at **`2026-12-25 16:00:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `free_fermion_entanglement_v2.pdf.tsr` certifies `free_fermion_entanglement_v2.pdf` (SHA-256 `3604a3afd0fdc0b9332ebcfbafee7a732709455da0aacb8dcf051445627f899c`) at **`2026-12-25 16:00:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ba7e22f1bc8e414e4d17ba28de8e28698c64912e031823afa7f5394ca4a39e50`) — **Pending Bitcoin confirmation — submitted 2026-12-25 16:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `free_fermion_entanglement_v2.pdf.ots` certifies `free_fermion_entanglement_v2.pdf` (SHA-256 `3604a3afd0fdc0b9332ebcfbafee7a732709455da0aacb8dcf051445627f899c`) — **Pending Bitcoin confirmation — submitted 2026-12-25 16:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25634064
- **GitHub:** https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25634064`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_free-fermion-entanglement-two-balls/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_free-fermion-entanglement-two-balls`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_free-fermion-entanglement-two-balls (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `free_fermion_entanglement_v2.pdf` and `free_fermion_entanglement_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
