# Cryptographic Timestamp Proof — paper_hard-sphere-landau-lifshitz-fluctuations (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hard-sphere-landau-lifshitz-fluctuations (v5)`
- **Proof Package Generated:** `2026-12-27 14:30:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3961ac6b088a82ee257c7dbab80fa5d453778c0e6327ad6787f6343a13e784a4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 14:30:34 UTC** (signed by DigiCert, serial `0x8E64ABDB02D03543FE86C51FBE7C7751`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 14:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `hard_sphere_landau_lifshitz_fluctuations_v5.pdf` | 2,005,429 | `6bfab4be2075a64b62825c1a4f9c7600802ee1d741a228fdb6f6a56344fed56f` |
| `hard_sphere_landau_lifshitz_fluctuations_v5.tex` | 145,662 | `9c4a8a0b6071fa2b068db8c897b71b8008e2f06daf5fbbe5a3995dfa5beb71a1` |
| `hard_sphere_landau_lifshitz_fluctuations_v5_source.zip` | 1,854,303 | `62ae7b5c30c5f3b7fdea3b17bee6940f0272f9b324fc5d366613880585da85db` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3961ac6b088a82ee257c7dbab80fa5d453778c0e6327ad6787f6343a13e784a4`) at **`2026-12-27 14:30:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hard_sphere_landau_lifshitz_fluctuations_v5.pdf.tsr` certifies `hard_sphere_landau_lifshitz_fluctuations_v5.pdf` (SHA-256 `6bfab4be2075a64b62825c1a4f9c7600802ee1d741a228fdb6f6a56344fed56f`) at **`2026-12-27 14:30:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3961ac6b088a82ee257c7dbab80fa5d453778c0e6327ad6787f6343a13e784a4`) — **Pending Bitcoin confirmation — submitted 2026-12-27 14:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hard_sphere_landau_lifshitz_fluctuations_v5.pdf.ots` certifies `hard_sphere_landau_lifshitz_fluctuations_v5.pdf` (SHA-256 `6bfab4be2075a64b62825c1a4f9c7600802ee1d741a228fdb6f6a56344fed56f`) — **Pending Bitcoin confirmation — submitted 2026-12-27 14:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25688829
- **GitHub:** https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25688829`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_hard-sphere-landau-lifshitz-fluctuations (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hard_sphere_landau_lifshitz_fluctuations_v5.pdf` and `hard_sphere_landau_lifshitz_fluctuations_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
