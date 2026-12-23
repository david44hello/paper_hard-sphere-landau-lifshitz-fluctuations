# Cryptographic Timestamp Proof — paper_hard-sphere-landau-lifshitz-fluctuations (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hard-sphere-landau-lifshitz-fluctuations (v4)`
- **Proof Package Generated:** `2026-12-23 21:03:53 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `650528e102416310c88e58dfadf008911ed25dae3d7884974d41b7c0a8772585`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 21:03:51 UTC** (signed by DigiCert, serial `0x79B8948B5C693A8ABB04151C7197E67D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 21:03 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `hard_sphere_landau_lifshitz_fluctuations_v4.pdf` | 2,010,014 | `49e367edf7dd42bff5862974eb697ca3868bbb9f4e60af9551be7ab14099ab8a` |
| `hard_sphere_landau_lifshitz_fluctuations_v4.tex` | 144,981 | `7328f5c01831386dd48356e1804cd635d95993151f7160b6fb197bb595f2dee7` |
| `hard_sphere_landau_lifshitz_fluctuations_v4_source.zip` | 1,854,354 | `c1673091701725e415e54faecdbafd04837c74ed77432de81285c3c3203768d5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `650528e102416310c88e58dfadf008911ed25dae3d7884974d41b7c0a8772585`) at **`2026-12-23 21:03:51 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hard_sphere_landau_lifshitz_fluctuations_v4.pdf.tsr` certifies `hard_sphere_landau_lifshitz_fluctuations_v4.pdf` (SHA-256 `49e367edf7dd42bff5862974eb697ca3868bbb9f4e60af9551be7ab14099ab8a`) at **`2026-12-23 21:03:51 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `650528e102416310c88e58dfadf008911ed25dae3d7884974d41b7c0a8772585`) — **Pending Bitcoin confirmation — submitted 2026-12-23 21:03 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hard_sphere_landau_lifshitz_fluctuations_v4.pdf.ots` certifies `hard_sphere_landau_lifshitz_fluctuations_v4.pdf` (SHA-256 `49e367edf7dd42bff5862974eb697ca3868bbb9f4e60af9551be7ab14099ab8a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 21:03 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25580606
- **GitHub:** https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25580606`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_hard-sphere-landau-lifshitz-fluctuations (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hard_sphere_landau_lifshitz_fluctuations_v4.pdf` and `hard_sphere_landau_lifshitz_fluctuations_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
