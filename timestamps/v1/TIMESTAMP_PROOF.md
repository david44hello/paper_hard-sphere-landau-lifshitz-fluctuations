# Cryptographic Timestamp Proof — paper_hard-sphere-landau-lifshitz-fluctuations (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hard-sphere-landau-lifshitz-fluctuations (v1)`
- **Proof Package Generated:** `2026-12-20 05:33:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6fb128aa6d3d0e3eb891d64afcd80c12eb6bf2f61a1f246bffdedc13c8cbcebe`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 05:33:09 UTC** (signed by DigiCert, serial `0x32882497013F6AD5A39AACE30DC24637`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 05:33 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 395 | `c9cf33047010f74a7501b2885be1fbc055ec4512ab7d95dd34b36b0637c57a73` |
| `hard_sphere_landau_lifshitz_fluctuations_v1.pdf` | 536,429 | `1637e5672674f179ea16c7f3d165712eecd98f367873d155f87e1fbcf99aa281` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6fb128aa6d3d0e3eb891d64afcd80c12eb6bf2f61a1f246bffdedc13c8cbcebe`) at **`2026-12-20 05:33:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hard_sphere_landau_lifshitz_fluctuations_v1.pdf.tsr` certifies `hard_sphere_landau_lifshitz_fluctuations_v1.pdf` (SHA-256 `1637e5672674f179ea16c7f3d165712eecd98f367873d155f87e1fbcf99aa281`) at **`2026-12-20 05:33:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6fb128aa6d3d0e3eb891d64afcd80c12eb6bf2f61a1f246bffdedc13c8cbcebe`) — **Pending Bitcoin confirmation — submitted 2026-12-20 05:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hard_sphere_landau_lifshitz_fluctuations_v1.pdf.ots` certifies `hard_sphere_landau_lifshitz_fluctuations_v1.pdf` (SHA-256 `1637e5672674f179ea16c7f3d165712eecd98f367873d155f87e1fbcf99aa281`) — **Pending Bitcoin confirmation — submitted 2026-12-20 05:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v1
- **Wayback Machine** (`https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_hard-sphere-landau-lifshitz-fluctuations (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hard_sphere_landau_lifshitz_fluctuations_v1.pdf` and `hard_sphere_landau_lifshitz_fluctuations_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
