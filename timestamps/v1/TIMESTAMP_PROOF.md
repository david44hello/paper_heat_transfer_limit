# Cryptographic Timestamp Proof — paper_heat_transfer_limit (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_heat_transfer_limit (v1)`
- **Proof Package Generated:** `2026-12-24 15:55:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `11a29f2d936a436d622404c6f98ef49c95cea72f9f7722f58885ba9f3e33a382`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 15:55:18 UTC** (signed by DigiCert, serial `0x9E56A830214C5060F57A1C082C30F9D9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 15:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `heat_transfer_limit_v1.pdf` | 555,550 | `ee209902d05ddb5ead9b86d7e67a0e80287ca01cf61f546f9bc1af5ffad50eac` |
| `heat_transfer_limit_v1.tex` | 106,823 | `416624b51cfa2fe26578f2d76143b655051a04970ccd00eb247b3a87aa87629f` |
| `heat_transfer_limit_v1_source.zip` | 57,412 | `3a60e836d7b84cc97f1c5cb124fafc9d52c8d2847486e0a4bf5e7b24854f5101` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `11a29f2d936a436d622404c6f98ef49c95cea72f9f7722f58885ba9f3e33a382`) at **`2026-12-24 15:55:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `heat_transfer_limit_v1.pdf.tsr` certifies `heat_transfer_limit_v1.pdf` (SHA-256 `ee209902d05ddb5ead9b86d7e67a0e80287ca01cf61f546f9bc1af5ffad50eac`) at **`2026-12-24 15:55:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `11a29f2d936a436d622404c6f98ef49c95cea72f9f7722f58885ba9f3e33a382`) — **Pending Bitcoin confirmation — submitted 2026-12-24 15:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `heat_transfer_limit_v1.pdf.ots` certifies `heat_transfer_limit_v1.pdf` (SHA-256 `ee209902d05ddb5ead9b86d7e67a0e80287ca01cf61f546f9bc1af5ffad50eac`) — **Pending Bitcoin confirmation — submitted 2026-12-24 15:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25605708
- **GitHub:** https://github.com/david44hello/paper_heat_transfer_limit/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25605708`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_heat_transfer_limit/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_heat_transfer_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_heat_transfer_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `heat_transfer_limit_v1.pdf` and `heat_transfer_limit_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
