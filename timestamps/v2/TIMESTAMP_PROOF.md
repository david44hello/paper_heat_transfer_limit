# Cryptographic Timestamp Proof — paper_heat_transfer_limit (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_heat_transfer_limit (v2)`
- **Proof Package Generated:** `2026-12-25 12:35:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d55b4efd60a5ab3a7886707033f7be9ac3e3dc5de3bf5030bf49f200775dedeb`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 12:35:22 UTC** (signed by DigiCert, serial `0x5AF5749462D15CB301C8CFC516CC7FB4`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 12:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `heat_transfer_limit_v2.pdf` | 577,961 | `5bfe2028f9ef004cc374a91ffcd838046efc334e79dac0490f7875b6912799ae` |
| `heat_transfer_limit_v2.tex` | 107,163 | `baa1c4f59e6eb07c7f03be1f171bd05045c899366c0cdad9088ede6c1f71d5be` |
| `heat_transfer_limit_v2_source.zip` | 57,484 | `0e13e0d6ca82f14d9b63b69f4e5010d1f2f821c7d3f5b59fdb7823cc40db39a7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d55b4efd60a5ab3a7886707033f7be9ac3e3dc5de3bf5030bf49f200775dedeb`) at **`2026-12-25 12:35:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `heat_transfer_limit_v2.pdf.tsr` certifies `heat_transfer_limit_v2.pdf` (SHA-256 `5bfe2028f9ef004cc374a91ffcd838046efc334e79dac0490f7875b6912799ae`) at **`2026-12-25 12:35:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d55b4efd60a5ab3a7886707033f7be9ac3e3dc5de3bf5030bf49f200775dedeb`) — **Pending Bitcoin confirmation — submitted 2026-12-25 12:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `heat_transfer_limit_v2.pdf.ots` certifies `heat_transfer_limit_v2.pdf` (SHA-256 `5bfe2028f9ef004cc374a91ffcd838046efc334e79dac0490f7875b6912799ae`) — **Pending Bitcoin confirmation — submitted 2026-12-25 12:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25628954
- **GitHub:** https://github.com/david44hello/paper_heat_transfer_limit/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25628954`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_heat_transfer_limit/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_heat_transfer_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_heat_transfer_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `heat_transfer_limit_v2.pdf` and `heat_transfer_limit_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
