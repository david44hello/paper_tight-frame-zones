# Cryptographic Timestamp Proof — paper_tight-frame-zones (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_tight-frame-zones (v3)`
- **Proof Package Generated:** `2026-12-28 02:50:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2673a1a86501460eaa61ea6ff5395b9b5081fd2639ff05cca991ab7946c6a184`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 02:50:22 UTC** (signed by DigiCert, serial `0xF70933246F9571A4F2A62E721349F05E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-28 02:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Tight_Frame_Zones_v3.pdf` | 447,627 | `b1485095a665bd68a78de9abf1d17d8aff591727f4491ca19d4339f0f98b7c36` |
| `Goel_Tight_Frame_Zones_v3.tex` | 56,142 | `9c52fd21b7f9a0c1ac3557e573864e27c32d9e6e5f0933f547d7b5895fe7f6ab` |
| `Goel_Tight_Frame_Zones_v3_source.zip` | 21,512 | `78d626a9a3c63ea14589274fe491f7775bb58e2f425e49e6b43c5d2ddb3ce4cf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2673a1a86501460eaa61ea6ff5395b9b5081fd2639ff05cca991ab7946c6a184`) at **`2026-12-28 02:50:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Tight_Frame_Zones_v3.pdf.tsr` certifies `Goel_Tight_Frame_Zones_v3.pdf` (SHA-256 `b1485095a665bd68a78de9abf1d17d8aff591727f4491ca19d4339f0f98b7c36`) at **`2026-12-28 02:50:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2673a1a86501460eaa61ea6ff5395b9b5081fd2639ff05cca991ab7946c6a184`) — **Pending Bitcoin confirmation — submitted 2026-12-28 02:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Tight_Frame_Zones_v3.pdf.ots` certifies `Goel_Tight_Frame_Zones_v3.pdf` (SHA-256 `b1485095a665bd68a78de9abf1d17d8aff591727f4491ca19d4339f0f98b7c36`) — **Pending Bitcoin confirmation — submitted 2026-12-28 02:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25703186
- **GitHub:** https://github.com/david44hello/paper_tight-frame-zones/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25703186`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_tight-frame-zones/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_tight-frame-zones`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_tight-frame-zones (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Tight_Frame_Zones_v3.pdf` and `Goel_Tight_Frame_Zones_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
