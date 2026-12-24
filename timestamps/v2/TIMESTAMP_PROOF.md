# Cryptographic Timestamp Proof — paper_tight-frame-zones (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_tight-frame-zones (v2)`
- **Proof Package Generated:** `2026-12-24 03:48:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f86ff6d5c6480cddeed6f0ba804eae9b28623c0980f24329b666519a82fcf539`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:48:10 UTC** (signed by DigiCert, serial `0x971D1A019579C2D9573A382279FF68`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:48 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Tight_Frame_Zones_v2.pdf` | 445,222 | `ac4026a84bc8265ceeaf3d10465bf30c3359d70539d34c57d5df52d296163f6f` |
| `Goel_Tight_Frame_Zones_v2.tex` | 54,140 | `a433b698079739edeb2e83ffe812341cd20e62c565eea43222324fa77ccb01f6` |
| `Goel_Tight_Frame_Zones_v2_source.zip` | 20,917 | `976a39a139ecfb817bbdffce18a9f98df73416df605d00781ff3f3b432f85536` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f86ff6d5c6480cddeed6f0ba804eae9b28623c0980f24329b666519a82fcf539`) at **`2026-12-24 03:48:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Tight_Frame_Zones_v2.pdf.tsr` certifies `Goel_Tight_Frame_Zones_v2.pdf` (SHA-256 `ac4026a84bc8265ceeaf3d10465bf30c3359d70539d34c57d5df52d296163f6f`) at **`2026-12-24 03:48:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f86ff6d5c6480cddeed6f0ba804eae9b28623c0980f24329b666519a82fcf539`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:48 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Tight_Frame_Zones_v2.pdf.ots` certifies `Goel_Tight_Frame_Zones_v2.pdf` (SHA-256 `ac4026a84bc8265ceeaf3d10465bf30c3359d70539d34c57d5df52d296163f6f`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:48 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25587213
- **GitHub:** https://github.com/david44hello/paper_tight-frame-zones/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25587213`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_tight-frame-zones/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_tight-frame-zones`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_tight-frame-zones (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Tight_Frame_Zones_v2.pdf` and `Goel_Tight_Frame_Zones_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
