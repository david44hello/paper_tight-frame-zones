# Equal-width tight-frame cases and spectral bounds for the spherical zone–inradius conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/SFTWS.VPNOA  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25703186  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25128820  
**Hexagon Math:** https://hexagonmath.org/2612.01417

## Abstract

The spherical zone–inradius conjecture asks whether the widths of equatorial bands and the inradii of all uncovered components together amount to at least a half-turn. We prove the conjecture at every common width when the poles form a tight frame of rank at least nine and their number is at most five quarters of their rank. For any fixed multiple below the golden ratio, the conclusion holds in sufficiently high rank whenever the number of poles is at most that multiple of the rank. We start with a signed sum of maximum norm and construct centers for sign patterns obtained by reversing one sign. For unequal widths we give lower bounds when the number of poles exceeds their rank by one, two or three.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_tight-frame-zones/tree/main/lean (checked with lake comparator using nanoda 0.4.32). All 14 checked statements (Theorem 1.1 with Corollary 2.1, Theorem 2.2, Theorem 3.1 in three parts, Proposition 3.2, Lemma 4.1 and Proposition 4.2 in two parts each, Theorem 5.1, Lemma 6.1 and Theorem 6.2) are proved unconditionally using only Lean's three standard axioms.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000281&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_tight-frame-zones/

## Contents

- `paper/Goel_Tight_Frame_Zones_v3.pdf`: the paper (v3, 15 pages).
- `paper/Goel_Tight_Frame_Zones_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_tight-frame-zones/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_tight-frame-zones/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:48:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_tight-frame-zones/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_tight-frame-zones/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 02:50:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981930** (`2026-12-28 03:14:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
