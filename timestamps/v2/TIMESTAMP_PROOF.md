# Cryptographic Timestamp Proof — paper_weight-monodromy-classical-flag-varieties (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_weight-monodromy-classical-flag-varieties (v2)`
- **Proof Package Generated:** `2026-12-23 11:39:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0a557c1d26721af219cb3504bceab4691c05f9270be2a5e8b1d4d8fece0949b0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:39:24 UTC** (signed by DigiCert, serial `0xAC2257344A3B8BC7943204693BFBE297`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:39 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `weight_monodromy_classical_flag_varieties_v2_frozen.pdf` | 688,754 | `5dfdf3c56f88aebf217461fdba498ba97cfa5bdcd838d75f120aad7ff199a5ac` |
| `weight_monodromy_classical_flag_varieties_v2.tex` | 108,216 | `ef094d3d844885bb0ccf30fb7989a9482694b203b05093b34ee8ac5ed05d5de7` |
| `weight_monodromy_classical_flag_varieties_v2_source.zip` | 30,699 | `72c9063661ed804e2003656ddc32b403477ba941d28a9071b64e488c6e7cac18` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0a557c1d26721af219cb3504bceab4691c05f9270be2a5e8b1d4d8fece0949b0`) at **`2026-12-23 11:39:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `weight_monodromy_classical_flag_varieties_v2_frozen.pdf.tsr` certifies `weight_monodromy_classical_flag_varieties_v2_frozen.pdf` (SHA-256 `5dfdf3c56f88aebf217461fdba498ba97cfa5bdcd838d75f120aad7ff199a5ac`) at **`2026-12-23 11:39:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0a557c1d26721af219cb3504bceab4691c05f9270be2a5e8b1d4d8fece0949b0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `weight_monodromy_classical_flag_varieties_v2_frozen.pdf.ots` certifies `weight_monodromy_classical_flag_varieties_v2_frozen.pdf` (SHA-256 `5dfdf3c56f88aebf217461fdba498ba97cfa5bdcd838d75f120aad7ff199a5ac`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25563473
- **GitHub:** https://github.com/david44hello/paper_weight-monodromy-classical-flag-varieties/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25563473`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_weight-monodromy-classical-flag-varieties/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_weight-monodromy-classical-flag-varieties`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `weight_monodromy_classical_flag_varieties_v2_frozen.pdf` and `weight_monodromy_classical_flag_varieties_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
