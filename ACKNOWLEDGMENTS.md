# Acknowledgments & Contributors

## Authorship

The mathematical ontology, discrete-first critique of continuous-first axioms,
side-by-side Brouwerian obstruction vs. discrete resolution framing (`1/(2 d b^2)`
measurement floor, discrete polynomial cut resolution, norm-1 Pell contraction
without equilibrium on Wave-Trap `(30, 33, 110)` and `2`), and 8-gate zero-axiom /
zero-transitive-`NatOps` verification standard formalized in this repository were
authored and directed by **Jonathon Pearson** (`MosesDSI`).

## Contributors

- **Jonathon Pearson (`MosesDSI`)** — Author & Principal Investigator: conceptual
  foundations, mathematical framework, discrete-first constraints, and verification
  requirements.
- **Google Gemini (via Antigravity)** — Formalization Contributor: Lean 4 (`v4.33.1`,
  zero-Mathlib, zero-axiom, zero-transitive-`NatOps`) proof engineering across
  `Core.lean`, `QRat.lean`, `OrderedSetoidField.lean`, `QExt.lean`,
  `BrouwerianObstructions.lean`, and `DiscreteResolution.lean`, plus the hardened
  8-gate clean-room audit harness (`AuditContinuum.lean`, `AuditClosure.lean`,
  `RefereeCheck.lean`, `STATEMENT_AUDIT.md`, `VERIFICATION_RECORD.txt`, CI).

## Verification Scope

No claim relies on trust in an AI or in prose. Every one of the `1,132` target
constants and `1,267` transitive-closure constants is checked directly by the Lean 4
`v4.33.1` kernel (`--trust=0`) with empty axiom footprint (`[]`) and zero transitive
`NatOps`, reproducible from scratch via `./verify_all.sh`, `.\verify_all.ps1`, or
`lake env lean --trust=0 RefereeCheck.lean`.
