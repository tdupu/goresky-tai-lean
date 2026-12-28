# Goresky–Tai formalization

Lean 4 formalization of the results in *Clifford–Bianchi quotients as real loci, and Goresky–Tai*. The main entry point is [`Summary.lean`](Summary.lean), which identifies the Lean declarations for Theorem 1.1, Proposition 1.2, and Theorems 1.3–1.4 and records differences from the manuscript.

## Verification status

The project has a recorded successful full build from 23 December 2026. Its final combined theorem is **conditional on five literature results** represented by `sorry` in `BlackBox/`. Lean checks the deductions from those assumptions; it does not prove the five results. Other headline results, including Proposition 1.2 and the Goresky–Tai comparison, do not reach these boxes in the recorded axiom census.

| Box | Assumed result | Literature source |
| --- | --- | --- |
| B1 | Finiteness of nonabelian H¹ of arithmetic groups | Borel–Serre (1964), Proposition 3.8(ii) |
| B2 | Finiteness of adelic class numbers | Borel (1963), Theorem 5.1 |
| B3′ | Existence of canonical models of Shimura varieties | Milne (1983), Theorem 7.2 |
| P4b′ | Functoriality of canonical models | Deligne (1971), Corollary 5.4 |
| B4′ | Complex conjugation on a real canonical model | Milne (1983), Theorem 7.3 |

Each box file states its precise Lean type, source, and any difference between the cited result and the encoded assumption. The Milne 1983 Theorems 7.2 and 7.3 and Milne–Shih Remark 3.3(a) source pinpoints remain flagged for human checking; their citation details should not be treated as independently verified here.

The formalization also has known differences from the manuscript. In particular, the real-analytic inverse at the quotient level, a Riemannian metric interpretation of the hyperbolic isometries, and one span equality in Theorem 1.4 are not formalized. See the table in [`Summary.lean`](Summary.lean) for the precise scope of each result.

## Build

The project pins Lean `v4.38.0-rc2`, Tau Ceti `59c6e4584d9d4582b7963d3556b436844110024f`, and its Mathlib dependency in [`lake-manifest.json`](lake-manifest.json).

```sh
lake build
```

The first build downloads the pinned dependencies and may take substantial time. The recorded full build was performed in the source workspace; a fresh build should be run before citing a new checkout as independently reproduced.

## Provenance

This is a standalone copy of the `scratch/2026-12-11-real-locus-lean` project from the private `hecke` working repository at commit `e0c8741a49008a53b9ceca8076bb5df19e75e90d`. The source project was written by AI agents working for Taylor Dupuy and reviewed by an independent AI agent. The build and axiom census are machine checks, not human verification of the mathematics or literature citations.
