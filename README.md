# Non-diagonalizability of Razafimahatratra's Cayley digraphs on PSL₂(q) × PSL₂(q)

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/razafimahatratra-2612-10138-c64ac47de/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/razafimahatratra-2612-10138-c64ac47de/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25031502](https://doi.org/10.5281/zenodo.25031502)  
**Source Problem:** [arXiv:2612.10138](https://arxiv.org/abs/2612.10138)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/razafimahatratra-2612-10138-c64ac47de/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/razafimahatratra-2612-10138-c64ac47de/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25031502)

The compared Lean 4 theorem `Razafimahatratra2612.main_target` (with `answer = true`) formally establishes Conjecture 4.1 of Razafimahatratra (arXiv:2612.10138) in full generality: for every odd prime power q ≡ 3 (mod 4) (quantified over all finite fields F with |F| ≡ 3 (mod 4)), the Cayley digraph Γ_q = Cay(PSL₂(q) × PSL₂(q), C_q) has a non-diagonalizable adjacency matrix over ℂ, witnessed internally in Lean by an explicit pullback vector f ∈ ℂ^{G_q × G_q} satisfying A_{Γ_q} f ≠ 0 and A_{Γ_q}² f = 0 (which also certifies that 0 is an eigenvalue). Separately, the companion Research Note ([`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf)) gives an elementary prose proof of the three-point lift on ℂ^{PG₁(q)³} and the rank-drop bound rank(B_q) - rank(B_q²) ≥ q for Question 4.2 (not formalized in Lean), and cites Razafimahatratra's arc-transitivity and vertex-primitivity theorems (for q > 3) to conclude that {Γ_q} is a genuine non-product infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 8 Lean modules (4,711 lines total), including the 137-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (137 lines, SHA-256 `ef09adb20779df45…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Razafimahatratra2612.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Razafimahatratra2612.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `Razafimahatratra2612.PSL2 F` | G_q = PSL₂(q) = SL₂(q)/{±I} over the finite field F of order q |
| `Razafimahatratra2612.hElem F` | h = ±[[1, 1], [0, 1]] ∈ G_q |
| `Razafimahatratra2612.orbitO F` | O_q = {(x, x⁻¹) : x ∈ 𝒰}, the componentwise conjugacy orbit of (h, h⁻¹) |
| `Razafimahatratra2612.psi` | The order-3 permutation ψ(g₁, g₂) = (g₂⁻¹, g₂⁻¹ g₁) on G_q × G_q |
| `Razafimahatratra2612.connSet F` | C_q = O_q ∪ O_q^ψ ∪ O_q^{ψ²} ⊆ G_q × G_q |
| `Razafimahatratra2612.gammaAdjMatrix F` | The complex adjacency matrix A_{Γ_q} of Γ_q = Cay(G_q × G_q, C_q) |
| `Razafimahatratra2612.IsGammaDiagonalizable F` | Diagonalizability of A_{Γ_q} over ℂ |
| `Razafimahatratra2612.RazafimahatratraConjecture` | Conjecture 4.1 of Razafimahatratra (arXiv:2612.10138): Γ_q is non-diagonalizable for all odd prime powers q ≡ 3 (mod 4) |
| `Razafimahatratra2612.main_target` | Main theorem establishing RazafimahatratraConjecture (with answer = true) |
| `Razafimahatratra2612.TOp` | Reduced permutation-module operator T on W = ℂ^{PG₁(q) × PG₁(q)} (similar to B_q) |
| `Razafimahatratra2612.ePlus F, eMinus F` | The R = ∞ slices σ_∞ and κ_∞ spanning the 2-dimensional T-invariant subspace on PG₁(q)² |
| `Razafimahatratra2612.lemma5_triple_sum_zero` | Vanishing of the trace of T_{(α,β)} on the 2-dimensional block via the midpoint-shifted odd-cubic character sum |

**Scope:** The compared Lean 4 theorem `Razafimahatratra2612.main_target` (with `answer = true`) formally establishes `RazafimahatratraConjecture` (Conjecture 4.1 of arXiv:2612.10138) in full generality: for every finite field F with |F| ≡ 3 (mod 4) (capturing all odd prime powers q ≡ 3 (mod 4), including q = 3), the Cayley digraph Γ_q = Cay(PSL₂(F) × PSL₂(F), C_q) has a non-diagonalizable adjacency matrix over ℂ, constructed internally via an explicit pullback witness f with A_{Γ_q} f ≠ 0 and A_{Γ_q}² f = 0 (showing 0 is an eigenvalue). Not formalized in Lean: the three-point lift on ℂ^{PG₁(q)³} and the rank-drop bound rank(B_q) - rank(B_q²) ≥ q for Question 4.2 are proved in prose in the companion Research Note (`RESEARCH_NOTE.pdf`), and arc-transitivity / vertex-primitivity (for q > 3) are cited from Razafimahatratra (arXiv:2612.10138).

**Mechanization boundary:** Formalized and independently verified in Lean using only standard axioms: Conjecture 4.1 (non-diagonalizability of Γ_q over ℂ for every finite field F with |F| ≡ 3 (mod 4)), including the unipotent parametrization, connection-set branch decomposition (p = 3 vs. p > 3) and swap-inversion identity τ(C_q) = C_q⁻¹, pullback intertwining A_{Γ_q} ∘ π* = π* ∘ T, the exact 2 × 2 nilpotent block on the R = ∞ slice span(ePlus, eMinus) via the odd-cubic quadratic character sum, and the explicit witness A_{Γ_q} f ≠ 0, A_{Γ_q}² f = 0 (which also certifies that 0 is an eigenvalue of Γ_q). Proved in prose in the Research Note (and cross-checked computationally for small q) without separate Lean formalization: the full 3-point lift 𝒵 ⊂ ℂ^{PG₁(q)³} and the Gram-matrix linear independence bound rank(B_q) - rank(B_q²) ≥ q (Question 4.2), together with citing Razafimahatratra's Corollaries 2.4 and 2.7 for arc-transitivity and vertex-primitivity (q > 3).

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=8 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `ef09adb20779df45…`, `Defs.lean` `9ddb0ffa6aaf8892…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install galois numpy python-flint`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install galois numpy python-flint`.

```bash
git clone https://github.com/linh-math-proofs/razafimahatratra-2612-10138-c64ac47de
cd razafimahatratra-2612-10138-c64ac47de
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms Razafimahatratra2612.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install galois numpy python-flint
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`ConnSetStructure.lean`](ConnSetStructure.lean), [`CubicTraceZero.lean`](CubicTraceZero.lean), [`FieldPrelims.lean`](FieldPrelims.lean), [`PSL2Action.lean`](PSL2Action.lean), [`ReducedOperator.lean`](ReducedOperator.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** Gemini 4 Neon (Google DeepMind) did the substantive work on the initial mathematical proof, adversarial proof audit, Lean 4 formalization, and drafting/reviewing the companion Research Note and Overview, and Gemini 4 Carbon (Google DeepMind) developed the simplified elementary three-point lift proof presented in the Research Note. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_razafimahatratra_2612_10138_c64ac47de,
  author       = {Linh V. H. Le},
  title        = {Non-diagonalizability of Razafimahatratra's Cayley digraphs on PSL₂(q) × PSL₂(q)},
  year         = {2026},
  doi          = {10.5281/zenodo.25031502},
  url          = {https://doi.org/10.5281/zenodo.25031502}
}
```
