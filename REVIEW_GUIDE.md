# Review guide: Non-diagonalizability of Razafimahatratra's Cayley digraphs on PSL₂(q) × PSL₂(q)

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25031502](https://doi.org/10.5281/zenodo.25031502)
- **Source problem:** [arXiv:2612.10138](https://arxiv.org/abs/2612.10138)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 137 | `ef09adb20779df456eb4e5a20b92a2e48a0ebe741471abc747a92f71535d8c2f` |
| [`Defs.lean`](Defs.lean) | 85 | `9ddb0ffa6aaf8892dbd3d601db83a6ec7705a8cb35982c60f944a11a2034a185` |
| [`comparator.json`](comparator.json) | 15 | `7298a52aea2191d27efd4abfadc0cb8d058dd425ee1f55e6bb1bd40d95d87986` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Razafimahatratra2612.main_target`
- **Exported answer/definition(s):** `Razafimahatratra2612.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

@[expose] public section

namespace Razafimahatratra2612

/-- The projective special linear group `G_q = PSL₂(F) = SL₂(F) / Z(SL₂(F))`
(`arXiv:2612.10138`, Section 2). -/
abbrev PSL2 (F : Type*) [hR : CommRing F] : Type _ :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) F

/-- The unipotent matrix `h = [[1, 1], [0, 1]] ∈ SL₂(F)` (`arXiv:2612.10138`, Section 2). -/
def hSL (F : Type*) [hR : CommRing F] : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The image of `h = [[1, 1], [0, 1]]` in `G_q = PSL₂(F)` (`arXiv:2612.10138`, Section 2). -/
def hElem (F : Type*) [hR : CommRing F] : PSL2 F :=
  QuotientGroup.mk (hSL F)

/-- The `K_q`-orbit `O_q = {(x h x⁻¹, x h⁻¹ x⁻¹) : x ∈ PSL₂(F)}` of `(h, h⁻¹)` under
componentwise conjugation (`arXiv:2612.10138`, Section 2). -/
def orbitO (F : Type*) [hR : CommRing F] : Set (PSL2 F × PSL2 F) :=
  { p | ∃ x : PSL2 F, p = (x * hElem F * x⁻¹, x * (hElem F)⁻¹ * x⁻¹) }

/-- The order-3 permutation `ψ(g, h) = (h⁻¹, h⁻¹ g)` on `G × G`
(`arXiv:2612.10138`, Section 2). -/
def psi {G : Type*} [hG : Group G] (p : G × G) : G × G :=
  (p.2⁻¹, p.2⁻¹ * p.1)

/-- The connection set `C_q = O_q ∪ ψ(O_q) ∪ ψ²(O_q) ⊆ PSL₂(F) × PSL₂(F)`
(`arXiv:2612.10138`, Section 2). -/
def connSet (F : Type*) [hR : CommRing F] : Set (PSL2 F × PSL2 F) :=
  orbitO F ∪ psi '' orbitO F ∪ (psi ∘ psi) '' orbitO F

/-- The adjacency matrix over `ℂ` of the Cayley digraph `Cay(G, C)` with vertex set `G` and
arcs `g → h` iff `h * g⁻¹ ∈ C` (`arXiv:2612.10138`, Section 1): entry `(g, h)` is `1` if
`h * g⁻¹ ∈ C` and `0` otherwise. -/
noncomputable def cayleyAdjMatrix {G : Type*} [hG : Group G] (C : Set G) : Matrix G G ℂ :=
  open scoped Classical in
  Matrix.of fun g h => if h * g⁻¹ ∈ C then (1 : ℂ) else 0

/-- The adjacency matrix over `ℂ` of the Cayley digraph `Γ_q = Cay(PSL₂(F) × PSL₂(F), C_q)`
(`arXiv:2612.10138`, Section 2). -/
noncomputable def gammaAdjMatrix (F : Type*) [hR : CommRing F] :
    Matrix (PSL2 F × PSL2 F) (PSL2 F × PSL2 F) ℂ :=
  cayleyAdjMatrix (connSet F)

/-- A complex matrix `A ∈ Mat_Ω(ℂ)` is diagonalizable over `ℂ` if there exist an invertible
matrix `P ∈ Mat_Ω(ℂ)` and a diagonal matrix `D = diag(d)` such that `A * P = P * D`
(`arXiv:2612.10138`, Section 1). -/
def IsDiagonalizable {Ω : Type*} [hFin : Fintype Ω] [hDec : DecidableEq Ω]
    (A : Matrix Ω Ω ℂ) : Prop :=
  ∃ (P : Matrix Ω Ω ℂ) (d : Ω → ℂ), IsUnit P ∧ A * P = P * Matrix.diagonal d

/-- The digraph `Γ_q` over the finite commutative ring (in particular, finite field) `F` is
diagonalizable over `ℂ` (`arXiv:2612.10138`, Sections 1–2). -/
def IsGammaDiagonalizable (F : Type*) [hR : CommRing F] [hFin : Fintype F] : Prop :=
  open scoped Classical in
  letI hFinP : Fintype (PSL2 F × PSL2 F) := Fintype.ofFinite _
  IsDiagonalizable (gammaAdjMatrix F)

/-- **Conjecture 4.1** of Andriaherimanana Sarobidy Razafimahatratra,
*An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*
(`arXiv:2612.10138`, Section 4):

> The digraph `Γ_q` is non-diagonalizable for any odd prime power `q ≡ 3 (mod 4)`.

Since finite fields are classified up to isomorphism by their cardinality (which ranges over
all prime powers `q = p^k`), quantifying over all finite fields `F` with `|F| ≡ 3 (mod 4)`
captures all odd prime powers `q ≡ 3 (mod 4)`. -/
def RazafimahatratraConjecture : Prop :=
  ∀ (F : Type) [hF : Field F] [hFin : Fintype F],
    Fintype.card F % 4 = 3 → ¬ IsGammaDiagonalizable F

/-- Sanity anchor 1 (`arXiv:2612.10138`, Section 2): `ψ` has order `3`, `connSet F` matches
the explicit three-branch description `{(u, u⁻¹), (u, u²), (u⁻², u⁻¹) : u ~ h}`, and
`(1, 1) ∉ connSet F` (so `Γ_q` is irreflexive) for every field `F`. -/
theorem sanity_psi_and_connSet_formula :
    (∀ (G : Type) [Group G] (p : G × G), psi (psi (psi p)) = p) ∧
    (∀ (F : Type) [Field F] (g k : PSL2 F),
      (g, k) ∈ connSet F ↔
        ∃ x : PSL2 F,
          let u := x * hElem F * x⁻¹
          (g, k) = (u, u⁻¹) ∨ (g, k) = (u, u ^ 2) ∨ (g, k) = ((u ^ 2)⁻¹, u⁻¹)) ∧
    (∀ (F : Type) [Field F], (1, 1) ∉ connSet F) := by
  sorry

/-- Sanity anchor 2 (`arXiv:2612.10138`, Section 1): the adjacency matrix `[[0, 1], [0, 0]]`
of the 2-vertex directed path (a nilpotent Jordan block) is non-diagonalizable, whereas the
symmetric adjacency matrix `[[0, 1], [1, 0]]` of `K₂` is diagonalizable over `ℂ`. -/
theorem sanity_directed_path_vs_k2 :
    ¬ IsDiagonalizable !![(0 : ℂ), 1; 0, 0] ∧
    IsDiagonalizable !![(0 : ℂ), 1; 1, 0] := by
  sorry

/-- Sanity anchor 3 (`arXiv:2612.10138`, Propositions 2.1–2.2 & Remark 4.3 at `q = 3`):
over `𝔽₃ = ZMod 3`, `|𝔽₃| ≡ 3 (mod 4)`, `|PSL₂(3)| = 12`, `|C₃| = (3² - 1)/2 = 4`, `C₃` is
not inverse-closed, and `Γ₃` is non-diagonalizable over `ℂ`. -/
theorem sanity_q3_structure_and_non_diagonalizable :
    Fintype.card (ZMod 3) % 4 = 3 ∧
    Nat.card (PSL2 (ZMod 3)) = 12 ∧
    Nat.card (connSet (ZMod 3)) = 4 ∧
    (hElem (ZMod 3), (hElem (ZMod 3))⁻¹) ∈ connSet (ZMod 3) ∧
    ((hElem (ZMod 3))⁻¹, hElem (ZMod 3)) ∉ connSet (ZMod 3) ∧
    ¬ IsGammaDiagonalizable (ZMod 3) := by
  sorry

/-- Sanity anchor 4 (`arXiv:2612.10138`, Section 1 & Proposition 2.2 at `q = 5`):
over `𝔽₅ = ZMod 5`, `|𝔽₅| ≡ 1 (mod 4)`, `C₅` is inverse-closed (so `Γ₅` is symmetric), and
`Γ₅` is diagonalizable over `ℂ`. -/
theorem sanity_q5_symmetric_and_diagonalizable :
    Fintype.card (ZMod 5) % 4 = 1 ∧
    (∀ p : PSL2 (ZMod 5) × PSL2 (ZMod 5), p ∈ connSet (ZMod 5) → p⁻¹ ∈ connSet (ZMod 5)) ∧
    IsGammaDiagonalizable (ZMod 5) := by
  sorry

/-- Open truth value of Conjecture 4.1 (`arXiv:2612.10138`, Section 4): `true` if `Γ_q` is
non-diagonalizable for every odd prime power `q ≡ 3 (mod 4)`, `false` otherwise. -/
def answer : Bool := sorry

/-- Main target: settle Conjecture 4.1 of Razafimahatratra (`arXiv:2612.10138`, Section 4)
affirmatively or negatively, according to `answer`. -/
theorem main_target :
    if answer then RazafimahatratraConjecture else ¬ RazafimahatratraConjecture := by
  sorry

end Razafimahatratra2612

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** The compared Lean 4 theorem `Razafimahatratra2612.main_target` (with `answer = true`) formally establishes `RazafimahatratraConjecture` (Conjecture 4.1 of arXiv:2612.10138) in full generality: for every finite field F with |F| ≡ 3 (mod 4) (capturing all odd prime powers q ≡ 3 (mod 4), including q = 3), the Cayley digraph Γ_q = Cay(PSL₂(F) × PSL₂(F), C_q) has a non-diagonalizable adjacency matrix over ℂ, constructed internally via an explicit pullback witness f with A_{Γ_q} f ≠ 0 and A_{Γ_q}² f = 0 (showing 0 is an eigenvalue). Not formalized in Lean: the three-point lift on ℂ^{PG₁(q)³} and the rank-drop bound rank(B_q) - rank(B_q²) ≥ q for Question 4.2 are proved in prose in the companion Research Note (`RESEARCH_NOTE.pdf`), and arc-transitivity / vertex-primitivity (for q > 3) are cited from Razafimahatratra (arXiv:2612.10138).
- **Mechanization boundary:** Formalized and independently verified in Lean using only standard axioms: Conjecture 4.1 (non-diagonalizability of Γ_q over ℂ for every finite field F with |F| ≡ 3 (mod 4)), including the unipotent parametrization, connection-set branch decomposition (p = 3 vs. p > 3) and swap-inversion identity τ(C_q) = C_q⁻¹, pullback intertwining A_{Γ_q} ∘ π* = π* ∘ T, the exact 2 × 2 nilpotent block on the R = ∞ slice span(ePlus, eMinus) via the odd-cubic quadratic character sum, and the explicit witness A_{Γ_q} f ≠ 0, A_{Γ_q}² f = 0 (which also certifies that 0 is an eigenvalue of Γ_q). Proved in prose in the Research Note (and cross-checked computationally for small q) without separate Lean formalization: the full 3-point lift 𝒵 ⊂ ℂ^{PG₁(q)³} and the Gram-matrix linear independence bound rank(B_q) - rank(B_q²) ≥ q (Question 4.2), together with citing Razafimahatratra's Corollaries 2.4 and 2.7 for arc-transitivity and vertex-primitivity (q > 3).
- **Statement divergences from source paper:** None for Conjecture 4.1: RazafimahatratraConjecture quantifies over all finite fields F with |F| ≡ 3 (mod 4), matching all odd prime powers q ≡ 3 (mod 4) verbatim. Internally, the Lean proof works on the R = ∞ slice U₂ = span(ePlus, eMinus) ⊂ ℚ^{PG₁(F)²} of the Research Note's 3-point space 𝒵 = span(σ, κ) ⊂ ℂ^{PG₁(F)³}, producing the exact same witness f = pullback (ePlus F) = π*(σ_∞) with A_{Γ_q} f ≠ 0 and A_{Γ_q}² f = 0.

## 3. Proof architecture and module map

The Lean formalization consists of Defs.lean (problem specification) and six proof modules under namespace Razafimahatratra2612. FieldPrelims.lean establishes quadratic-character identities for η on finite fields with |F| ≡ 3 (mod 4), including η(-1) = -1 and ∑ η = 0. PSL2Action.lean constructs the projective action pslPerm of PSL₂(F) on PG₁(F) = Option F, and ConnSetStructure.lean parametrizes the unipotent conjugacy class unipClass, decomposes connSet F into m ∈ {1, 3} disjoint branches, and proves connSet_swap_inv. ReducedOperator.lean builds the reduced operator TOp on PG₁(F)² → ℚ, defines the six B_∞-orbits and the orthogonal basis {ePlus, eMinus} of the R = ∞ slice, and computes the matrix entries (lemma4_entries) and trace formula (trace_T_ab_U2). CubicTraceZero.lean proves lemma5_triple_sum_zero via the midpoint-shifted odd-cubic character sum, and Solution.lean deduces TOp²(ePlus) = 0 and TOp(ePlus) ≠ 0, pulls back ePlus along (g₁, g₂) ↦ (g₁·∞, g₂·∞) to contradict diagonalizability of gammaAdjMatrix F, and closes main_target.

Total Lean source: **8 modules** (**4,711 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 137 | `PSL2` (L17), `hSL` (L21), `hElem` (L25), `orbitO` (L30), `psi` (L35), `connSet` (L40), +11 more |
| [`ConnSetStructure.lean`](ConnSetStructure.lean) | 470 | `uMatPow` (L13), `uElemPow` (L19), `uElem` (L22), `uMatPow_zero` (L25), `uMatPow_add` (L28), `uMatPow_neg` (L35), +28 more |
| [`CubicTraceZero.lean`](CubicTraceZero.lean) | 1050 | `sum_fixCount` (L15), `sum_fixCount_pair` (L51), `cubic_char_sum_eq` (L202), `card_valid_pairs` (L317), `lemma5_triple_sum_zero` (L913) |
| [`Defs.lean`](Defs.lean) | 85 | `PSL2` (L17), `hSL` (L21), `hElem` (L25), `orbitO` (L30), `psi` (L35), `connSet` (L40), +5 more |
| [`FieldPrelims.lean`](FieldPrelims.lean) | 229 | `card_ge_three` (L17), `card_odd` (L20), `ringChar_ne_two` (L23), `two_ne_zero_of_mod4` (L28), `neg_one_ne_one_of_mod4` (L31), `not_isSquare_neg_one` (L34), +26 more |
| [`PSL2Action.lean`](PSL2Action.lean) | 851 | `SL2` (L10), `PG1` (L13), `det_sl2` (L22), `negSL` (L26), `negSL_val` (L29), `negSL_negSL` (L31), +48 more |
| [`ReducedOperator.lean`](ReducedOperator.lean) | 1690 | `WSpace` (L9), `ip` (L16), `tauOp` (L20), `diagAct` (L24), `T_ab` (L28), `TOp` (L34), +71 more |
| [`Solution.lean`](Solution.lean) | 199 | `answer` (L188), `main_target` (L192) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=8 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install galois numpy python-flint`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Razafimahatratra2612.main_target'
```
