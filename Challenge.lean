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
