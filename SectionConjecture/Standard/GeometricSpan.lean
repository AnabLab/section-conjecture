import SectionConjecture.Standard.CommutantBaseChange
import SectionConjecture.Standard.EtaleSemisimplicity
import SectionConjecture.Standard.HodgeFrames
import SectionConjecture.Standard.RationalCommutant
import SectionConjecture.Standard.TateExpansion

/-!
# Geometric comparison for the commutant theorem

Use the number field as arithmetic base and the algebraic numbers in the
complex numbers as the chosen algebraic closure. In the geometric Betti
frame, apply the rational Hodge comparison to each term of the expansion.
-/

open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open SectionConjecture.LogBound.Vertical (model model_abVar)
open SectionConjecture.LogBound.FixedField

namespace SectionConjecture.Standard

local instance qbarPrimeFact (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

set_option maxHeartbeats 400000 in
/-- The commutant assertion of (11.4) (`eq:matrix`) over `qbar`. The arithmetic comparison
is applied over `F`; the Hodge comparison is applied to the abelian variety over `qbar`. -/
theorem geometric_span_qbar {F : Type} [Field F] [NumberField F] [Algebra F qbar]
    [IsAlgClosure F qbar] (A : SAV.AbVar F) {G : AGp (Sp qbar)}
    (a : AGp.Cart (Sp.map (algebraMap F qbar)) G (model A)) (p : Nat.Primes)
    (X : Module.End ℚ_[p] (V A qbar p))
    (hX : ∀ τ : Gal(qbar/F), linear A qbar p (A.map τ.toAlgHom) * X =
      X * linear A qbar p (A.map τ.toAlgHom)) :
    X ∈ Submodule.span ℚ_[p]
      (Set.range fun f : G.End ↦ linear A qbar p (geometricEnd A a f)) := by
  have hA := model_abVar A
  have hG : G.AbVar := hA.of_cart a
  obtain ⟨ι, _, _, r, M, σ, b, g, hg, hgf, hW, hF, hb, hσ, hs⟩ :=
    exists_geometric_frames hA.toGood.smooth hA.projective a.alg.hom a.alg.pb
      (algebraMap qbar ℂ) p
  refine geometric_span_of_cohomology_span (@exists_semisimple_geometric_pullET)
    A a p g hg hgf ?_ X hX
  intro U Y hY
  exact mem_span_of_rat_realizations hs b U hσ Y hY (cohomologyEnd (G := G) p)
    (exists_cohomologyEnd_of_commutes_mt hG r M hW hF p b hb)

/-- Geometric form of Faltings' commutant theorem over any algebraically closed
extension of the number field (Proposition 11.1, `eq:matrix`). -/
theorem geometric_commutant_span {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] [IsAlgClosed K] (A : SAV.AbVar F) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map (algebraMap F K)) G (model A))
    (X : Module.End ℚ_[ℓ] (V A K ℓ))
    (hX : ∀ σ : Gal(K/F), linear A K ℓ (A.map σ.toAlgHom) * X =
      X * linear A K ℓ (A.map σ.toAlgHom)) :
    X ∈ Submodule.span ℚ_[ℓ]
      (Set.range fun f : G.End ↦ linear A K ℓ (geometricEnd A a f)) := by
  have : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
  have : Algebra.IsAlgebraic ℚ qbar := IsAlgClosure.isAlgebraic
  let i : F →ₐ[ℚ] qbar := IsAlgClosed.lift
  let : Algebra F qbar := i.toRingHom.toAlgebra
  have : IsScalarTower ℚ F qbar := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsAlgClosure F qbar :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  refine geometric_span_of_algebraicClosure (L := qbar) A ℓ a X hX ?_
  intro d Y hY
  exact geometric_span_qbar A d ⟨ℓ, hℓ.out⟩ Y hY

end SectionConjecture.Standard
