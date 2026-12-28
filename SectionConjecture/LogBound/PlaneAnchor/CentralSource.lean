import SectionConjecture.LogBound.PlaneAnchor.PlaneFieldSpread
/-!
# The same labelled central plane before and after restriction

Use the projection of piece I and the equations of the actual pencil,
with one common restriction of the coefficient Hall. Both the joining
line and the projection to the curve are identified on the distinguished
generic complex fibre before choosing that restriction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial Module PlaneEquation JoiningSection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {H : Hall} {s₀ : H.Mark} (S : PlaneSpread H.A (H.loc s₀).toRingHom)

/-- Comparison with the same projection of the pointed model used to
split the branches. It is needed only over the generic complex point. -/
def PlaneSpread.Projection {d : ℕ} (a : Terms d → H.A) (m : S.Z ≅ (model a).sft) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra K ℂ)
    (X : SchFT K) (P Q : X.ratPt) (M : PointedModel X P Q 7),
    letI := Fintype.ofFinite M.sectionJ.ι
    let b := SFT.cart M.C (Sp.map (algebraMap K ℂ))
    letI : Fintype (M.sectionJ.baseChange b).ι := inferInstanceAs (Fintype M.sectionJ.ι)
    ∃ (c e : (Fin 7 → M.sectionJ.ι) → K)
      (hP : (M.sectionJ.L ^ 7).Generates (M.sectionJ.planeTriple c e)),
      IsFinite (JoiningSection.planeMap hP).hom ∧
      RowSelection.Tests (M.sectionJ.baseChange b) (algebraMap K ℂ ∘ c) (algebraMap K ℂ ∘ e) ∧
      RowSelection.Vertical (M.sectionJ.baseChange b) (algebraMap K ℂ ∘ c) (algebraMap K ℂ ∘ e) ∧
      ∃ (DC : SchFT ℂ) (cD : SFT.Cart (Sp.map (H.loc s₀).toRingHom) DC S.C)
        (bD : SFT.Cart (Sp.map (algebraMap K ℂ)) DC M.C)
        (eq : (Sp.map (algebraMap K ℂ)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (algebraMap K ℂ)),
        ∀ y : DC.ratPt, (model a).incl ((m.hom.an _) (S.φ.an _ (cD.pt y))) =
          PSpace.relPt ((JoiningSection.planeMap
            (M.sectionJ.baseChange_plane_generates c e b hP)).pt (b.ratEquiv.symm (bD.ptEquiv' eq y)))

/-- The datum common to the incidence spread and the pencil. -/
structure PlaneSpread.Source (S : PlaneSpread H.A (H.loc s₀).toRingHom) (d : ℕ) where
  hd : 3 ≤ d
  a : Terms d → H.A
  m : S.Z ≅ (model a).sft
  ν : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit → Fin 3 → H.A
  node : NodalForm ((H.loc s₀).toRingHom ∘ a) (fun i => (H.loc s₀).toRingHom ∘ ν i)
  reps : ∀ (x : (Sp H.A).pt ℂ) i w, PSpace.Rep ((model a).incl ((m.hom.an x)
    (planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP i w))) (x.toRingHom ∘ ν i)
  line : ∀ t : Terms d, t.val 0 = 0 → a t = 0
  onLine : ∃ e : S.L.pt (Sp.pt (H.loc s₀).toRingHom) ≃ JoiningSection.Nodes.Line,
    ∀ w, (model a).incl ((m.hom.an _) (S.ℓ.an _ w)) = PSpace.relPt (JoiningSection.Nodes.line (e w))
  projection : S.Projection a m

end SectionConjecture.LogBound.PlaneAnchor.Relative
