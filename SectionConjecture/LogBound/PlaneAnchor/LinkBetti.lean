import SectionConjecture.LogBound.PlaneAnchor.LinkFace
import SectionConjecture.LogBound.PlaneAnchor.LinkAnalytic

/-!
# Comparing the regular limits along the face

Read the rectangular period in the continuous marking along the strip.
The comparison over the face is algebraic, so this reading is continuous
even when the chosen local strips themselves change.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix LimitFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval Kronecker Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {Y : Panel 2 H n}
    {F : H.Mark → LinkFrame n}

local notation "φ" => algebraMap ℚ ℂ

/-- The rational path lemma, at the specified target and quotient matrices. -/
def PathLaw (Y : Panel 2 H n) (Q : H.Mark → Matrix n (n × Fin 2) ℚ) : Prop :=
  Continuous Y.P → ∀ {s t : H.Mark} (p : Path (H.loc s) (H.loc t))
    (A : H.Pt → Matrix n (n × Fin 2) ℂ), Continuous A →
    ∀ R : I → GL n ℂ, Continuous (fun i => (R i).val) →
    ∀ (V : GL (Fin 2) ℂ) (B : ∀ i : I, ∀ m : H.Mark, H.loc m = p i → GL n ℚ),
    (∀ i m (e : H.loc m = p i), (Y.P m).val * A (p i) = (Q m).map φ *
      (((B i m e).val.map φ * (R i).val) ⊗ₖ V.invᵀ)) →
    (Y.betti s t ⟦p⟧).val * Q s = Q t *
      ((B 1 t p.target.symm * (B 0 s p.source.symm)⁻¹).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ))

/-- Determine the Betti change from the two ends of a single continuous
regular matrix. The same local plane frame is used at all markings above
a point, with quotient marking changes absorbed by g. -/
theorem Face.betti (Z : Face Y F) (law : PathLaw Y (fun s => (F s).Q))
    (hY : Continuous Y.P) {s t : H.Mark} (p : Path (H.loc s) (H.loc t))
    (R : I → GL n ℂ) (hR : Continuous fun i => (R i).val)
    (B : I → GL n ℚ) (hB : ∀ i m, H.loc m = p i →
      (B i).val.map φ * (R i).val = (F m).U.val)
    (V : GL (Fin 2) ℂ) (hV : ∀ m, (F m).V = V) :
    (Y.betti s t ⟦p⟧).val * (F s).Q =
      (F t).Q * ((B 1 * (B 0)⁻¹).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  let A (x : H.Pt) := (project Z.R Z.b).map x.toRingHom
  have hA : Continuous A := continuous_matrix fun i j =>
    Sol.continuous_apply ((project Z.R Z.b) i j)
  refine law hY p A hA R hR V (fun i _ _ => B i) ?_
  intro i m e
  rw [hB i m e, ← hV m, ← e]
  exact ((project_link Y F Z.R Z.b Z.d Z.grades Z.flag Z.period Z.ne Z.plane Z.legendre).1 m).symm

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
