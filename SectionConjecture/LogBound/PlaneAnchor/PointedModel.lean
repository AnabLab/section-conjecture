import SectionConjecture.LogBound.PlaneAnchor.JoiningSection
import SectionConjecture.LogBound.PlaneAnchor.PointedCurve

/-!
# The pointed curve and joining divisor on one model

Keep the map into the original variety, so that restriction on relative
cohomology still uses the given endpoints after choosing the divisor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Betti

variable {K : Type} [Field K]

/-- The input to plane projection, including the comparison needed on the
abelian side. In the application the marks are zero and the projected section. -/
structure PointedModel (X : SchFT K) (p q : X.ratPt) (n : ℕ) where
  C : SchFT K
  f : C ⟶ X
  P : C.ratPt
  Q : C.ratPt
  ne : P ≠ Q
  left : f.pt P = p
  right : f.pt Q = q
  [closed : IsClosedImmersion f.hom]
  [smooth : Smooth C.π]
  [projective : IsProjective C.π]
  dim : ∀ x, C.π.rdim x = 1
  sectionJ : JoiningSection C P Q n
  fibres : ∀ σ : K →+* ℂ,
    (PathConnectedSpace (X.pt (Sp.pt σ)) → PathConnectedSpace (C.pt (Sp.pt σ))) ∧
    Function.Injective (pullH ℚ (f.an (Sp.pt σ)) 1) ∧
    ∀ {D : Type} [TopologicalSpace D]
      (u : C(D, C.pt (Sp.pt σ))) (v : C(D, X.pt (Sp.pt σ)))
      (e : (f.an (Sp.pt σ)).comp u = v.comp (.id D)),
      Function.Injective (relPullH ℚ u v (f.an (Sp.pt σ)) (.id D) e 1)

namespace PointedModel

attribute [instance] closed smooth projective

variable {X : SchFT K} {p q : X.ratPt} {n : ℕ}

/-- The lower bound on n concerns the power used in the very ample system on C. -/
theorem exists_model [CharZero K] [Smooth X.π] [IsProjective X.π]
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d) (hp : 1 ≤ d) (hne : p ≠ q) (hn : 5 ≤ n) :
    Nonempty (PointedModel X p q n) := by
  let z : Bool → X.ratPt := fun i => if i then q else p
  obtain ⟨Y, f, a, hf, ha, hy, hpy, dim, fibres⟩ :=
    pointed_curve X d hd hp (fun i => X.ratEquiv (z i))
  let y := fun i => Y.ratEquiv.symm (a i)
  have e (i : Bool) : f.pt (y i) = z i := by
    apply X.ratEquiv.injective
    rw [← SFT.ratEquiv_comp, show y i = Y.ratEquiv.symm (a i) from rfl,
      Equiv.apply_symm_apply, ha]
  have h : y false ≠ y true := fun he =>
    hne ((e false).symm.trans ((congrArg _ he).trans (e true)))
  obtain ⟨J⟩ := JoiningSection.exists_of_curve dim h hn
  exact ⟨⟨Y, f, y false, y true, h, e false, e true, dim, J, fibres⟩⟩

/-- Choose labels once over a finite extension, preserving both point labels. -/
theorem label (M : PointedModel X p q n)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      ∀ {C' : SchFT E} (a : SFT.Cart (Sp.map (algebraMap K E)) C' M.C),
        Nonempty ((M.sectionJ.baseChange a).Labels M.sectionJ.degree) :=
  M.sectionJ.exists_labels Ω M.dim M.ne

end PointedModel
end SectionConjecture.LogBound.PlaneAnchor
