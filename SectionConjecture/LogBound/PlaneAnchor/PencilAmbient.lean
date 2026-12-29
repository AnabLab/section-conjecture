import SectionConjecture.LogBound.PlaneAnchor.PencilSlices
import SectionConjecture.LogBound.PlaneAnchor.PlaneSegment

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

/-- C2.16 of #2721, trperiod, Lemma `lem:gen`. On an entire open chart
the projective solutions in the local analytic coordinates lift back to
the original family. On any slice the lift is the given Cartesian map. -/
theorem pencil_ambient
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι B : Type}
    [TopologicalSpace B] {H : AffineChart E} {z : ι → H.A} {d : ℕ}
    {F : MvPolynomial (Option (Terms d)) H.A} (P : PlaneChart H z F)
    (a b : Terms d → H.A) (e : B → H.H.Pt)
    {U : Set (B × (Terms d → ℂ) × ℂ)}
    (he : Continuous fun t : U => e t.val.1)
    (ok : ∀ t : U, eval₂ (e t.val.1).toRingHom (splice t.val.2.1 t.val.2.2) F ≠ 0) :
    let M := model (pencil P a b)
    let X := total U (localForm (fun t => (e t).toRingHom) a b)
    ∃ k : C(X, M.X.pt ℂ), ∀ x : X, ∀ γ : (Sp P.Y.A).pt ℂ,
      γ.toRingHom.comp P.p.toRingHom = eval₂Hom (e x.val.1.1).toRingHom
        (splice x.val.1.2.1 x.val.1.2.2) →
      M.π.pt (k x) = γ ∧ M.j.pt (k x) = x.val.2 := by
  intro M X
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let g (t : U) : MvPolynomial (Option (Terms d)) H.A →+* ℂ :=
    eval₂Hom (e t.val.1).toRingHom (splice t.val.2.1 t.val.2.2)
  have hg (f : MvPolynomial (Option (Terms d)) H.A) : Continuous fun t : U => g t f := by
    refine FaceLocation.continuous_eval (S := H) (b := fun t : U => e t.val.1)
      (v := fun t : U => splice t.val.2.1 t.val.2.2) he (fun i => ?_) f
    cases i with
    | none => exact continuous_subtype_val.snd.snd
    | some j => exact (continuous_apply j).comp continuous_subtype_val.snd.fst
  have hF (t : U) : g t F ≠ 0 := ok t
  let q (t : U) : P.Y.A →+* ℂ := IsLocalization.Away.lift F (hF t).isUnit
  have hq (t : U) : (q t).comp P.p.toRingHom = g t :=
    IsLocalization.Away.lift_comp F (hF t).isUnit
  have hc : Continuous fun t => Sp.pt (q t) := by
    refine Sp.continuous_pt (continuous_of_away F q fun f => ?_)
    change Continuous fun t => ((q t).comp P.p.toRingHom) f
    simp only [hq]
    exact hg f
  let s : C(X, (Sp P.Y.A).pt ℂ) :=
    ⟨fun x => Sp.pt (q ⟨x.val.1, x.property.1⟩),
      hc.comp (continuous_subtype_val.fst.subtype_mk _)⟩
  obtain ⟨k, proj, rep, -⟩ := lift_ambient (pencil P a b) s (ContinuousMap.id X) fun x => by
    change (Sp.pt (q ⟨x.val.1, x.property.1⟩)).toRingHom ∘ _ = _
    rw [Sp.toRingHom_pt]
    exact localForm_ambient (e := fun t => (e t).toRingHom) (t := x.val.1) P a b _
      (hq ⟨x.val.1, x.property.1⟩)
  refine ⟨k, fun x γ hγ => ⟨(proj x).trans ?_, rep x⟩⟩
  have h : q ⟨x.val.1, x.property.1⟩ = γ.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers F) ((hq ⟨x.val.1, x.property.1⟩).trans hγ.symm)
  change Sp.pt (q ⟨x.val.1, x.property.1⟩) = γ
  rw [h, Sp.pt_toRingHom]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
