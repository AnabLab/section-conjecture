import SectionConjecture.LogBound.PlaneAnchor.PlaneChart
import SectionConjecture.LogBound.KummerPanel.Anchor
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# Factoring an edge through the face at time zero

Let `P` be the principal open `{F ≠ 0}` of the product of an affine chart `S` with an affine space
with free coordinates `X (some j)` and time `X none`, where `F` is a unit at time zero. We
construct the restriction `ρ` of functions on `P` to the face at time zero, together with one
marked projection `π` of the whole face to `S` (`face_projection`). The base map of every edge on
which time vanishes factors through that face (`edge_face_hom`). Finally a boundary link given on
the full face is pulled back along such a factorization, with a prescribed marking of the target
panel (`face_link`).

This is part of C2 of the plan on issue #2721 (issue #3514).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A}

/-- Specialize time to zero while retaining every free coefficient. The
projection of the entire face to the original base can be marked once,
before the source of an edge is given. -/
theorem face_projection (P : PlaneChart S z F)
    (hF : IsUnit (aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
      (MvPolynomial.X : τ → MvPolynomial τ S.A) 0) F)) :
    ∃ (ρ : P.Y.A →+* (polyChart S τ).A) (π : Pass (polyChart S τ).H S.H),
      (∀ f, ρ (P.p f) =
        aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
          (MvPolynomial.X : τ → MvPolynomial τ S.A) 0) f) ∧
      ρ (P.p (MvPolynomial.X none)) = 0 ∧
      π.ψ = MvPolynomial.C (σ := τ) (R := S.A) ∧ π.Pointed := by
  let sp : MvPolynomial (Option τ) S.A →ₐ[S.A] MvPolynomial τ S.A :=
    aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
      (MvPolynomial.X : τ → MvPolynomial τ S.A) 0)
  let := P.p.toRingHom.toAlgebra
  have : IsLocalization.Away F P.Y.A := P.away
  let ρ : P.Y.A →+* MvPolynomial τ S.A := IsLocalization.Away.lift F (g := sp.toRingHom) hF
  have hρ (f) : ρ (P.p f) = sp f := IsLocalization.Away.lift_eq F (g := sp.toRingHom) hF f
  let c : S.A →ₐ[E] (polyChart S τ).A := Algebra.algHom E S.A (MvPolynomial τ S.A)
  have hc : (AffineChart.hom c).Anchored := by
    refine DFunLike.ext _ _ fun u => ?_
    change S.a (aeval (R := S.A) (fun _ : τ => (0 : S.A)) (C u)) = S.a u
    rw [aeval_C]
    rfl
  obtain ⟨π, hπ, hp⟩ := hc.exists_pointed
  exact ⟨ρ, π, hρ, (hρ _).trans (aeval_X _ _), congrArg Hom.ψ hπ, hp⟩

/-- The base of an arbitrary edge on which time vanishes factors
through the full face, with the prescribed map to the original base. -/
theorem edge_face_hom (P : PlaneChart S z F) (ρ : P.Y.A →+* (polyChart S τ).A)
    (hρ : ∀ f, ρ (P.p f) =
      aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
        (MvPolynomial.X : τ → MvPolynomial τ S.A) 0) f)
    (π : Pass (polyChart S τ).H S.H) (hπ : π.ψ = MvPolynomial.C (σ := τ) (R := S.A))
    {H U : Hall} (e : Edge H.A U.A) (g : Pass H S.H) (a : P.Y.A →+* e.A)
    (hg : g.ψ = (e.base.comp a).comp P.x.ψ)
    (h₀ : e.base (a (P.p (MvPolynomial.X none))) = 0) :
    ∃ k : Hom H (polyChart S τ).H, k.ψ.comp ρ = e.base.comp a ∧
      π.toHom.comp k = g.toHom := by
  let k : Hom H (polyChart S τ).H :=
    { ψ := eval₂Hom g.ψ (fun j => e.base (a (P.p (X (some j)))))
      le := g.le
      comm := fun r => (eval₂Hom_C _ _ _).trans (g.comm r) }
  have hC (u : S.A) : k.ψ (C u) = g.ψ u := eval₂Hom_C _ _ _
  have hX (j : τ) : k.ψ (X j) = e.base (a (P.p (X (some j)))) := eval₂Hom_X' _ _ _
  refine ⟨k, ?_, Hom.ext (RingHom.ext fun u => ?_)⟩
  · let := P.p.toRingHom.toAlgebra
    have : IsLocalization.Away F P.Y.A := P.away
    refine IsLocalization.ringHom_ext (Submonoid.powers F)
      (MvPolynomial.ringHom_ext (fun u => ?_) fun i => ?_)
    · change k.ψ (ρ (P.p (C u))) = e.base (a (P.p (C u)))
      rw [hρ, aeval_C, ← P.coeff]
      exact (hC u).trans (RingHom.congr_fun hg u)
    · change k.ψ (ρ (P.p (X i))) = e.base (a (P.p (X i)))
      rw [hρ, aeval_X]
      cases i with
      | none => exact (map_zero k.ψ).trans h₀.symm
      | some j => exact hX j
  · change k.ψ (π.ψ u) = g.ψ u
    rw [hπ]
    exact hC u

end SectionConjecture.LogBound.PlaneAnchor.Transport

/-!
# Pulling a boundary link back along the face

The two passes to the base induce the same algebra map. Their chosen lifts
to the markings may differ. The target uses the prescribed pass.
-/

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients

variable [Current] {D S H U : Hall}
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

namespace FaceBaseChange

/-- Transport a marked ray along an equality of base points, keeping the ray and its lift. -/
def recast {R : Type} [CommRing R] {e : Edge R U.A} {x y : R →+* ℂ}
    (a : MarkedRay U e x) (h : x = y) : MarkedRay U e y where
  ray := a.ray
  lift := a.lift
  cont := a.cont
  loc := a.loc
  runs := h ▸ a.runs

/-- The rays over a marking `s` of the base change, seen over the lifted marking `k.lift s`. -/
def sendRay {e : Edge D.A U.A} (k : Pass H D) {s : H.Mark}
    (a : MarkedRay U e (k.pt (H.loc s)).toRingHom) :
    MarkedRay U e ((Hom.id D).pt (D.loc (k.lift s))).toRingHom :=
  recast a (congrArg Sol.toRingHom (k.loc_lift s).symm)

/-- Tangential transport does not see the change of base points in `recast`. -/
lemma up_recast {e : Edge D.A U.A} (k : Hom H D) {x y : H.Pt}
    {u v : D.Pt} (hu : k.pt x = u) (hv : k.pt y = v)
    (a : MarkedRay U e (k.pt x).toRingHom) (b : MarkedRay U e (k.pt y).toRingHom)
    (r : H.Route x y) :
    (recast a (congrArg Sol.toRingHom hu)).up (recast b (congrArg Sol.toRingHom hv))
      ((Hom.id D).send rfl rfl (k.send hu hv r)) = a.up b (k.send rfl rfl r) := by
  subst hu hv
  exact congrArg (a.up b) (Hom.id_send _)

/-- Inertia does not see the change of base points in `recast`. -/
lemma inertia_recast {R : Type} [CommRing R] {e : Edge R U.A} {x y : R →+* ℂ}
    (a : MarkedRay U e x) (h : x = y) :
    (recast a h).inertia = a.inertia := by
  subst h
  rfl

/-- A link over the whole of `D` pulls back along every pass to `D`, for fixed edge and
coefficients. -/
def pullLink {e : Edge D.A U.A} {L : Coeff U n} {V : Panel 2 D m} (k : Pass H D)
    (l : Link e L (Hom.id D) V) : Link e L k.toHom (V.pull k) where
  dR := l.dR.map k.ψ
  filt s p := by
    rw [k.eval_matrix]
    exact l.filt (k.lift s) p
  β s a := l.β (k.lift s) (sendRay k a)
  onto s a := l.onto _ _
  ar s t a b r := by
    refine (l.ar (k.lift s) (k.lift t) (sendRay k a) (sendRay k b) (k.sendLift s t r)).trans ?_
    exact congrArg (fun q => (l.β (k.lift t) (sendRay k b)).map (algebraMap ℚ ℚ_[2]) *
      (L.tr (a.lift 1) (b.lift 1) q).val) (up_recast k.toHom _ _ a b r)
  cmp s a := by
    rw [k.eval_matrix]
    exact l.cmp (k.lift s) (sendRay k a)
  turn s a T h := by
    refine l.turn (k.lift s) (sendRay k a) T (Eq.trans ?_ h)
    exact congrArg (fun q => (L.tr (a.lift 1) (a.lift 1) q).val) (inertia_recast a _)

omit [Current] in
/-- Changing the marking of a pulled back panel is a surjective map of panels. -/
lemma slip_epi (Y : Panel 2 S m) (f g : Pass H S)
    (h : f.toHom = g.toHom) : (Y.slip f g h).Epi := by
  unfold HodgeSystem.Map.Epi
  rw [Panel.slip_β Y f g h H.zero, Matrix.mulVec_surjective_iff_isUnit]
  exact Units.isUnit _

end FaceBaseChange

/-- Pull the link on the full face back to a marked base change, retaining
the prescribed marking of the target panel. -/
theorem face_link {e : Edge D.A U.A} {L : Coeff U n} {Y : Panel 2 S m}
    (π : Pass D S) (k : Pass H D) (g : Pass H S)
    (h : (π.comp k).ψ = g.ψ)
    (l : Link e L (Hom.id D) (Y.pull π)) :
    Nonempty (Link e L k.toHom (Y.pull g)) := by
  have l' := FaceBaseChange.pullLink k l
  rw [← Panel.pull_comp] at l'
  exact ⟨KummerPanel.postLink l' (Y.slip (π.comp k) g (Hom.ext h))
    (FaceBaseChange.slip_epi Y _ _ _)⟩

end SectionConjecture.LogBound.PlaneAnchor
