import SectionConjecture.LogBound.PlaneAnchor.BandMarking
import SectionConjecture.LogBound.PlaneAnchor.StripPoints
import SectionConjecture.LogBound.PlaneAnchor.StripWindow

/-!
# Using local expansions throughout a band
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor Set Filter Topology
open scoped unitInterval

/-- Connected punctured windows at a face point, uniform over the turn. -/
def WindowLaw : Prop :=
  ∀ (i : I) (L : (I × I) × I → Prop),
    (∀ r : I, ∀ᶠ v in 𝓝[(univ ×ˢ Ioi 0) ×ˢ univ] ((i, (0 : I)), r), L v) →
    ∃ W : Set (I × I), W ∈ 𝓝[univ ×ˢ Ioi 0] (i, (0 : I)) ∧
      W ⊆ univ ×ˢ Ioi 0 ∧ IsConnected W ∧ ∀ v ∈ W, ∀ r : I, L (v, r)

open Jacobi

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} {P : PlaneChart S z F}

variable {U : Hall} {e : Edge (polyChart S τ).H.A U.A} {δ : e.A} {g : P.Y.A →+* e.A}
    {π : Pass (polyChart S τ).H S.H}
    {C : StripChart (J := P.star.U.H) e δ P.coords (g.comp P.p.toRingHom) (stripEval π)}
    {s t : (polyChart S τ).H.Pt} {a : MarkedRay U e s.toRingHom} {b : MarkedRay U e t.toRingHom}
    {x : FaceRay e δ (g.comp P.p.toRingHom) (stripEval π) a}
    {y : FaceRay e δ (g.comp P.p.toRingHom) (stripEval π) b}
    {p : Path s t} {B : Band C x y p}
    {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 P.star.U.H n}

/-- Read a given period expansion in the same full coordinates as the band. -/
def OnFace (P : PlaneChart S z F) {V : Panel 2 P.star.U.H n} (π : Pass (polyChart S τ).H S.H)
    {d : (polyChart S τ).H.Pt} (T : MarkedStrip V (d, (0 : ℂ)) Prod.snd) : Prop :=
  P.Located T.mark (fun v => π.pt v.1)
    (fun v j => v.1 (MvPolynomial.X j)) (d, 0) Prod.snd

theorem Band.approach (B : Band C x y p) (i : I) :
    Tendsto (fun v => B.plane (v, 0)) (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (p i, 0)) := by
  have hc : ContinuousAt B.plane ((i, 0), 0) := B.plane_cont _ B.pos
  rw [← B.plane_zero i 0]
  have h : Continuous (fun v : I × I => (v, (0 : I))) := by fun_prop
  exact (hc.comp (f := fun v => (v, (0 : I))) h.continuousAt).continuousWithinAt

/-- Shrink for this particular expansion without changing the band or its marks. -/
theorem Band.Marking.patch (R : B.Marking) (window : WindowLaw)
    (i : I) {d : (polyChart S τ).H.Pt} (hd : p i = d) {T : MarkedStrip V (d, (0 : ℂ)) Prod.snd}
    (loc : OnFace P π T) :
    ∃ W : Set (I × I), W ∈ 𝓝[univ ×ˢ Ioi 0] (i, (0 : I)) ∧ W ⊆ univ ×ˢ Ioo 0 B.ε ∧
      IsConnected W ∧ ∃ Q : T.Patch R.m W, Q.y = B.plane ∧ Q.z = B.log := by
  subst d
  unfold OnFace at loc
  apply PlaneChart.Located.patch (S := T) loc i (window i) R.m B.plane B.log B.ε
  · intro r
    rw [← B.plane_zero i r]
    exact (B.plane_cont ((i, 0), r) B.pos).continuousWithinAt
  · intro r
    have h : ∀ᶠ v : (I × I) × I in 𝓝 ((i, 0), r), v.1.2 < B.ε :=
      (continuous_fst.snd.continuousAt).eventually (gt_mem_nhds B.pos)
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with v hv hε
    have ht : v.1.2 ∈ Ioo 0 B.ε := ⟨hv.1.2, hε⟩
    exact ⟨hε, B.plane_cont v hε, (B.log_spec v ht).1, B.plane_one _, B.log_one _,
      (B.log_spec v ht).2, R.reads v ht⟩


end SectionConjecture.LogBound.PlaneAnchor.Transport
