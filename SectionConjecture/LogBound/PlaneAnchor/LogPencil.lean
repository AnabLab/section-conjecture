import SectionConjecture.LogBound.PlaneAnchor.FaceLocation
import SectionConjecture.LogBound.PlaneAnchor.SheetMark
import SectionConjecture.LogBound.PlaneAnchor.SheetWindow

/-!
# Logarithmic lifts of a chart of the plane pencil

For trperiod, Lemma `lem:gen`, C2.12–15, use the inverse of the same
base chart at both centres. A local sheet may start at any mark. On
the section it must start at a prescribed lift of the positive ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open SectionConjecture.LogBound.PlaneAnchor.Transport
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Fintype ι] [Fintype τ]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F)

local notation "par" => ((ι → ℂ) × (τ → ℂ) × ℂ)

/-- A single continuous choice on all logarithms of the small nonzero times. -/
def LogSheet (e : (ι → ℂ) → S.H.Pt) (p : ι → ℂ) (g : τ → ℂ)
    (m : par → ℂ → P.star.U.H.Mark) : Prop :=
  ∃ U ∈ 𝓝 (p, g, (0 : ℂ)),
    Continuous (fun w : ↥(sheetDomain U) => m w.val.1 w.val.2) ∧
    ∀ y ∈ U, ∀ v, Puiseux.q v = y.2.2 →
      P.coords (P.star.U.H.loc (m y v)) =
        eval₂Hom (e y.1).toRingHom (splice y.2.1 y.2.2)

/-- The choice can be prescribed at any one lift in the smaller window.
The neighbourhood is chosen before the point and mark. -/
def ThroughWindow (e : (ι → ℂ) → S.H.Pt) (p : ι → ℂ) (g : τ → ℂ) : Prop :=
  (∃ m, P.LogSheet e p g m) ∧
    ∃ V ∈ 𝓝 (p, g, (0 : ℂ)), ∀ y ∈ V, ∀ v, Puiseux.q v = y.2.2 →
      ∀ s, P.coords (P.star.U.H.loc s) = eval₂Hom (e y.1).toRingHom (splice y.2.1 y.2.2) →
      ∃ m, P.LogSheet e p g m ∧ m y v = s ∧
        Continuous (fun w : ↥(sheetDomain V) => m w.val.1 w.val.2) ∧
        ∀ t ∈ V, ∀ u, Puiseux.q u = t.2.2 →
          P.coords (P.star.U.H.loc (m t u)) =
            eval₂Hom (e t.1).toRingHom (splice t.2.1 t.2.2)

/-- C2.12–15 of #2721, trperiod Lemma `lem:gen`. Apply `face_location` on
a neighbourhood where the inverse base chart is continuous. Use
`sheet_window` and `sheet_mark` over a single smaller open set, including
when the initial mark is prescribed. For the first conjunct use surjectivity
of the marking and nonemptiness of the logarithmic domain. -/
theorem through_window (hF : IsUnit (aeval (R := S.A) (splice (X : τ → MvPolynomial τ S.A) 0) F))
    (p : ι → ℂ) (g : τ → ℂ) (e : (ι → ℂ) → S.H.Pt) (he : HolAt e p) :
    P.ThroughWindow e p g := by
  sorry

/-- C2.12–15 of #2721, trperiod Lemma `lem:gen`. Recover the exact
point of the unpunctured chart from the three groups of coordinates.
Use `P.away` and `P.coeff` to check equality on the polynomial generators. -/
theorem LogSheet.projects {P : PlaneChart S z F}
    {e : (ι → ℂ) → S.H.Pt} {p : ι → ℂ} {g : τ → ℂ} {m : par → ℂ → P.star.U.H.Mark}
    (h : P.LogSheet e p g m) (x : P.Y.Pt)
    (atBase : P.x.pt x ∘ z = p) (atFree : ∀ i, x (P.p (X (some i))) = g i)
    (atTime : x (P.p (X none)) = 0)
    (left : ∀ᶠ t : S.H.Pt in 𝓝 (P.x.pt x), e (t ∘ z) = t) :
    ∀ᶠ y in 𝓝 x, ∀ v, Puiseux.q v = y (P.p (X none)) →
      P.star.loc.pt (P.star.U.H.loc (m (P.x.pt y ∘ z,
        fun i => y (P.p (X (some i))), y (P.p (X none))) v)) = y := by
  sorry

/-- C2.12–15 of #2721, trperiod Lemma `lem:gen`. Apply `reference_sheet`
with `P.coords_inj` on a disc lying in the window of the second conjunct.
Use that window at one positive cut. Its chosen sheet then follows the
prescribed ray and gives the endpoint of every positive turn there. -/
theorem ThroughWindow.on_section {P : PlaneChart S z F}
    {e : (ι → ℂ) → S.H.Pt} {p : ι → ℂ} (h : P.ThroughWindow e p 0)
    (l : I → ℂ) (t : I → P.star.U.H.Mark)
    (hl : ContinuousOn l (Set.Ioi 0)) (ht : ContinuousOn t (Set.Ioi 0))
    (lim : Tendsto (fun i => Puiseux.q (l i)) (𝓝[>] 0) (𝓝 0))
    (base : ∀ i, 0 < i → P.coords (P.star.U.H.loc (t i)) =
      eval₂Hom (e p).toRingHom (splice (0 : τ → ℂ) (Puiseux.q (l i)))) :
    ∃ m, P.LogSheet e p 0 m ∧
      ∀ᶠ i in 𝓝[>] (0 : I), m (p, 0, Puiseux.q (l i)) (l i) = t i ∧
        ∀ u (γ : Path (t i) u), (∀ j : I, P.coords (P.star.U.H.loc (γ j)) =
          eval₂Hom (e p).toRingHom (splice (0 : τ → ℂ) (Puiseux.q (l i + (j : ℂ))))) →
          m (p, 0, Puiseux.q (l i)) (l i + 1) = u := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
