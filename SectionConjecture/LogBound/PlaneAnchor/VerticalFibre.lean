import SectionConjecture.LogBound.PlaneAnchor.PlaneFibre
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalLoops
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Irreducibility

/-!
# Vertical monodromy on one fibre after changing the base

Choose a mark over the one used for the monodromy calculation. A vertical
loop lifts with the chosen point of the new base held fixed. Every one of
its matrices is therefore still realized on the new punctured chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi FlagGeneration.CurveDetection MvPolynomial

variable {E K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] [FiniteDimensional ℚ K]
    {ι τ : Type} {S : AffineChart E} {B : AffineChart K} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F) (f : Hom B.H S.H)
    (P' : PlaneChart B (f.ψ ∘ z) (MvPolynomial.map f.ψ F))

/-- An exact lift with the new base point held fixed throughout. -/
theorem plane_loop (w : P'.star.U.H.Pt)
    (r : Path ((planeStarMap P f P').pt w) ((planeStarMap P f P').pt w))
    (hr : FixedBase P.base.pt r) :
    ∃ q : Path w w, FixedBase P'.base.pt q ∧
      q.map (planeStarMap P f P').pt.continuous = r := by
  obtain ⟨y, hy, hb, hm⟩ := plane_fibre P f P' (fun _ => P'.base.pt w) r
    continuous_const r.continuous (fun t => ((hr t).trans (planeStarMap_base P f P' w)).symm)
  let q : Path w w := {
    toFun := y
    continuous_toFun := hy
    source' := planeStarMap_ext P f P' ((hm 0).trans r.source) (hb 0)
    target' := planeStarMap_ext P f P' ((hm 1).trans r.target) (hb 1) }
  exact ⟨q, hb, Path.ext (funext hm)⟩

/-- The span is required at one mark only. -/
def FibreSpan {J H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    (b : Hom J H) (V : ArithmeticSystem 2 J n) (x : J.Mark) : Prop :=
  Submodule.span ℂ (loopMatrix V x '' {p | FixedBase b.pt p}) = ⊤

variable {n : Type} [DecidableEq n] [Fintype n]

theorem FibreSpan.rich {J H : Hall} {b : Hom J H} {V : ArithmeticSystem 2 J n} {x : J.Mark}
    (h : FibreSpan b V x) : Rich V := by
  rw [rich_betti_iff V x]
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨p, _, rfl⟩
  exact ⟨.mk p, rfl⟩

/-- Pull back at any mark over the specified one. -/
theorem plane_fibre_span (V : ArithmeticSystem 2 P.star.U.H n)
    (g : Pass P'.star.U.H P.star.U.H) (hg : g.toHom = planeStarMap P f P')
    (x : P'.star.U.H.Mark) (h : FibreSpan P.base V (g.lift x)) :
    FibreSpan P'.base (V.pull g) x := by
  have lift (w : P'.star.U.H.Pt) (r : Path (g.pt w) (g.pt w)) (hr : FixedBase P.base.pt r) :
      ∃ q : Path w w, FixedBase P'.base.pt q ∧ q.map g.pt.continuous = r := by
    revert r
    rw [hg]
    exact plane_loop P f P' w
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨r, hr, rfl⟩
  have e := (g.loc_lift x).symm
  obtain ⟨q, hq, he⟩ := lift _ _ (fixed_cast hr e e)
  refine ⟨q, hq, ?_⟩
  unfold loopMatrix
  congr 2
  apply V.pull_betti
  rw [← Path.Homotopic.Quotient.mk_map, he, Path.Homotopic.Quotient.mk_cast]
  exact Path.Homotopic.Quotient.cast_heq ..

/-- Choose the pass on the punctured chart through the mark witnessing
the span. The only surjectivity needed is on the base. -/
theorem exists_plane_pass (f : Pass B.H S.H)
    (P' : PlaneChart B (f.ψ ∘ z) (MvPolynomial.map f.ψ F))
    (hf : f.ψ.Finite) (he : f.ψ.Etale)
    (V : ArithmeticSystem 2 P.star.U.H n) (s : P.star.U.H.Mark) (hs : FibreSpan P.base V s) :
    ∃ g : Pass P'.star.U.H P.star.U.H, g.toHom = planeStarMap P f.toHom P' ∧
      ∃ t, g.lift t = s ∧ FibreSpan P'.base (V.pull g) t := by
  obtain ⟨a, ha⟩ := S.H.surjective (P.base.pt (P.star.U.H.loc s))
  obtain ⟨b, rfl⟩ := f.onto he hf a
  have h := (f.loc_lift b).symm.trans ha
  obtain ⟨y, _, _, hy⟩ := plane_fibre P f.toHom P' (fun _ : Unit => B.H.loc b)
    (fun _ => P.star.U.H.loc s) continuous_const continuous_const (fun _ => h)
  obtain ⟨t, ht⟩ := P'.star.U.H.surjective (y ())
  obtain ⟨g, hg, ht'⟩ := (planeStarMap P f.toHom P').through t s
    ((congrArg (planeStarMap P f.toHom P').pt ht).trans (hy ()))
  exact ⟨g, hg, t, ht', plane_fibre_span P f.toHom P' V g hg t (by rw [ht']; exact hs)⟩

end SectionConjecture.LogBound.PlaneAnchor
