import SectionConjecture.LogBound.SeedEstimates.RegularOriginMarks
import SectionConjecture.LogBound.SeedEstimates.RetainedOrigins

/-!
# Simultaneous origins after finite descent

Trmark 45–62 and 163–220. First put the two sections on the
final ring. A map from the initial Hall to the original open
is unnecessary. At a fixed place the abelian point is common,
even if two lifts read different marks of the same desk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical PeriodBounds MarkedSystems TorusCharts AbelianPanel Filter

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {W : Vertical.Universal G n}
    (U : ScalarOpen W.family) {O : OriginChart G} {T : W.family.B k} {a : U.At T}
    {S : W.family.Normalized O} (P : (U.atCentre a).Pullback S)
    {H : Hall} {Y : AGp (Sp H.E)} {E : Y.VecExt} {u : Sp k ⟶ Sp H.E}
    {K : IntermediateField ℚ ℂ} {D : Desk K} [AGp.ExpTheory]

variable {A : Type} [CommRing A] (b : AGp.Cart u W.E.total E.total)
    (f : H.A →+* A) (g : Localization.Away U.h →+* A)
    (h : (Sp.pt (algebraMap H.E H.A)).map f =
      u.pt ((Vertical.base k (Localization.Away U.h)).map g))
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hz : E.total.map f h Z = b.pt rfl (W.E.total.map g rfl U.openSection))

include P hz in
omit [AGp.ExpTheory] [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- All marks lying above the same place at the centre specialize to
the same torsion point. The hypothesis `hz` is a section comparison
on the common ring as supplied by `section_at_spread`. -/
theorem common_mark_on_spread (x : A →+* k)
    (hx : x.comp g = (U.atCentre a).centre.toRingHom) (ψ : k →+* ℂ)
    (o : H.Mark) (read : H.eval o = (ψ.comp x).comp f) :
    ∃ e : u.pt ((Vertical.base k k).map ψ) = AbelianPanel.base H,
      atMark E.total Z o = b.pt e (W.E.total.map ψ rfl T) := by
  have hx₀ := isUnit_iff_ne_zero.mpr P.regular
  have ce : x.comp g = (U.commonEval P O.origin hx₀).toRingHom :=
    hx.trans (congrArg AlgHom.toRingHom P.centre.symm)
  have ground := AbelianPanel.map_eval o
  rw [read, ← Scheme.pt.map_map, h, ← Scheme.pt.pt_map,
    Scheme.pt.map_map, RingHom.comp_assoc, ce, ← Scheme.pt.map_map, base_map] at ground
  refine ⟨ground, ?_⟩
  have point := U.commonEval_openSection P O.origin hx₀
  rw [S.zero, add_zero] at point
  rw [← point]
  change _ = b.pt ground (W.E.total.map ψ rfl (W.E.total.map
    (U.commonEval P O.origin hx₀).toRingHom (base_map _) U.openSection))
  have he : (ψ.comp x).comp g = ψ.comp (U.commonEval P O.origin hx₀).toRingHom := by
    rw [RingHom.comp_assoc, ce]
  have hf : ((Vertical.base k (Localization.Away U.h)).map g).map (ψ.comp x) =
      (Vertical.base k k).map ψ := by
    rw [Scheme.pt.map_map, he, ← Scheme.pt.map_map, base_map]
  have hs : (Vertical.base k (Localization.Away U.h)).map ((ψ.comp x).comp g) =
      (Vertical.base k k).map ψ := by
    rw [← Scheme.pt.map_map, hf]
  erw [AGp.map_map, ← AGp.map_congr (G := W.E.total) (h := hs) he,
    ← AGp.map_map g rfl (ψ.comp x) hf,
    AGp.Cart.pt_map b rfl ground _ _ (by
      rw [← h, Scheme.pt.map_map, ← read, AbelianPanel.map_eval]), ← hz, AGp.map_map]
  exact DFunLike.congr_fun (AGp.map_congr (G := E.total) (h := AbelianPanel.map_eval o) read) Z


variable [StronglyLocallyContractibleSpace D.Pt] [ConnectedSpace D.Pt]

include P hz in
omit [AGp.ExpTheory] in
set_option maxHeartbeats 400000 in
/-- One finite list of actual desk marks for all embeddings. Each
embedding uses the mark of the distinguished point. The other points
have the same section value under that embedding. -/
theorem regular_spread_origins
    (L : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hL : ∀ o, E.total.exp (AbelianPanel.base H) (L o) = atMark E.total Z o)
    (r : Pass D H) (δ : D.A →+* A) (fixed : δ.comp r.ψ = f)
    (test : D.A) {I : Type} (x : I → A →+* k) (i₀ : I)
    (reg : x i₀ (δ test) ≠ 0)
    (project : ∀ i, (x i).comp g = (U.atCentre a).centre.toRingHom)
    (valid : (k →+* ℂ) → Prop) (existsPlace : ∃ ψ, valid ψ)
    (ground : ∀ ψ, valid ψ → ∀ i, OverGround D (ψ.comp ((x i).comp δ)))
    (N : ℕ) (ht : N • T = 0) :
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (o : J → D.Mark),
      (∀ j, D.eval (o j) test ≠ 0 ∧ N • E.total.exp (AbelianPanel.base H) (L (r.lift (o j))) = 0 ∧
        ∃ ψ, valid ψ ∧ OverGround D (ψ.comp ((x i₀).comp δ)) ∧ D.eval (o j) = ψ.comp ((x i₀).comp δ)) ∧
      ∀ ψ, valid ψ → ∃ j, D.eval (o j) = ψ.comp ((x i₀).comp δ) ∧
        (∀ i, OverGround D (ψ.comp ((x i).comp δ))) ∧
        ∀ (i : I) (y : D.Mark), D.eval y = ψ.comp ((x i).comp δ) →
          E.total.exp (AbelianPanel.base H) (L (r.lift (o j))) = atMark E.total Z (r.lift y) := by
  refine regular_origin_marks L hL r test (fun i => (x i).comp δ) i₀ reg
    valid existsPlace N ?_
  intro ψ hψ
  have read (i : I) (o : D.Mark) (e : D.eval o = ψ.comp ((x i).comp δ)) :
      H.eval (r.lift o) = (ψ.comp (x i)).comp f := by
    rw [r.eval_lift, e, ← fixed]
    rfl
  obtain ⟨o, ho⟩ := D.toHall.surjective
    (⟨ψ.comp ((x i₀).comp δ), ground ψ hψ i₀⟩ : D.Pt)
  have e₀ : D.eval o = ψ.comp ((x i₀).comp δ) :=
    congrArg (fun p : D.Pt => p.toRingHom) ho
  obtain ⟨e, point⟩ :=
    common_mark_on_spread U P b f g h Z hz (x i₀) (project i₀) ψ _ (read i₀ o e₀)
  refine ⟨L (r.lift o), ?_, ground ψ hψ, ?_⟩
  · rw [hL, point, ← map_nsmul]
    let m : W.E.total.pt (Vertical.base k k) →+ W.E.total.pt ((Vertical.base k k).map ψ) :=
      W.E.total.map ψ rfl
    have kill := (map_nsmul m N T).symm.trans ((congrArg m ht).trans (map_zero m))
    exact (congrArg (b.pt e) kill).trans (map_zero (b.pt e))
  · intro i y ey
    obtain ⟨_, val⟩ :=
      common_mark_on_spread U P b f g h Z hz (x i) (project i) ψ _ (read i y ey)
    exact ((hL _).trans point).trans val.symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
