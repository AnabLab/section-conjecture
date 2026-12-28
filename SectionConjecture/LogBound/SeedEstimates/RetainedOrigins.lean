import SectionConjecture.LogBound.SeedEstimates.RetainedGround
import SectionConjecture.LogBound.TorusCharts.CommonSection
import SectionConjecture.LogBound.TorusCharts.CentredSpread
import SectionConjecture.LogBound.AbelianPanel.ShiftedGrowth

/-!
# Finitely many reference logarithms after choosing the torsion centre

The actual place need only agree with the desk on its constant field.
Choose one auxiliary origin lift, and retain every possible evaluation
of that lift on the desk. Each one gives a torsion point on the panel.
On the selected scales its reference logarithm works for the entire
origin fibre, independently of the incoming and outgoing paths.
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

include P in
set_option maxHeartbeats 400000 in
private theorem origin_lattice
    (b : AGp.Cart u W.E.total E.total)
    (f : H.A →+* Localization.Away U.h)
    (h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt (Vertical.base k (Localization.Away U.h)))
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hz : E.total.map f h Z = b.pt rfl U.openSection)
    {N : ℕ} (hn : 0 < N) (ht : N • T = 0)
    (L : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hL : ∀ o, E.total.exp (AbelianPanel.base H) (L o) = atMark E.total Z o)
    (ψ : k →+* ℂ) (o : H.Mark)
    (read : H.eval o = ψ.comp ((U.atCentre a).centre.toRingHom.comp f)) :
    L o ∈ E.total.latticeQ (AbelianPanel.base H) ∧
      N • E.total.exp (AbelianPanel.base H) (L o) = 0 := by
  have hx := isUnit_iff_ne_zero.mpr P.regular
  have ce : U.commonEval P O.origin hx = (U.atCentre a).centre := P.centre
  have eq : H.eval o = (ψ.comp (U.commonEval P O.origin hx).toRingHom).comp f := by
    rw [ce]
    exact read
  have ground := U.commonEval_ground (s := (Vertical.base k k).map ψ) P O.origin hx f h ψ rfl o eq
  have point := U.openSection_common P O.origin hx b ground f h Z hz ψ rfl o eq
  rw [S.zero, add_zero] at point
  suffices htors : N • E.total.exp (AbelianPanel.base H) (L o) = 0 from
    ⟨torsion_lattice E hn htors, htors⟩
  rw [hL, point, ← map_nsmul]
  let g : W.E.total.pt (Vertical.base k k) →+ W.E.total.pt ((Vertical.base k k).map ψ) :=
    W.E.total.map ψ rfl
  have kill := (map_nsmul g N T).symm.trans ((congrArg g ht).trans (map_zero g))
  exact (congrArg (b.pt ground) kill).trans (map_zero (b.pt ground))

include P in
set_option maxHeartbeats 400000 in
/-- Take I to be the origin fibre and `v x := x.toRingHom.comp ι`.
The projection is projected_origin_eval. The last implication is the
fixed-origin input in retained_tape_pair for the actual retained place. -/
theorem finite_reference_origins
    (b : AGp.Cart u W.E.total E.total)
    (f : H.A →+* Localization.Away U.h)
    (h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt (Vertical.base k (Localization.Away U.h)))
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hz : E.total.map f h Z = b.pt rfl U.openSection)
    {N : ℕ} (hn : 0 < N) (ht : N • T = 0)
    (L : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hL : ∀ o, E.total.exp (AbelianPanel.base H) (L o) = atMark E.total Z o)
    (r : Pass D H) {I : Type} (v : I → D.A →+* k) (x₀ : I)
    (project : ∀ (x : I) (ψ : k →+* ℂ) (o : D.Mark), D.eval o = ψ.comp (v x) →
      H.eval (r.lift o) = ψ.comp ((U.atCentre a).centre.toRingHom.comp f)) :
    ∃ roots : Set (E.total.Lie (AbelianPanel.base H)), roots.Finite ∧
      (∀ L₀ ∈ roots, L₀ ∈ E.total.latticeQ (AbelianPanel.base H) ∧
        N • E.total.exp (AbelianPanel.base H) L₀ = 0) ∧
      ∀ (ν : ℕ → k →+* ℂ) (ultra : Ultrafilter ℕ),
        (∀ᶠ i in ultra.toFilter, OverGround D ((ν i).comp (v x₀))) →
        ∃ L₀ ∈ roots, ∀ᶠ i in ultra.toFilter, ∀ (x : I) (o : D.Mark),
          D.eval o = (ν i).comp (v x) →
          E.total.exp (AbelianPanel.base H) L₀ = atMark E.total Z (r.lift o) := by
  let V := (Set.range fun ψ : k →+* ℂ => ψ.comp (v x₀)) ∩ {q | OverGround D q}
  have fin : V.Finite := (finite_desk_places (D := D) (v x₀)).inter_of_left _
  letI : Finite V := fin.to_subtype
  have lift (q : V) : ∃ o : D.Mark, D.eval o = q.val := by
    obtain ⟨o, ho⟩ := D.toHall.surjective (⟨q.val, q.property.2⟩ : D.Pt)
    exact ⟨o, congrArg (fun p : D.Pt => p.toRingHom) ho⟩
  choose t htEval using lift
  refine ⟨Set.range (fun q : V => L (r.lift (t q))), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨ψ, hψ⟩ := q.property.1
    exact origin_lattice U P b f h Z hz hn ht L hL ψ _
      (project x₀ ψ _ ((htEval q).trans hψ.symm))
  · intro ν ultra ground
    have use : ∀ᶠ i in ultra.toFilter, ∃ q ∈ V, (ν i).comp (v x₀) = q :=
      ground.mono fun i hi => ⟨_, ⟨⟨ν i, rfl⟩, hi⟩, rfl⟩
    obtain ⟨q, hq, same⟩ := (Ultrafilter.eventually_exists_mem_iff fin).mp use
    let z : V := ⟨q, hq⟩
    refine ⟨L (r.lift (t z)), ⟨z, rfl⟩, ?_⟩
    filter_upwards [same] with i hi
    intro x o read
    have eq := (project x₀ (ν i) (t z) ((htEval z).trans hi.symm)).trans
      (project x (ν i) o read).symm
    exact (hL _).trans (DFunLike.congr_fun
      (AGp.map_congr (G := E.total) (h := map_eval (r.lift (t z)))
        (h' := map_eval (r.lift o)) eq) Z)

variable {K₀ K₁ : Type} [Field K₀] [Field K₁]
    [Algebra (MvPolynomial (Fin n) U.C.R) K₀] [Algebra K₀ K₁] {M : ℕ}

set_option maxHeartbeats 400000 in
/-- Application to the original model and the smaller open of the
spread. The overlap is Centre.level_overlap and the compatibility
is ScalarOpen.tape_chart. No new model is chosen after restriction. -/
theorem centre_reference_origins
    (S₀ : W.family.Normalized O) (B : Centre U M K₀ K₁) (x₀ : B.Fibre)
    (b : AGp.Cart u W.E.total E.total) (f : H.A →+* Localization.Away U.h)
    (h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt (Vertical.base k (Localization.Away U.h)))
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hz : E.total.map f h Z = b.pt rfl U.openSection)
    (L : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hL : ∀ o, E.total.exp (AbelianPanel.base H) (L o) = atMark E.total Z o)
    (r : Pass D H) (ι : D.A →+* B.ring) (g : Localization.Away B.chart.h →+* ℂ)
    (compat : ∀ z, g (IsLocalization.Away.awayToAwayRight
      (P := Localization.Away (U.h * B.M.b)) U.h B.M.b (f z)) =
      (D.val (r.ψ z)).val)
    (overlap : ∀ x y, g x = (D.val y).val → algebraMap (Localization.Away B.chart.h) B.ring x = ι y) :
    ∃ roots : Set (E.total.Lie (AbelianPanel.base H)), roots.Finite ∧
      (∀ L₀ ∈ roots, L₀ ∈ E.total.latticeQ (AbelianPanel.base H) ∧
        B.multiple • E.total.exp (AbelianPanel.base H) L₀ = 0) ∧
      ∀ (ν : ℕ → k →+* ℂ) (ultra : Ultrafilter ℕ),
        (∀ᶠ i in ultra.toFilter, OverGround D ((ν i).comp (x₀.toRingHom.comp ι))) →
        ∃ L₀ ∈ roots, ∀ᶠ i in ultra.toFilter, ∀ (x : B.Fibre) (o : D.Mark),
          D.eval o = (ν i).comp (x.toRingHom.comp ι) →
          E.total.exp (AbelianPanel.base H) L₀ = atMark E.total Z (r.lift o) := by
  let q : MvPolynomial (Fin n) U.C.R →ₐ[k] k := TorusCharts.evaluate B.regular.χ (U.t.values B.T)
  have hu : q (U.h * B.M.b) ≠ 0 := B.regular.regular
  have old : q U.h ≠ 0 := by
    rw [map_mul] at hu
    exact (mul_ne_zero_iff.mp hu).1
  let a₀ : U.At B.T := ⟨B.regular.χ, B.regular.point, old⟩
  let j : Localization.Away U.h →+* Localization.Away (U.h * B.M.b) :=
    IsLocalization.Away.awayToAwayRight U.h B.M.b
  have ce : B.chart.centre.toRingHom.comp j = (U.atCentre a₀).centre.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers U.h)
    apply RingHom.ext
    intro w
    have he := IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away U.h)
      (P := Localization.Away (U.h * B.M.b)) U.h B.M.b w
    refine (congrArg B.chart.centre.toRingHom he).trans ?_
    exact (Division.Fractions.lift_apply (U.h * B.M.b) q (isUnit_iff_ne_zero.mpr hu) w).trans
      (Division.Fractions.lift_apply U.h q (isUnit_iff_ne_zero.mpr old) w).symm
  obtain ⟨P₀⟩ := (U.atCentre a₀).pullback S₀
  refine finite_reference_origins U P₀ b f h Z hz B.pos B.torsion L hL r
    (fun x : B.Fibre => x.toRingHom.comp ι) x₀ ?_
  intro x ψ o read
  rw [r.eval_lift, read]
  apply RingHom.ext
  intro z
  change ψ (x (ι (r.ψ z))) = ψ ((U.atCentre a₀).centre (f z))
  apply congrArg ψ
  exact (congrArg x (overlap _ _ (compat z)).symm).trans
    ((x.commutes (j (f z))).trans (RingHom.congr_fun ce (f z)))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
