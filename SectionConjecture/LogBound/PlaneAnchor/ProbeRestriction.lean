import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Operations
import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise

/-!
# Restrictions of one étale class along a closed segment

Let `X` be a separated family of finite type over `S`, let `γ` be a path in `S(ℂ)` on the closed
unit interval, and let `U` be an étale chart of `S` with a continuous lift of `γ`. An étale class
of degree one on `X_U` restricts along the lift to a singular class on every fibre `X_{γ t}`. The
main result, `probe_restriction`, realizes all these classes as the restrictions of a single
singular class on the total space of the family over the segment, both endpoints included. A map
between the end fibres which is compatible with the inclusions into the total space up to homotopy
therefore exchanges the two end restrictions.

This is C2.16, point 4 of the central comparison in the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti PeriodRelations
open scoped unitInterval

namespace ProbeRestriction

/-- The restrictions of an étale class on a chart along a continuous lift of a probe `e` are the
evaluations of one class on that probe. The probe may be any space, and the family any cell. -/
theorem exists_probe_relEB [ZigComparison] {S : Scheme.{0}} {A : Cell (SFT S)}
    (U : S.EtChart) (q : U.left ⟶ Sp ℚ) [IsSFT q] {m : ℕ} {i : ℤ}
    (a : (A.bch U.hom).Het (ZMod m) i) {T : Type} [TopologicalSpace T] (e : C(T, S.pt ℂ))
    (l : ∀ t, (Arch.toGeomPt (e t)).Lift U.hom)
    (hl : Continuous (fun t => (⟨(l t).hom⟩ : U.left.pt ℂ))) :
    ∃ b : A.probeB e (ZMod m) i, ∀ t,
      A.relEB (ZMod m) i (e t) (Cell.chartHet U a (Arch.toGeomPt (e t)) (l t)) =
        A.evB (ZMod m) i e t rfl b := by
  let d : C(T, U.left.pt ℂ) := ⟨_, hl⟩
  have hd (t) : U.hom.pt (d t) = e t := Scheme.pt.ext (l t).fac
  obtain ⟨b, hb⟩ := Cell.exists_probe_EB q d (Sp.pt (algebraMap ℚ ℂ))
    (fun _ => Function.LeftInverse.injective Sp.pt_toRingHom (Subsingleton.elim ..)) a
  obtain ⟨b, rfl⟩ := ((A.isCart_bc _).bijective_probePull (ZMod m) i hd).surjective b
  refine ⟨b, fun t => ((A.isCart_bc _).bijective_pullB (ZMod m) i (hd t)).injective ?_⟩
  exact ((A.isCart_bc _).relEB_germ (l t) (Cell.pt_idC (d t)) (hd t) a).trans
    ((hb t).symm.trans ((A.bc _).evB_probePull (ZMod m) i hd t rfl rfl (hd t) b))

end ProbeRestriction

/-- A single étale chart class gives one Betti class on the whole closed
segment. A homotopy in that total space identifies the restriction at
the smooth endpoint with pullback from the central endpoint. -/
theorem probe_restriction [ZigComparison] {S : Scheme.{0}} (X : SFT S)
    (U : S.EtChart) (q : U.left ⟶ Sp ℚ) [IsSFT q]
    (γ : C(I, S.pt ℂ))
    (l : ∀ t, (Arch.toGeomPt (γ t)).Lift U.hom)
    (hl : Continuous (fun t => (⟨(l t).hom⟩ : U.left.pt ℂ)))
    (m : ℕ) (a : ((Cell.single X).bch U.hom).Het (ZMod m) 1) :
    let v : ∀ t : I, cohom (ZMod m) (X.pt (γ t)) 1 := fun t =>
      Cell.singleB (γ t) (ZMod m) 1 X
        ((Cell.single X).relEB (ZMod m) 1 (γ t)
          (Cell.chartHet (A := Cell.single X) U a (Arch.toGeomPt (γ t)) (l t)))
    ∃ z : cohom (ZMod m) (Tame.Total X γ) 1,
      (∀ t, pullH (ZMod m) (Tame.includeFiber X γ t) 1 z = v t) ∧
      ∀ c : C(X.pt (γ 1), X.pt (γ 0)),
        (Tame.includeFiber X γ 1).Homotopic ((Tame.includeFiber X γ 0).comp c) →
        v 1 = pullH (ZMod m) c 1 (v 0) := by
  intro v
  obtain ⟨b, hb⟩ := ProbeRestriction.exists_probe_relEB (A := Cell.single X) U q a γ l hl
  have hz (t : I) : pullH (ZMod m) (Tame.includeFiber X γ t) 1
      (Cell.singleS (SFT.anProbe γ) (ZMod m) 1 X b) = v t :=
    (Tame.single_ev X γ t b).symm.trans (congrArg (Cell.singleB (γ t) (ZMod m) 1 X) (hb t).symm)
  refine ⟨Cell.singleS (SFT.anProbe γ) (ZMod m) 1 X b, hz, fun c hc => ?_⟩
  rw [← hz 1, ← hz 0, pullH_eq_of_homotopic (ZMod m) hc, pullH_comp_apply]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
