import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
import SectionConjecture.LogBound.PlaneAnchor.SweptMark

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

/-- A surface over a path of marks carries common complex cohomology classes.
The included slices need not exhaust the total space. -/
theorem surface_mark {H : Hall} {n : Type} {X : SchFT H.A}
    (m : Marking H n (Cell.single X) 1) (a : C(I, H.Mark))
    {B : Type} [TopologicalSpace B] (time : C(B, I))
    (F : C(B, X.X.pt ℂ)) (base : ∀ u, X.π.pt (F u) = H.seat (H.loc (a (time u))))
    (Y : I → Type) [∀ t, TopologicalSpace (Y t)] (j : ∀ t, C(Y t, B))
    (f : ∀ t, C(Y t, X.pt (H.seat (H.loc (a t)))))
    (atTime : ∀ t u, time (j t u) = t) (comm : ∀ t u, F (j t u) = (f t u).val) :
    ∃ w : n → cohom ℂ B 1, ∀ t k,
      (pull ℂ (f t)).H 1 (Cell.singleB _ ℂ 1 X
        ((Cell.single X).castB (H.seat (H.loc (a t))) 1 ℚ ℂ (m.b (a t) k))) =
      (pull ℂ (j t)).H 1 (w k) := by
  let γ := (H.seat.comp H.loc).comp a
  let G : C(B, PeriodRelations.Tame.Total X γ) :=
    ⟨fun u => ⟨(F u, time u), base u⟩,
      (F.continuous.prodMk time.continuous).subtype_mk _⟩
  choose z hz using m.flat a
  let v (k : n) := Cell.singleS (SFT.anProbe γ) ℚ 1 X (z k)
  refine ⟨fun k => pullH ℂ G 1 (extendH ℚ ℂ _ 1 (v k)), fun t k => ?_⟩
  have slice : (PeriodRelations.Tame.includeFiber X γ t).comp (f t) = G.comp (j t) := by
    ext u
    exact Subtype.ext (Prod.ext (comm t u).symm (atTime t u).symm)
  have ev : Cell.singleB _ ℚ 1 X (m.b (a t) k) =
      pullH ℚ (PeriodRelations.Tame.includeFiber X γ t) 1 (v k) := by
    rw [← hz k t]
    exact PeriodRelations.Tame.single_ev (R := ℚ) (i := 1) X γ t (z k)
  rw [Cell.singleB_castB, ev, extendH_pullH, ← pullH_apply, ← pullH_apply,
    ← pullH_comp_apply, ← pullH_comp_apply, slice]

end SectionConjecture.LogBound.PlaneAnchor.Comb
