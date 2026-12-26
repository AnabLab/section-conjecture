import SectionConjecture.LogBound.AbelianPanel.Comparison
import SectionConjecture.LogBound.AbelianPanel.Fibre

/-!
# Hodge coordinates of invariant differentials

The absolute first Hodge step is spanned by the period vectors of invariant
differentials. On the relative side the same forms, lifted with zero boundary
component, give vectors of the first Hodge step at every mark.
-/
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Geo Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)}
    {Ω : GL ι ℂ} {N : MHS ι}

/-- The Betti coordinates of a de Rham class are obtained by applying the
period matrix to its extended coefficients. -/
lemma absolute_period_coordinates (ho : FitsPeriod (base H) a d Ω)
    (x : (single G.alg).HD 1) (c : ι → H.E)
    (hc : ∑ j, c j • (single G.alg).fromN 1 (d j) = x) :
    betti a (Ω.val *ᵥ fun j => algebraMap H.E ℂ (c j)) =
      (single G.alg).period (algebraMap H.E ℂ) 1 x := by
  have := Geo.Comparison.assembled
  have hp := FitsPeriod.expresses (s := algebraMap H.E ℂ) (b := a) (d := d) (P := Ω) ho
  refine (hp.mulVec (fun j => algebraMap H.E ℂ (c j))).symm.trans ?_
  simpa only [Function.comp_apply, periodN_field, map_sum, LinearMap.map_smulₛₗ] using
    congrArg ((single G.alg).period (algebraMap H.E ℂ) 1) hc

/-- For an abelian variety the invariant differentials give exactly the
first Hodge step in the absolute Betti coordinates. -/
theorem absolute_F_one (h : G.AbVar) (ho : FitsPeriod (base H) a d Ω)
    (hn : FitsMHS (base H) a N)
    (s : Dual H.E G.ratLie → ι → H.E)
    (hs : ∀ φ, ∑ j, s φ j • (single G.alg).fromN 1 (d j) = G.invariantD φ) :
    N.F 1 = Submodule.span ℂ (Set.range fun φ =>
      Ω.val *ᵥ fun j => algebraMap H.E ℂ (s φ j)) := by
  have := Geo.Extraction.assembled
  have := HBFinite.assembled
  have hm := (hn (algebraMap H.E ℂ) (t := RingHom.id H.E) _
    (hol_pt_comp (RingHom.comp_id (algebraMap H.E ℂ)))
    ((Along.isCart_id (single G.alg)).cast Sp.map_id.symm)).2 1
  rw [Along.pullB_cast_id, LinearMap.id_comp] at hm
  let v (φ : Dual H.E G.ratLie) := Ω.val *ᵥ fun j => algebraMap H.E ℂ (s φ j)
  have e : betti a ∘ v = (single G.alg).period (algebraMap H.E ℂ) 1 ∘ G.invariantD :=
    funext fun φ => absolute_period_coordinates ho _ (s φ) (hs φ)
  have im : (Submodule.span ℂ (Set.range v)).map (betti a) =
      (single G.alg).F (algebraMap H.E ℂ) 1 1 := by
    rw [Submodule.map_span, ← Set.range_comp, e, Set.range_comp, Cell.F,
      ← h.range_invariantD (algebraMap H.E ℂ), Submodule.spanMap, LinearMap.coe_range]
  rw [hm, ← im, Submodule.comap_map_eq_of_injective
    (show Function.Injective (betti a) from (cast_basis a).bijective_linearCombination.1)]

namespace Framed

variable {Y : G.pt (Sp.pt (algebraMap H.E H.A))} (F : Framed Y a d)

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms toForm

set_option maxHeartbeats 400000 in
/-- A Betti vector giving the period of the invariant lift lies in the
first Hodge step of the framed panel. -/
theorem mem_F_of_period (hg : G.AbVar) (ℓ : Dual H.E G.ratLie) (v : H.Mark)
    {x : Unit ⊕ ι → ℂ}
    (hx : betti (pt := Sp.pt (H.eval v)) (F.m.b v) x =
      (relative Y).periodN (H.eval v) 1 (relativeInvariant ℓ Y)) :
    x ∈ (F.P.fiber v).F 1 := by
  have := Geo.Comparison.assembled
  let u := fieldAlong Y (H.eval v)
  have h := hol_pt_comp (RingHom.id_comp (H.eval v))
  have hm : FitsMHS (Sp.pt (H.eval v)) (F.m.b v) (F.P.fiber v) := F.frame.mhs v
  rw [((hm (.id ℂ) u h (fieldAlong_isCart Y _)).2 1),
    Submodule.mem_comap, LinearMap.comp_apply, hx, Along.pullB_periodN_complex u]
  exact period_mem_F _ _ _ (relativeInvariant_mem_FD Y (H.eval v) ℓ (RingHom.id ℂ) hg)

/-- Period-matrix coordinates of the invariant lift in the chosen de Rham frame. -/
theorem relativeInvariant_mem_F (hg : G.AbVar) (ℓ : Dual H.E G.ratLie) (v : H.Mark) :
    (F.P.P v).val *ᵥ (fun i => H.eval v (F.c.repr (relativeInvariant ℓ Y) i)) ∈
      (F.P.fiber v).F 1 := by
  apply F.mem_F_of_period hg ℓ v
  have hp := FitsPeriod.expresses (s := H.eval v) (b := F.m.b v) (d := F.c) (P := F.P.P v)
    (F.frame.period v)
  refine (hp.mulVec
    (fun i => H.eval v (F.c.repr (relativeInvariant ℓ Y) i))).symm.trans ?_
  simpa only [map_sum, LinearMap.map_smulₛₗ, Function.comp_apply] using
    congrArg ((relative Y).periodN (H.eval v) 1) (F.c.sum_repr (relativeInvariant ℓ Y))

end Framed

end SectionConjecture.LogBound.AbelianPanel
