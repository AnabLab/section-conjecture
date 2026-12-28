import SectionConjecture.LogBound.SeedEstimates.DormantKernel
import SectionConjecture.LogBound.RankTests.Cuts

/-!
# Ranks after imposing a fixed equation on the target

Compare the dimensions of the whole step and its image by the equation
matrix. A period preserving its kernel transports this calculation to
Betti coordinates. Both central flags use the same argument.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function Module SeedCategory.Pivot
open FlagInterpolation (push)
open scoped LaurentSeries

variable {R I J : Type} [CommRing R] [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
private theorem ordinary_ranks (U : DormantFamily R I)
    (h : FiniteSteps (dormantSeries U) ∧ ∀ j, HasColumns (dormantSeries U) j)
    {K : Type} [Field K] (π : R →+* K) (hπ : Injective π) :
    ∃ e : R, π e ≠ 0 ∧ ∀ v w : R →+* ℂ, v e ≠ 0 → w e ≠ 0 → ∀ r,
      finrank ℂ (U ℂ v r) = finrank ℂ (U ℂ w r) := by
  obtain ⟨e, he, rank⟩ := h.1.rank_open h.2 π hπ
  refine ⟨e, he, fun v w hv hw r => ?_⟩
  have left := finrank_vecSpan (algebraMap ℂ ℂ⸨X⸩) (U ℂ v r)
  have right := finrank_vecSpan (algebraMap ℂ ℂ⸨X⸩) (U ℂ w r)
  exact left.symm.trans (((rank v hv r).trans (rank w hw r).symm).trans right)

omit [DecidableEq I] in
private theorem kernel_ranks (U : DormantFamily R I)
    (h : FiniteSteps (dormantSeries U) ∧ ∀ j, HasColumns (dormantSeries U) j)
    (A : Matrix J I R) {K : Type} [Field K] (π : R →+* K) (hπ : Injective π) :
    ∃ e : R, π e ≠ 0 ∧ ∀ v w : R →+* ℂ, v e ≠ 0 → w e ≠ 0 → ∀ r,
      finrank ℂ (U ℂ v r ⊓ LinearMap.ker (A.map v).mulVecLin : Submodule ℂ (I → ℂ)) =
      finrank ℂ (U ℂ w r ⊓ LinearMap.ker (A.map w).mulVecLin : Submodule ℂ (I → ℂ)) := by
  let V : DormantFamily R J := fun L _ ψ => (U L ψ).map (A.map ψ)
  have cols : FiniteSteps (dormantSeries V) ∧ ∀ j, HasColumns (dormantSeries V) j := by
    have eq : dormantSeries V = fun (L : Type) [Field L] (ψ : R →+* L) =>
        (dormantSeries U L ψ).map (castL (A.map ψ)) := by
      funext L _ ψ
      exact ModuleFlag.scale_map (algebraMap L L⸨X⸩) (U L ψ) (A.map ψ)
    rw [eq]
    exact ⟨h.1.map A, fun r => (h.2 r).map A⟩
  obtain ⟨x, hx, f⟩ := ordinary_ranks U h π hπ
  obtain ⟨y, hy, g⟩ := ordinary_ranks V cols π hπ
  refine ⟨x * y, by rw [_root_.map_mul]; exact mul_ne_zero hx hy, fun v w hv hw r => ?_⟩
  rw [_root_.map_mul, mul_ne_zero_iff] at hv hw
  have total := f v w hv.1 hw.1 r
  have image : finrank ℂ ((U ℂ v r).map (A.map v).mulVecLin) =
      finrank ℂ ((U ℂ w r).map (A.map w).mulVecLin) := g v w hv.2 hw.2 r
  have a := RankTests.rank_loss (U ℂ v r) (A.map v).mulVecLin
  have b := RankTests.rank_loss (U ℂ w r) (A.map w).mulVecLin
  omega

private theorem rank_push_inf (g : GL I ℂ) (L : Submodule ℂ (I → ℂ))
    (stable : ∀ x ∈ L, g.val *ᵥ x ∈ L) (U : ModuleFlag ℂ I) (r : ℤ) :
    finrank ℂ (push g.val U r ⊓ L : Submodule ℂ (I → ℂ)) =
      finrank ℂ (U r ⊓ L : Submodule ℂ (I → ℂ)) := by
  have inj : Injective g.val.mulVecLin := (mbij_gl g).injective
  have eq : L.map g.val.mulVecLin = L := by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (Submodule.equivMapOfInjective g.val.mulVecLin inj L).finrank_eq.symm
    rintro _ ⟨x, hx, rfl⟩
    exact stable x hx
  have e := (Submodule.equivMapOfInjective g.val.mulVecLin inj (U r ⊓ L)).finrank_eq.symm
  rw [Submodule.map_inf _ inj, eq] at e
  exact e

namespace Ordinary.CentralPlan

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {X : Panel 2 D.1 I} {F : ModuleFlag K I}

set_option maxHeartbeats 400000 in
/-- A de Rham witness for the Hodge flag also works before pulling back
by a map with identity de Rham matrix. Strictness is needed only on the
Betti side. -/
private theorem dormant_preimage {Y : Panel 2 D.1 I} (f : X.Map Y) (hd : f.dR = 1)
    (v : EmbeddingReturn D.1) (U : ModuleFlag ℂ I)
    (read : push (Y.P v.y).val U = (v.shot Y).M.F) :
    quiescent (v.shot X).H = push (X.P v.y).val U := by
  have mono : Injective f.β.mulVec := by
    apply (f.dR_inj D.1.val).mpr
    rw [hd, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
    intro x y h
    simpa only [one_mulVec] using h
  have sq : push (X.P v.y).val (U.comap (f.dR.map (D.1.eval v.y))) =
      ModuleFlag.comap (f.β.map (algebraMap ℚ ℂ)) (push (Y.P v.y).val U) :=
    funext fun j => msq_glSub_comap (f.comm v.y).symm _
  rw [hd, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
    ModuleFlag.comap_one, read] at sq
  have strict : ModuleFlag.comap (f.β.map (algebraMap ℚ ℂ)) (v.shot Y).M.F =
      (v.shot X).M.F := funext fun j =>
    (f.morph v.y).triple.strictF_inj (X.fiber v.y).opposed (Y.fiber v.y).opposed
      ((injective_mulVec_map_iff ..).mpr mono) j
  rw [PointComparison.H, quiescent_mu]
  exact (sq.trans strict).symm

set_option maxHeartbeats 400000 in
/-- Choose the open in the original de Rham coordinates. Only the
periods of the eventual panel have to preserve the cut. -/
theorem target_ranks_before_map (p : CentralPlan ok D X F s) (charts : s.ReturnCharts)
    (A : Matrix J I D.1.A) (L : Submodule ℂ (I → ℂ))
    (eq : ∀ z, LinearMap.ker (A.map (D.1.eval z)).mulVecLin = L) :
    ∃ e : D.1.A, e ≠ 0 ∧
      ∀ {Y : Panel 2 D.1 I} (f : Y.Map X), f.dR = 1 → ∀ q : CentralPlan ok D Y F s,
      (∀ φ : D.1.A →+* ℂ, q.evaluate φ = p.evaluate φ) →
      (∀ z, ∀ x ∈ L, (Y.P z).val *ᵥ x ∈ L) →
      ∀ v w : EmbeddingReturn D.1, D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 → ∀ r,
      finrank ℂ (push (Y.P v.y).val (q.evaluate (D.1.eval v.y)) r ⊓ L : Submodule ℂ (I → ℂ)) =
      finrank ℂ (push (Y.P w.y).val (q.evaluate (D.1.eval w.y)) r ⊓ L : Submodule ℂ (I → ℂ)) ∧
      finrank ℂ (quiescent (v.shot Y).H r ⊓ L : Submodule ℂ (I → ℂ)) =
      finrank ℂ (quiescent (w.shot Y).H r ⊓ L : Submodule ℂ (I → ℂ)) := by
  let U : DormantFamily D.1.A I := fun _ _ ψ => p.evaluate ψ
  obtain ⟨x, hx, active⟩ := kernel_ranks U
    (p.columns (fun u hu => (charts u hu).some.onChart)) A D.1.val D.1.inj
  obtain ⟨V, cols, hV⟩ := p.dormantColumns charts
  obtain ⟨y, hy, dormant⟩ := kernel_ranks V cols A D.1.val D.1.inj
  refine ⟨x * y, mul_ne_zero (ne_zero_of_map hx) (ne_zero_of_map hy), ?_⟩
  intro Y f hd q ev stable v w hv hw r
  have idle (u : EmbeddingReturn D.1) :
      quiescent (u.shot Y).H = push (Y.P u.y).val (V ℂ (D.1.eval u.y)) :=
    dormant_preimage f hd u _ (hV u)
  rw [_root_.map_mul, mul_ne_zero_iff] at hv hw
  have a := active (D.1.eval v.y) (D.1.eval w.y) hv.1 hw.1 r
  have b := dormant (D.1.eval v.y) (D.1.eval w.y) hv.2 hw.2 r
  rw [eq, eq] at a b
  rw [idle v, idle w]
  constructor
  · rw [rank_push_inf (Y.P v.y) L (stable v.y), rank_push_inf (Y.P w.y) L (stable w.y),
      ev (D.1.eval v.y), ev (D.1.eval w.y)]
    exact a
  · rw [rank_push_inf (Y.P v.y) L (stable v.y), rank_push_inf (Y.P w.y) L (stable w.y)]
    exact b

set_option maxHeartbeats 400000 in
/-- A cut preserved by the target periods has constant intersection
dimensions on one principal open, before any lifts are selected. -/
theorem target_ranks_open (p : CentralPlan ok D X F s) (charts : s.ReturnCharts)
    (A : Matrix J I D.1.A) (L : Submodule ℂ (I → ℂ))
    (eq : ∀ z, LinearMap.ker (A.map (D.1.eval z)).mulVecLin = L)
    (stable : ∀ z, ∀ x ∈ L, (X.P z).val *ᵥ x ∈ L) :
    ∃ e : D.1.A, e ≠ 0 ∧ ∀ v w : EmbeddingReturn D.1,
      D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 → ∀ r,
      finrank ℂ (push (X.P v.y).val (p.evaluate (D.1.eval v.y)) r ⊓ L : Submodule ℂ (I → ℂ)) =
      finrank ℂ (push (X.P w.y).val (p.evaluate (D.1.eval w.y)) r ⊓ L : Submodule ℂ (I → ℂ)) ∧
      finrank ℂ (quiescent (v.shot X).H r ⊓ L : Submodule ℂ (I → ℂ)) =
      finrank ℂ (quiescent (w.shot X).H r ⊓ L : Submodule ℂ (I → ℂ)) := by
  obtain ⟨e, he, work⟩ := p.target_ranks_before_map charts A L eq
  exact ⟨e, he, work (Panel.Map.id X) rfl p (fun _ => rfl) stable⟩

end Ordinary.CentralPlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
