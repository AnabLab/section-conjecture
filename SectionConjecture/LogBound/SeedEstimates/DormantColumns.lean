import SectionConjecture.LogBound.SeedEstimates.DormantFrame
import SectionConjecture.LogBound.SeedEstimates.RankOpen
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases

/-!
# Column tests for the dormant tape

Work in de Rham coordinates, then push to the Hodge flag at every
marked point. Strictness of the Betti maps identifies the flags at
each internal vertex. Constant Laurent extension lets us apply the
same rank tests as for the active tape.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function SeedCategory.Pivot
open FlagInterpolation (push push_mul push_pair finrank_push std)
open scoped PowerSeries LaurentSeries

variable {R P I J : Type} [CommRing R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {φ : P → R →+* ℂ}
    {X : P → PointComparison I} {Y : P → PointComparison J}

abbrev DormantFamily (R I : Type) [CommRing R] :=
  ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L I

def dormantSeries (U : DormantFamily R I) : FlagFamily R I :=
  fun L _ ψ => (U L ψ).vecScale (algebraMap L L⸨X⸩)

def DormantColumns (φ : P → R →+* ℂ) (X : P → PointComparison I) : Prop :=
  ∃ U : DormantFamily R I, (FiniteSteps (dormantSeries U) ∧
    ∀ j, HasColumns (dormantSeries U) j) ∧
    ∀ p, push (X p).P.val (U ℂ (φ p)) = (X p).M.F

theorem DormantFrame.columns (h : DormantFrame φ X) : DormantColumns φ X := by
  obtain ⟨A, d, a⟩ := h
  let U : DormantFamily R I := fun _ _ ψ => framed (A.val.map ψ) d
  have fuel : OrdinaryFuel (dormantSeries U) := by
    refine ⟨GeneralLinearGroup.map (PowerSeries.C : R →+* R⟦X⟧) A, d, fun {L} _ ψ => ?_⟩
    change (framed (A.val.map ψ) d).vecScale (algebraMap L L⸨X⸩) =
      framed (spec ψ (A.val.map (PowerSeries.C : R →+* R⟦X⟧))) d
    rw [ModuleFlag.scale_frame]
    apply congrArg (fun M => framed M d)
    apply Matrix.ext
    intro i j
    simp only [spec, Matrix.map_apply, PowerSeries.map_C]
    exact IsScalarTower.algebraMap_apply L L⟦X⟧ L⸨X⸩ _
  refine ⟨U, fuel.steps, fun p => ?_⟩
  exact (push_mul (X p).P.val (A.val.map (φ p)) (std d)).symm.trans (a p).symm

namespace DormantColumns

theorem plus (l : DormantColumns φ X) (r : DormantColumns φ Y) :
    DormantColumns φ (fun p => (X p).sum (Y p)) := by
  obtain ⟨U, ⟨u, cu⟩, a⟩ := l
  obtain ⟨V, ⟨v, cv⟩, b⟩ := r
  let W : DormantFamily R (I ⊕ J) := fun L _ ψ => (U L ψ).plus (V L ψ)
  refine ⟨W, ?_, fun p => ?_⟩
  · have eq : dormantSeries W = fun (L : Type) [Field L] (ψ : R →+* L) =>
        (dormantSeries U L ψ).plus (dormantSeries V L ψ) := by
      funext L _ ψ
      exact ModuleFlag.scale_plus (algebraMap L L⸨X⸩) (U L ψ) (V L ψ)
    rw [eq]
    exact ⟨u.plus v, fun j => (cu j).plus (cv j)⟩
  · exact (push_pair (A := (X p).P.val) (B := (Y p).P.val)
      (F := U ℂ (φ p)) (G := V ℂ (φ p))).trans (congrArg₂ ModuleFlag.plus (a p) (b p))

variable {i j : FI} {B : P → PointComparison i} {C : P → PointComparison j}

theorem map (h : DormantColumns φ B) (f : Arrow R i j) (agree : f.agrees φ B C)
    (epi : Surjective f.betti.mulVec) : DormantColumns φ C := by
  obtain ⟨U, ⟨u, cu⟩, a⟩ := h
  let W : DormantFamily R j := fun L _ ψ => (U L ψ).map (f.dr.map ψ)
  refine ⟨W, ?_, fun p => ?_⟩
  · have eq : dormantSeries W = fun (L : Type) [Field L] (ψ : R →+* L) =>
        (dormantSeries U L ψ).map (castL (f.dr.map ψ)) := by
      funext L _ ψ
      exact ModuleFlag.scale_map (algebraMap L L⸨X⸩) (U L ψ) (f.dr.map ψ)
    rw [eq]
    exact ⟨u.map f.dr, fun k => (cu k).map f.dr⟩
  · have eq : push (C p).P.val (W ℂ (φ p)) =
        ModuleFlag.map (f.betti.map (algebraMap ℚ ℂ)) (push (B p).P.val (U ℂ (φ p))) :=
      funext fun k => msq_glSub_map (agree p).P.symm _
    rw [eq, a p]
    exact funext fun k => (agree p).M.triple.strictF_surj (B p).M.opposed (C p).M.opposed
      ((surjective_mulVec_map_iff ..).mpr epi) k

theorem comap [IsNoetherianRing R] (h : DormantColumns φ C) (f : Arrow R i j)
    (agree : f.agrees φ B C) (mono : Injective f.betti.mulVec) : DormantColumns φ B := by
  obtain ⟨U, ⟨u, cu⟩, a⟩ := h
  let W : DormantFamily R i := fun L _ ψ => (U L ψ).comap (f.dr.map ψ)
  refine ⟨W, ?_, fun p => ?_⟩
  · have eq : dormantSeries W = fun (L : Type) [Field L] (ψ : R →+* L) =>
        (dormantSeries U L ψ).comap (castL (f.dr.map ψ)) := by
      funext L _ ψ
      exact ModuleFlag.scale_comap (algebraMap L L⸨X⸩) (U L ψ) (f.dr.map ψ)
    rw [eq]
    exact ⟨u.comap f.dr, fun k => (cu k).comap f.dr⟩
  · have eq : push (B p).P.val (W ℂ (φ p)) =
        ModuleFlag.comap (f.betti.map (algebraMap ℚ ℂ)) (push (C p).P.val (U ℂ (φ p))) :=
      funext fun k => msq_glSub_comap (agree p).P.symm _
    rw [eq, a p]
    exact funext fun k => (agree p).M.triple.strictF_inj (B p).M.opposed (C p).M.opposed
      ((injective_mulVec_map_iff ..).mpr mono) k

theorem rank_open (h : DormantColumns φ X) {K : Type} [Field K] (π : R →+* K)
    (hπ : Injective π) :
    ∃ e : R, π e ≠ 0 ∧ ∀ v w, φ v e ≠ 0 → φ w e ≠ 0 → ∀ r,
      Module.finrank ℂ ((X v).M.F r) = Module.finrank ℂ ((X w).M.F r) := by
  obtain ⟨U, ⟨u, cu⟩, a⟩ := h
  obtain ⟨e, he, rank⟩ := u.rank_open cu π hπ
  refine ⟨e, he, fun v w hv hw r => ?_⟩
  rw [← a v, ← a w, finrank_push (X v).P.isUnit, finrank_push (X w).P.isUnit]
  have left := finrank_vecSpan (algebraMap ℂ ℂ⸨X⸩) (U ℂ (φ v) r)
  have right := finrank_vecSpan (algebraMap ℂ ℂ⸨X⸩) (U ℂ (φ w) r)
  exact left.symm.trans (((rank (φ v) hv r).trans (rank (φ w) hw r).symm).trans right)

end DormantColumns

theorem Plan.dormantColumns [Tangent.Current] [IsNoetherianRing R]
    {i : FI} {B : P → PointComparison i} {F : FlagFamily R i} (d : Plan φ i B F)
    (h : ∀ u ∈ d.inputs, Nonempty (Seed.Charts φ u.seed)) :
    DormantColumns φ B := by
  induction d with
  | fuel s => exact (h s (List.mem_singleton_self s)).some.dormantFrame.columns
  | plus a b ha hb =>
    change ∀ u ∈ a.inputs ++ b.inputs, _ at h
    exact (ha (fun u hu => h u (List.mem_append_left _ hu))).plus
      (hb (fun u hu => h u (List.mem_append_right _ hu)))
  | map _ f agree epi ha => exact (ha h).map f agree epi
  | comap _ f agree mono ha => exact (ha h).comap f agree mono

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
