import SectionConjecture.LogBound.SeedEstimates.WindowFrame
import SectionConjecture.LogBound.SeedEstimates.ImageSpecialization
import SectionConjecture.LogBound.SeedEstimates.ReadyImage
import SectionConjecture.LogBound.SeedEstimates.RenameImage
import SectionConjecture.LogBound.SeedEstimates.NestedOpen

/-!
# A graded image of a moving frame on one smaller open

Take the graded tests over the existing chart before choosing complex
evaluations. They give both the Laurent identity and an analytic frame
in the original coordinates on every compact window of the smaller chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation SeedCategory Pivot
open scoped LaurentSeries PowerSeries

variable {R S T I J P A : Type} [CommRing R] [CommRing S] [CommRing T]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [TopologicalSpace P]
    {φ : P → R →+* ℂ} {ok : A → Set P → Prop} {F : FlagFamily R I}
    {G : A → P → ℂ → ModuleFlag ℂ I} {ρ : R →+* S}

namespace BasisData

variable (b : BasisData S I) {n : ℕ} (j : Fin n ≃ J) (f : Matrix J I S)
    (τ : S →+* T) (q : GradedChoice b.m n)

local notation "M₀" => Matrix.map (f.submatrix j b.order) τ
local notation "P₀" => Matrix.map (b.series.val.submatrix b.order b.order) (PowerSeries.map τ)
local notation "B₀" => Matrix.map (M₀) PowerSeries.C * (P₀)
local notation "d₀" => b.deg ∘ b.order

/-- Return the output series to the actual target coordinates. -/
def image (tests : q.Tests (d₀) (B₀)) : BasisData T J := by
  have hu : IsUnit (q.output (B₀)) := by
    rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff,
      RingHom.map_det, RingHom.mapMatrix_apply]
    exact tests.basis
  exact ⟨n, j, q.e ∘ j.symm, (hu.map (Matrix.reindexRingEquiv T⟦X⟧ j)).unit⟩

/-- The diagram commutes over the Laurent field at every point of the chart. -/
theorem image_flag (tests : q.Tests (d₀) (B₀)) {K : Type} [Field K] (σ : T →+* K) :
    let c := b.image j f τ q tests
    (framed (spec (σ.comp τ) b.series.val) b.deg).map (castL (f.map (σ.comp τ))) =
      framed (spec σ c.series.val) c.deg := by
  intro c
  apply (map_framed_iff_submatrix b.order j ..).mpr
  have hd : c.deg ∘ j = q.e := by
    change (q.e ∘ j.symm) ∘ j = q.e
    ext; simp
  have ht : (spec σ c.series.val).submatrix j j = spec σ (q.output (B₀)) := by
    apply Matrix.ext
    intro i k
    change algebraMap K⟦X⟧ K⸨X⸩ (PowerSeries.map σ (q.output (B₀) (j.symm (j i))
      (j.symm (j k)))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  have hs : (spec (σ.comp τ) b.series.val).submatrix b.order b.order = spec σ (P₀) := by
    apply Matrix.ext
    intro i k
    apply congrArg (algebraMap K⟦X⟧ K⸨X⸩)
    ext
    simp only [submatrix_apply, Matrix.map_apply, PowerSeries.coeff_map, RingHom.comp_apply]
  rw [hd, ht, hs]
  exact image_framed q (d₀) (M₀) (P₀) σ tests

/-- The analytic output uses the very Cramer series defining the Laurent image. -/
theorem image_realizes (tests : q.Tests (d₀) (B₀)) (W : Set P) (hW : IsCompact W)
    (ψ : P → T →+* ℂ) (hc : ∀ x, ContinuousOn (fun p => ψ p x) W)
    (H : P → ℂ → ModuleFlag ℂ I) (ha : b.Realizes W (fun p => (ψ p).comp τ) H) :
    (b.image j f τ q tests).Realizes W ψ
      (fun p z => (H p z).map (f.map ((ψ p).comp τ))) := by
  obtain ⟨U, r, C, hr, _, hb, ht, hg⟩ := ha
  let Φ := fun p z => (U p z).submatrix b.order b.order
  have hs : HasSeriesFrame W ψ (P₀) Φ := by
    intro p hp i k
    refine (ht p hp (b.order i) (b.order k)).trans ?_
    ext
    simp only [Matrix.map_apply, submatrix_apply, PowerSeries.coeff_map, RingHom.comp_apply]
  obtain ⟨r', C', _, hr', hrr, hC', _, Ψ, hb', ht', _, _, show', _, _⟩ :=
    compact_image q (d₀) (M₀) (P₀) tests W hW ψ hc Φ hr hb hs
  let c := b.image j f τ q tests
  let V := fun p z => (Ψ p z).submatrix j.symm j.symm
  have hd : c.deg ∘ j = q.e := by
    change (q.e ∘ j.symm) ∘ j = q.e
    ext; simp
  have hv (p z) : (V p z).submatrix j j = Ψ p z := by
    ext; simp [V]
  refine ⟨V,r',C',hr',hC',?_,?_,?_⟩
  · change FrameFamilyBounds W (c.deg ∘ j) (fun p z => (V p z).submatrix j j) r' C'
    simp only [hd, hv]
    exact hb'
  · intro p hp i k
    exact ht' p hp (j.symm i) (j.symm k)
  · intro p hp z hz hl
    dsimp only
    rw [hg p hp z hz (hl.trans_le hrr)]
    apply (map_framed_iff_submatrix b.order j ..).mpr
    change _ = framed ((V p z).submatrix j j) (c.deg ∘ j)
    rw [hv, hd]
    exact (show' p hp z hz hl).eq.symm

end BasisData

/-- An image across the given horizontal arrow. The new divisor is chosen over
the fraction field of the previous chart, before the choice of the window. -/
theorem OnOpen.image [IsDomain R] (h : OnOpen φ ok F G) (f : Matrix J I R)
    (rank : ∀ {K : Type} [Field K] (ι : R →+* K), Function.Injective ι →
      (f.map ι).rank = Fintype.card J) :
    OnOpen φ ok (fun K _ σ => (F K σ).map (castL (f.map σ)))
      (fun a p z => (G a p z).map (f.map (φ p))) := by
  obtain ⟨x, hx, b, hf, ha⟩ := h
  let S := Localization.Away x
  let : IsDomain S := Localization.Away.isDomain hx
  let ρ := algebraMap R S
  let ι := algebraMap S (FractionRing S)
  let j := (Fintype.equivFin J).symm
  let M := (f.map ρ).submatrix j b.order
  let P₀ := b.series.val.submatrix b.order b.order
  have hi : Function.Injective ρ :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  have hm : (M.map ι).rank = Fintype.card J := by
    change ((f.map (ι.comp ρ)).submatrix j b.order).rank = _
    rw [rank_submatrix]
    exact rank _ ((IsFractionRing.injective S (FractionRing S)).comp hi)
  have hu : IsUnit P₀ := b.series.isUnit.map (Matrix.reindexRingEquiv S⟦X⟧ b.order.symm)
  have h0 : (P₀.map PowerSeries.constantCoeff).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp hu).map _).ne_zero
  obtain ⟨q,y,hy,tests⟩ := ready_image (b.deg ∘ b.order) M P₀ hm h0
  let τ := algebraMap S (Localization.Away y)
  obtain ⟨z,hz,v,hv⟩ := nested_open hx hy
  refine ⟨z,hz,?_⟩
  rw [← hv]
  apply Presented.change _ v
  refine ⟨b.image j (f.map ρ) τ q tests, ?_, ?_⟩
  · intro K _ σ
    change (F K ((σ.comp τ).comp ρ)).map _ = _
    rw [hf]
    exact b.image_flag j (f.map ρ) τ q tests σ
  · intro W hw hW ψ hp hc a hok
    have hu := ha W hw hW (fun p => (ψ p).comp τ) (fun p hy => hp p hy)
      (fun t => hc (τ t)) a hok
    obtain ⟨U,r,C,hr,hC,hb,ht,hg⟩ :=
      b.image_realizes j (f.map ρ) τ q tests W hW ψ hc (G a) hu
    refine ⟨U,r,C,hr,hC,hb,ht,?_⟩
    intro p hy s hs hl
    dsimp only
    rw [← hp p hy]
    exact hg p hy s hs hl

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
