import SectionConjecture.LogBound.SeedEstimates.MinorData
import SectionConjecture.LogBound.SeedEstimates.OnOpenWindow
import SectionConjecture.LogBound.SeedEstimates.OpenImage

/-!
# One full graded minor across an entire window

Keep the quantitative conclusion of the Cramer construction at the map
where it is used. The numberings, degrees, selected columns and order
precede the choice of the compact family and its horizontal curves.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation SeedCategory Pivot CircleSeed.GeometricTree
open scoped LaurentSeries PowerSeries

variable {R I J P A : Type} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [TopologicalSpace P]
    {φ : P → R →+* ℂ} {ok : A → Set P → Prop} {F : FlagFamily R I}
    {G : A → P → ℂ → ModuleFlag ℂ I}

theorem OnOpen.graded [IsDomain R] (h : OnOpen φ ok F G) (f : Matrix J I R)
    (rank : ∀ {K : Type} [Field K] (ι : R →+* K), Function.Injective ι →
      (f.map ι).rank = Fintype.card J) :
    ∃ x : R, x ≠ 0 ∧ ∃ t : MinorData I J,
      ∀ W : Set P, W.Nonempty → IsCompact W →
        (∀ x, ContinuousOn (fun p => φ p x) W) → (∀ p ∈ W, φ p x ≠ 0) →
        ∀ a, ok a W → t.Onto W (G a) (fun p z => (G a p z).map (f.map (φ p)))
          (fun p => f.map (φ p)) := by
  obtain ⟨x, hx, b, _, ha⟩ := h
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
  let t : MinorData I J := ⟨b.m, _, b.order, j, b.deg ∘ b.order, q.e, q.σ, tests.degree, q.b⟩
  refine ⟨z, hz, t, ?_⟩
  intro W hw hW hc hn a hok
  obtain ⟨χ, hχ, hχc⟩ := lift_window φ z hw hc hn
  let ψ := fun p => (χ p).comp v
  have hp (p : P) (hy : p ∈ W) : ((ψ p).comp τ).comp ρ = φ p := by
    rw [← hχ p hy, ← hv]
    rfl
  obtain ⟨U,r,C,hr,hC,hb,ht,hg⟩ := ha W hw hW (fun p => (ψ p).comp τ) hp
    (fun u => hχc (v (τ u))) a hok
  let Φ := fun p z => (U p z).submatrix b.order b.order
  have hs : HasSeriesFrame W ψ (P₀.map (PowerSeries.map τ)) Φ := by
    intro p hy i k
    refine (ht p hy (b.order i) (b.order k)).trans ?_
    ext
    simp only [P₀, Matrix.map_apply, submatrix_apply, PowerSeries.coeff_map, RingHom.comp_apply]
  obtain ⟨r',D,c,hr',hle,hD,hc',Ψ,hΨ,_,_,_,hshow,_,hdet⟩ :=
    compact_image q (b.deg ∘ b.order) (M.map τ) (P₀.map (PowerSeries.map τ))
      tests W hW ψ (fun u => hχc (v u)) Φ hr hb hs
  refine ⟨r',C,D,c,Φ,Ψ,hr',hC,hD,hc',?_,hΨ,?_⟩
  · exact fun p hy s hl => hb p hy s (hl.trans_le hle)
  intro p hy s he hl
  have idf : (f.map (φ p)).submatrix j b.order = (M.map τ).map (ψ p) := by
    rw [← hp p hy]
    rfl
  have eq := (hg p hy s he (hl.trans_le hle)).trans (framed_coordinates b.order _ _).symm
  refine ⟨eq, ?_, ?_⟩
  · dsimp only
    rw [eq, coordinates_map b.order j, idf]
    exact congrArg (fun L : ModuleFlag ℂ (Fin (Fintype.card J)) => L.map (basisMap ℂ j))
      (hshow p hy s he hl).eq.symm
  · change c * ‖s‖ ^ q.b ≤
      ‖(((Ψ p s)⁻¹ * (f.map (φ p)).submatrix j b.order * Φ p s).submatrix id q.σ).det‖
    rw [idf]
    exact hdet p hy s he hl

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
