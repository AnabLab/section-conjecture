import SectionConjecture.LogBound.SeedEstimates.NestedOpen
import SectionConjecture.LogBound.SeedEstimates.SumFrame
import SectionConjecture.LogBound.SeedEstimates.WindowFrame
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-!
# The sum step on a common principal open

Use the original two ordered bases over the intersection of the
opens. Number the sum only for the analytic estimates. The curves
and the common disk radius are chosen after the compact window.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open SeedCategory Pivot
open scoped LaurentSeries PowerSeries

variable {R S P I J A D : Type} [CommRing R] [CommRing S]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace BasisData

/-- Use concatenation for the numbered basis and the direct sum for
the original coordinates. -/
def plus (b : BasisData S I) (c : BasisData S J) : BasisData S (I ⊕ J) :=
  ⟨b.m + c.m, finSumFinEquiv.symm.trans (Equiv.sumCongr b.order c.order),
    Sum.elim b.deg c.deg, glSum (b.series, c.series)⟩

theorem plus_spec (b : BasisData S I) (c : BasisData S J) {K : Type} [Field K]
    (σ : S →+* K) :
    (framed (spec σ b.series.val) b.deg).plus (framed (spec σ c.series.val) c.deg) =
      framed (spec σ (b.plus c).series.val) (b.plus c).deg := by
  let τ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map σ)
  let M := Units.map τ.mapMatrix.toMonoidHom b.series
  let N := Units.map τ.mapMatrix.toMonoidHom c.series
  have eq : (glSum (M, N)).val = spec σ (b.plus c).series.val := by
    change fromBlocks (spec σ b.series.val) 0 0 (spec σ c.series.val) =
      spec σ (fromBlocks b.series.val 0 0 c.series.val)
    ext (i | i) (j | j) <;> simp [spec]
  rw [← eq]
  exact plus_framed M N b.deg c.deg

private theorem plus_matrix (b : BasisData S I) (c : BasisData S J)
    (U : Matrix I I ℂ) (V : Matrix J J ℂ) :
    (fromBlocks U 0 0 V).submatrix (b.plus c).order (b.plus c).order =
      (fromBlocks (U.submatrix b.order b.order) 0 0 (V.submatrix c.order c.order)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  change fromBlocks U 0 0 V
      (Equiv.sumCongr b.order c.order (finSumFinEquiv.symm i))
      (Equiv.sumCongr b.order c.order (finSumFinEquiv.symm j)) =
    fromBlocks (U.submatrix b.order b.order) 0 0 (V.submatrix c.order c.order)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

private theorem plus_degree (b : BasisData S I) (c : BasisData S J) :
    (b.plus c).deg ∘ (b.plus c).order =
      fun j => Sum.elim (b.deg ∘ b.order) (c.deg ∘ c.order) (finSumFinEquiv.symm j) := by
  funext j
  change Sum.elim b.deg c.deg (Equiv.sumCongr b.order c.order (finSumFinEquiv.symm j)) =
    Sum.elim (b.deg ∘ b.order) (c.deg ∘ c.order) (finSumFinEquiv.symm j)
  cases finSumFinEquiv.symm j <;> rfl

/-- The prescribed analytic sum realizes the same formal sum on the
intersection of the disks for the two summands. -/
theorem Realizes.plus {b : BasisData S I} {c : BasisData S J} {W : Set P}
    {ψ : P → S →+* ℂ} {G : P → ℂ → ModuleFlag ℂ I} {H : P → ℂ → ModuleFlag ℂ J}
    (hb : b.Realizes W ψ G) (hc : c.Realizes W ψ H) :
    (b.plus c).Realizes W ψ (fun p z => (G p z).plus (H p z)) := by
  obtain ⟨U, r, C, hr, _, hU, htU, hg⟩ := hb
  obtain ⟨V, s, D, hs, _, hV, htV, hh⟩ := hc
  have hu : FrameFamilyBounds W (b.deg ∘ b.order)
      (fun p z => (U p z).submatrix b.order b.order) (min r s) C :=
    fun _ hp _ hz => hU _ hp _ (lt_of_lt_of_le hz (min_le_left _ _))
  have hv : FrameFamilyBounds W (c.deg ∘ c.order)
      (fun p z => (V p z).submatrix c.order c.order) (min r s) D :=
    fun _ hp _ hz => hV _ hp _ (lt_of_lt_of_le hz (min_le_right _ _))
  obtain ⟨L, hL, bounds⟩ := hu.sum hv finSumFinEquiv.symm
  refine ⟨fun p z => fromBlocks (U p z) 0 0 (V p z), min r s, L, lt_min hr hs, hL, ?_, ?_, ?_⟩
  · simp only [plus_degree, plus_matrix]
    exact bounds
  · intro p hp i j
    change taylorSeries 0 (fun z => fromBlocks (U p z) 0 0 (V p z) i j) =
      PowerSeries.map (ψ p) (fromBlocks b.series.val 0 0 c.series.val i j)
    cases i <;> cases j
    · exact htU p hp _ _
    · exact (taylorSeries_zero 0).trans (map_zero (PowerSeries.map (ψ p))).symm
    · exact (taylorSeries_zero 0).trans (map_zero (PowerSeries.map (ψ p))).symm
    · exact htV p hp _ _
  · intro p hp z hz hzs
    have u : IsUnit (U p z) := (isUnit_submatrix_equiv _ _).mp (hu p hp z hzs).2.1
    have v : IsUnit (V p z) := (isUnit_submatrix_equiv _ _).mp (hv p hp z hzs).2.1
    dsimp only
    rw [hg p hp z hz (lt_min_iff.mp hzs).1, hh p hp z hz (lt_min_iff.mp hzs).2]
    exact plus_framed u.unit v.unit b.deg c.deg

end BasisData

variable [TopologicalSpace P] {φ : P → R →+* ℂ} {ok : A → Set P → Prop} {ok' : D → Set P → Prop}
    {F : FlagFamily R I} {F' : FlagFamily R J} {G : A → P → ℂ → ModuleFlag ℂ I}
    {G' : D → P → ℂ → ModuleFlag ℂ J}

/-- The two summands use a single specialization at each marked centre. -/
theorem Presented.plus {ρ : R →+* S} (h : Presented φ ok F G ρ) (h' : Presented φ ok' F' G' ρ) :
    Presented φ (fun x : A × D => fun W => ok x.1 W ∧ ok' x.2 W)
      (fun K _ σ => (F K σ).plus (F' K σ)) (fun x p z => (G x.1 p z).plus (G' x.2 p z)) ρ := by
  obtain ⟨b, hf, hg⟩ := h
  obtain ⟨c, hf', hg'⟩ := h'
  refine ⟨b.plus c, ?_, ?_⟩
  · intro K _ σ
    dsimp only
    rw [hf, hf']
    exact b.plus_spec c σ
  · intro W hw hW ψ hp hc x hx
    exact (hg W hw hW ψ hp hc x.1 hx.1).plus (hg' W hw hW ψ hp hc x.2 hx.2)

/-- Intersect the two opens before choosing either of the curves. -/
theorem OnOpen.plus [IsDomain R] (h : OnOpen φ ok F G) (h' : OnOpen φ ok' F' G') :
    OnOpen φ (fun x : A × D => fun W => ok x.1 W ∧ ok' x.2 W)
      (fun K _ σ => (F K σ).plus (F' K σ)) (fun x p z => (G x.1 p z).plus (G' x.2 p z)) := by
  obtain ⟨x, hx, a⟩ := h
  obtain ⟨y, hy, b⟩ := h'
  obtain ⟨z, hz, ⟨f, hf⟩, ⟨g, hg⟩⟩ := common_open hx hy
  have ha := a.change f
  have hb := b.change g
  rw [hf] at ha
  rw [hg] at hb
  exact ⟨z, hz, ha.plus hb⟩

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
