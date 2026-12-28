import SectionConjecture.LogBound.SeedEstimates.LandingPeriods
import SectionConjecture.LogBound.SeedEstimates.LeafPeriods
import SectionConjecture.LogBound.SeedEstimates.LivePlan

/-!
# Continuous periods of the ordinary comparison

For an image use a fixed Betti section to recover the inverse period.
For a preimage use a fixed Betti retraction to recover the period.
No continuously varying splitting of a de Rham arrow is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree
open scoped LaurentSeries

section

variable {P : Type} [TopologicalSpace P]

private theorem inverse_continuous {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : P → GL ι ℂ) (h : Continuous fun p => (g p).val) :
    Continuous fun p => (g p)⁻¹.val := by
  have hc : Continuous fun p => (g p).val⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (g p).isUnit
    have hi := continuousAt_matrix_inv (g p).val (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hu.ne_zero)
    exact hi.comp (f := fun q => (g q).val) (x := p) h.continuousAt
  exact hc.congr fun p => (Matrix.coe_units_inv (g p)).symm

variable {R : Type} [CommRing R] [Tangent.Current]
    {φ : P → R →+* ℂ} {i : FI} {Y : P → PointComparison i}
    {F : ∀ (T : Type) [Field T], (R →+* T) → ModuleFlag T⸨X⸩ i}

theorem Plan.period_continuous (a : Plan φ i Y F)
    (ev : ∀ r, Continuous (fun p => φ p r))
    (input : ∀ u ∈ a.inputs, Continuous (fun p => (u.shot p).P.val)) :
    Continuous (fun p => (Y p).P.val) := by
  induction a with
  | fuel s => exact input s (List.mem_singleton_self _)
  | plus a b ha hb =>
    have l := ha (fun u hu => input u (List.mem_append_left _ hu))
    have r := hb (fun u hu => input u (List.mem_append_right _ hu))
    exact l.matrix_fromBlocks (continuous_const (y := 0)) (continuous_const (y := 0)) r
  | @map i j X Y _ _ f agree epi ih =>
    have hX := inverse_continuous (fun p => (X p).P) (ih input)
    have hA : Continuous (fun p => f.dr.map (φ p)) :=
      continuous_matrix fun i j => ev (f.dr i j)
    obtain ⟨C, hc⟩ := PeriodBound.right_complex f.betti epi
    have hY : Continuous (fun p => (Y p).P⁻¹.val) := by
      refine ((hA.matrix_mul hX).matrix_mul (continuous_const (y := C))).congr ?_
      intro p
      rw [PeriodBound.inverse_square (agree p).P, Matrix.mul_assoc, hc, Matrix.mul_one]
    simpa only [inv_inv] using inverse_continuous (fun p => (Y p).P⁻¹) hY
  | @comap i j X Y _ _ f agree mono ih =>
    have hA : Continuous (fun p => f.dr.map (φ p)) :=
      continuous_matrix fun i j => ev (f.dr i j)
    obtain ⟨C, hc⟩ := PeriodBound.left_complex f.betti mono
    refine ((continuous_const (y := C)).matrix_mul ((ih input).matrix_mul hA)).congr ?_
    intro p
    rw [(agree p).P, ← Matrix.mul_assoc, hc, Matrix.one_mul]

end

namespace Ordinary

section

variable {P : Type} [TopologicalSpace P] {m n : FI}
    {X : P → PointComparison m} {Y : P → PointComparison n}

private theorem continuous_dual (h : Continuous fun p => (X p).P.val) :
    Continuous fun p => (X p).dual.P.val :=
  continuous_matrix fun i j => (inverse_continuous (fun p => (X p).P) h).matrix_elem j i

private theorem continuous_tensor (hx : Continuous fun p => (X p).P.val)
    (hy : Continuous fun p => (Y p).P.val) :
    Continuous fun p => ((X p).tensor (Y p)).P.val :=
  continuous_matrix fun i j =>
    (hx.matrix_elem i.1 j.1).mul (hy.matrix_elem i.2 j.2)

end

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {D E : Subtype P}

private theorem continuous_back (l : RefinementChain D E)
    [TopologicalSpace (EmbeddingReturn E.1)]
    (hy : Continuous (fun p : EmbeddingReturn E.1 => p.y)) :
    Continuous (fun p : EmbeddingReturn E.1 => (l.back p).y) := by
  induction l with
  | nil => exact hy
  | @step D E F i _ ih =>
    let f := Desk.arrow (show D.1 ≤ E.1 from i)
    exact f.lift.continuous.comp (ih hy)

variable [Tangent.Current] {d : Subtype P} {N : Generators d} {B : Tests N}
    [TopologicalSpace (EmbeddingReturn E.1)]

private theorem continuous_input (hy : Continuous (fun p : EmbeddingReturn E.1 => p.y))
    (s : Input E.1.A (EmbeddingReturn E.1)) (h : admissible d B.selection E s) :
    Continuous (fun p => (s.shot p).P.val) := by
  refine Requests.induct (B := B)
    (fun t (_ : Requests.{0,0} B E t) => Continuous (fun p => (t.shot p).P.val))
    ?_ ?_ ?_ ?_ (Classical.choice h) .nil
  · intro q
    have hm : Continuous (fun p => (q.mark p).y) :=
      (q.w.j.comp q.f).lift.continuous.comp (continuous_back q.chain hy)
    let X : EmbeddingReturn E.1 → PointComparison q.n := fun p => q.Y.shot (q.mark p)
    have hx : Continuous (fun p => (X p).P.val) :=
      Units.continuous_val.comp (q.Y.c.cont.comp hm)
    rw [q.input_eq]
    exact continuous_tensor (X := X) (Y := fun p => (X p).dual) hx
      (continuous_dual (X := X) hx)
  · exact continuous_const
  · exact fun t _ ht => continuous_dual (X := t.shot) ht
  · exact fun t u _ _ ht hu => continuous_tensor (X := t.shot) (Y := u.shot) ht hu

/-- Continuity for the topology induced by the landing, or any finer topology. -/
theorem LivePlan.period_continuous (s : LivePlan (admissible d B.selection) E)
    (hy : Continuous (fun p : EmbeddingReturn E.1 => p.y)) :
    Continuous (fun p => (s.root.shot p).P.val) :=
  s.plan.period_continuous
    (fun r => (Sol.continuous_apply r).comp (E.1.loc.continuous.comp hy))
    (fun t ht => continuous_input (B := B) hy t (s.allowed t ht))

end Ordinary
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
