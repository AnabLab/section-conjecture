import SectionConjecture.LogBound.TraceCharts.TargetChart
import SectionConjecture.LogBound.PeriodBoxes.GroundParameters
import SectionConjecture.LogBound.LocalSplitting.GroundSlots
import SectionConjecture.LogBound.LocalSplitting.RightData

/-!
# One ground chart for all perturbations

Trperiod 981–1013 and trmean 316–323. Choose the tangent coordinates
on the number field model before taking any embeddings or choosing
the left slots. The right arguments on each paired chart are precisely
the extension of these coordinates, in the order of those slots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV AlgebraicGeometry CategoryTheory Limits Counterexample.Coordinates Projection.Geometry
open Vertical InverseChart LocalSplitting.Receiver Vertical.Family OAI.NumberTheory.Transcendence
open scoped TensorProduct

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)

/-- A single choice of the ground chart and the dual Lie coordinates. -/
structure Perturbation where
  O : OriginChart P.A
  a : Fin P.a → O.R
  chart : (algebraMap P.F O.R).FormalChart a
  zero : ∀ i, O.origin (a i) = 0
  q : PeriodBoxes.Origin P.A P.a
  raw : ∀ i, O.emb.rawMap (q.f i) = Sp.raw (a i)

namespace Perturbation

/-- A choice is possible before imposing any conditions on the left chart. -/
theorem nonempty : Nonempty (Perturbation P) := by
  obtain ⟨O, a, ha, hz⟩ := exists_ground_slots P.A P.dim
  obtain ⟨q, hq⟩ := PeriodBoxes.Origin.exists_of_formalChart O a ha
  exact ⟨⟨O, a, ha, hz, q, hq⟩⟩

variable {P} (D : Perturbation P)
local instance : Algebra P.F k := P.incl.toAlgebra

/-- The extended chart on the given target. -/
abbrev W := targetChart P D.O

/-- The same functions on the extended chart. -/
abbrev params (i : Fin P.a) : D.W.R := (1 : k) ⊗ₜ[P.F] D.a i

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The right parameters are centred and formally étale on the entire right chart. -/
theorem centered :
    (algebraMap k D.W.R).FormalChart D.params ∧ ∀ i, D.W.origin (D.params i) = 0 := by
  refine ⟨D.chart.baseChange (S := k) (B := D.W.R) inferInstance, fun i => ?_⟩
  change Chart.liftAlg D.O.toChart ((Algebra.ofId P.F k).comp D.O.origin)
    ((1 : k) ⊗ₜ[P.F] D.a i) = 0
  rw [Chart.liftAlg_tmul, AlgHom.comp_apply, D.zero, map_zero, mul_zero]

/-- For any embedding the right chart reads the exact ground
coordinates at the projected point. -/
theorem coordinates {L : Type} [Field L] [Algebra k L] [Algebra P.F L] [IsScalarTower P.F k L]
    (x : D.W.R →ₐ[k] L) :
    ∃ y : D.O.R →ₐ[P.F] L,
      (Additive.toMul (D.W.point x)).left ≫ pullback.fst P.A.sch.hom (ground P) =
        (Additive.toMul (D.O.point y)).left ∧
      D.q.coords (points P.A L (D.O.point y)) = x ∘ D.params := by
  obtain ⟨y, hy, h⟩ := exists_eval_baseChange D.O k x
  refine ⟨y, ?_, ?_⟩
  · have he := toBaseChange_fst (k := k) P.A (D.O.point y)
    rw [← hy] at he
    change (specMap x ≫ (D.O.baseChange (k := k)).inclusion ≫
      𝟙 (P.A.baseChange k).sch).left ≫ pullback.fst _ _ = _
    rw [Category.comp_id]
    exact he
  · rw [PeriodBoxes.Origin.coords_of_rawMap D.O D.a D.zero D.q D.raw y]
    exact funext fun i => (h (D.a i)).symm

attribute [local instance] PairPatch.ring PairPatch.alg

/-- Retain the chart of the designated point on the left. On the
right read the ground perturbation in the selected order. -/
theorem exists_pair {T : OriginChart (target P)} {σ : Type} {u : σ → T.R}
    (ν : Parameters T.origin u) (d : T.R) (hd : T.origin d ≠ 0) :
    ∃ (e : ν.J ≃ Fin P.a) (B : PairPatch T d (u ∘ ν.index) ν.coord),
      IsOpenImmersion (Pullback.pairMap T B.left B.right) ∧
      ∃ v : D.W.R →ₐ[k] B.A, B.atOrigin.comp v = D.W.origin ∧
        (target P).map v (chartPoint D.W) = (target P).map B.right (chartPoint T) ∧
        (MvPolynomial.aeval (R := k)
          (Sum.elim (B.left ∘ u ∘ ν.index) (v ∘ D.params ∘ e))).toRingHom.Etale := by
  let e := Fintype.equivFinOfCardEq (ground_slots_at (target_dim P) T ν).1
  exact ⟨e, exists_paired_charts ν d hd D.W (D.params ∘ e) (D.centered.1.reindex e)⟩

/-- Obtain the very same mixed coordinates for the receiver comparison
and the period lift. The last equality records the perturbation
slots before taking Taylor series. -/
theorem exists_data {T : OriginChart (target P)} {σ : Type} {u : σ → T.R}
    (ν : Parameters T.origin u) (d : T.R) (hd : T.origin d ≠ 0) :
    ∃ (e : ν.J ≃ Fin P.a) (B : PairPatch T d (u ∘ ν.index) ν.coord),
      IsOpenImmersion (Pullback.pairMap T B.left B.right) ∧
      ∃ (v : D.W.R →ₐ[k] B.A) (H : B.RightData), B.atOrigin.comp v = D.W.origin ∧
        (target P).map v (chartPoint D.W) = (target P).map B.right (chartPoint T) ∧
        ∀ i, H.args (.inr i) = v (D.params (e i)) := by
  obtain ⟨e, B, ho, v, hv, hp, he⟩ := D.exists_pair ν d hd
  let H := B.chartRight D.W (D.params ∘ e) (D.centered.1.reindex e)
    (fun i => D.centered.2 (e i)) v hv hp he
  exact ⟨e, B, ho, v, H, hv, hp, fun _ => rfl⟩

end Perturbation

end SectionConjecture.LogBound.TraceCharts
