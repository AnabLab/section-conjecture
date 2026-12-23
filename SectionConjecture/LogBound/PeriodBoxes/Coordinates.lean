import SectionConjecture.LogBound.JointPlan.Locations
import SectionConjecture.LogBound.MarkedSamples.Complex

/-!
# A working box for the complex division fibre

Proposition 12.1 (`prop:two`) and Section 23.8.
Choose the real coordinates and box width at the fixed
ground embedding. Neither choice uses an extension to the
marked sample field or the degree of the division.
-/

namespace SectionConjecture.LogBound.PeriodBoxes

noncomputable section

open SAV OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Marking Vertical AGp.Mark Topology Filter JointPlan
open scoped Classical

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {h : ℕ}

/-- Period coordinates based at the origin. Use the topology on
the complex model, independently of the point presentation. -/
structure Coordinates (A : AbVar F) (h : ℕ) where
  loc : A.Point ℂ ≃+ UnitAddTorus (Fin h)
  cont : Continuous ((points A ℂ) ∘ loc.symm)

/-- One choice via the integral periods of the fixed complex abelian variety. -/
theorem available {a : ℕ} (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞)) :
    Nonempty (Coordinates A (2 * a)) := by
  let := AGp.ExpTheory.assembled
  have hd : (model A).dim = a := by
    rw [model_dimension] at ha
    exact_mod_cast ha
  obtain ⟨m, hm⟩ := (model_abVar A).exists_mark_dim (base F ℂ)
  rw [← hd]
  let t := m.torus (model_abVar A).toGood hm
  refine ⟨(points A ℂ).trans t.symm, ?_⟩
  have he : (points A ℂ) ∘ ((points A ℂ).trans t.symm).symm = (t : _ → _) := by
    funext x
    simp
  rw [he]
  exact m.continuous_torus (model_abVar A).toGood hm

/-- Inside any fixed working neighborhood, keep a half-open
box of reciprocal integer side. This also works in dimension zero. -/
theorem Coordinates.inside (c : Coordinates A h)
    {W : Set ((model A).pt (base F ℂ))} (hW : W ∈ 𝓝 0) :
    ∃ q : ℕ, ∀ x : A.Point ℂ, box q (c.loc x) → points A ℂ x ∈ W := by
  let f := ((points A ℂ) ∘ c.loc.symm) ∘ (mkTorus (n := Fin h))
  have hc : Continuous f := c.cont.comp isOpenQuotientMap_mkTorus.continuous
  have hw : f ⁻¹' W ∈ 𝓝 (0 : Fin h → ℝ) :=
    (hc.tendsto 0) (by simpa [f] using hW)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  refine ⟨q, fun x hx => ?_⟩
  choose y hy he using hx
  have hxy : mkTorus y = c.loc x := funext he
  have hb : y ∈ Metric.ball (0 : Fin h → ℝ) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hy j).1]
    exact (hy j).2.trans hq
  have hy' : f y ∈ W := hsub hb
  simpa only [f, Function.comp_apply, hxy, AddEquiv.symm_apply_apply] using hy'

open AffinePackets

variable {K ι : Type} [Field K] [Algebra F K]
  {L E : IntermediateField F K} {T : Tower} {x : ι → K}
  {G : Graph E x L} {D : Generic A L h T.n} {B : D.Charts}
  (c : Coordinates A h) (P : G.Points B) (s : Sample E (G.model B))
  [Algebra F s.L] [IsScalarTower F E s.L]
  (z : Records h T.n) (t : s.L →ₐ[F] ℂ)

/-- Read all the actual alternative divisions using one
extension of the fixed ground embedding to the sample. -/
def Coordinates.values (w : Records h T.D) : UnitAddTorus (Fin h) :=
  c.loc (A.map t (P.divisionList s z w))

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed K] [NeZero T.D]

/-- The same fixed coordinates give a full fibre at every
extension, using the same global shift for all labels. -/
theorem Coordinates.fibre {a : ℕ}
    (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞)) (hh : h = 2 * a) :
    Fibre T.D (c.values P s z t) := by
  have : NeZero T.n := ⟨T.full.ne'⟩
  obtain ⟨b, hb⟩ := P.at_field s t ha hh
  have hi : Fintype.card (Records h T.D) = T.D ^ h := by
    simp [Records, ZMod.card]
  exact Fibre.transport c.loc _ _ hi (P.enumerate s (A.map t) b hb z)

/-- Full translated grid of the labelled points at the given
embedding. The equivalence of labels can depend on the embedding. -/
theorem Coordinates.grid {a : ℕ}
    (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞)) (hh : h = 2 * a) :
    Grid T.D (c.values P s z t) :=
  (c.fibre P s z t ha hh).grid T.long

end
end SectionConjecture.LogBound.PeriodBoxes
