import SectionConjecture.LogBound.MarkedCentres.Receivers
import SectionConjecture.LogBound.TorusCharts.Transfer

/-!
# One conjugate of the fixed instructions for all marked centres

Proof-GroundFields §§2–4. For a coefficient included before drawing
the sample, the marked image in the common algebraic closure is
already independent of the chosen record. At infinity the embedding
of the coefficient field can vary. Use one precomposed conjugate
of the whole diagram at a given draw.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCentres

noncomputable section

open IntermediateField OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts

/-- The equality in the algebraic closure, before applying either
the complex embedding or a receiver. -/
theorem Extension.common {k L M : Type} [Field k] [Field L] [Field M]
    [CharZero L] [CharZero M] [Algebra.IsAlgebraic ℚ L] [Algebra k M]
    {τ : L →+* M} {F : IntermediateField ℚ M} {E : IntermediateField F M} [Algebra E L]
    (e : Extension k τ) (h : τ.comp (algebraMap E L) = E.val.toRingHom)
    (a : k) (ha : algebraMap k M a ∈ E) :
    e.toQ a = subq L (algebraMap E L ⟨algebraMap k M a, ha⟩) := by
  let b : E := ⟨algebraMap k M a, ha⟩
  have hb : e.toK (algebraMap E L b) = a :=
    (algebraMap k M).injective
      ((DFunLike.congr_fun e.local_eq _).trans (DFunLike.congr_fun h b))
  exact (congrArg e.toQ hb.symm).trans (DFunLike.congr_fun e.marked _)

/-- For a normal coefficient field, the fixed instructions can be
copied once per automorphism. If the intended and actual embeddings
agree on a smaller field, the copy fixes it pointwise. -/
theorem conjugate {K : Type} [Field K] [Algebra ℚ K] [Normal ℚ K]
    (s t : K →ₐ[ℚ] ℂ) (B : IntermediateField ℚ K) (h : ∀ b ∈ B, s b = t b) :
    ∃ g : K ≃ₐ[ℚ] K, (∀ b ∈ B, g b = b) ∧ ∀ x, s (g x) = t x := by
  let : Algebra K ℂ := s.toAlgebra
  let : IsScalarTower ℚ K ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (s.commutes a).symm
  let g := Normal.algHomEquivAut ℚ ℂ K t
  have ht : ∀ x, s (g x) = t x := fun x => t.restrictNormal_commutes K x
  exact ⟨g, fun b hb => s.injective ((ht b).trans (h b hb).symm), ht⟩

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

variable {P : Packet r E D B W t i q} (C : ∀ a : P.Label, Centre P a H)
  {K₀ : IntermediateField ℚ k} (hK : TorusCharts.Contains E K₀)
  (s₀ : qbar →+* ℂ)

omit [IsAlgClosed k] in
theorem common_image (a a' : P.Label) (x : K₀) (hK : TorusCharts.Contains E K₀) :
    (C a).ext.toQ x.val = (C a').ext.toQ x.val := by
  have hm := (show E ≤ Stages.fixedField f E from le_sup_left) (hK _ x.property)
  exact ((C a).ext.common (C a).agrees.1 _ hm).trans
    ((C a').ext.common (C a').agrees.1 _ hm).symm

/-- The embedding seen by one record on the included field. -/
def embedding (a : P.Label) : K₀ →ₐ[ℚ] ℂ :=
  (s₀.comp (C a).ext.toQ).toRatAlgHom.comp K₀.val

include hK in
omit [IsAlgClosed k] in
theorem same_embedding (a a' : P.Label) :
    embedding (K₀ := K₀) C s₀ a = embedding C s₀ a' := by
  ext x
  exact congrArg s₀ (common_image C a a' x hK)

include hK in
omit [IsAlgClosed k] in
/-- One permutation of the fixed coefficients for every record,
independently of the receiver restriction at nonzero offsets. -/
theorem select_copy [Normal ℚ K₀] (a₀ : P.Label)
    (B₀ : IntermediateField ℚ K₀) (τ : K₀ →ₐ[ℚ] ℂ)
    (ht : ∀ b ∈ B₀, embedding (K₀ := K₀) C s₀ a₀ b = τ b) :
    ∃ g : K₀ ≃ₐ[ℚ] K₀, (∀ b ∈ B₀, g b = b) ∧
      (∀ a b, s₀ ((C a).ext.toQ (g b).val) = τ b) ∧
      ∀ a (ν : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
        w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a ν →
        ∀ b, w ((C a).ext.toQ (g b).val) = algebraMap k ℂ_[p] (g b).val := by
  refine (conjugate (K := K₀) (embedding (K₀ := K₀) C s₀ a₀) τ B₀ ht).imp ?_
  intro g h
  refine ⟨h.1, fun a b => ?_, fun a ν w hw b => ?_⟩
  · exact (congrArg s₀ (common_image C a a₀ (g b) hK)).trans (h.2 b)
  · exact (C a).on_ground w hw _ ((show E ≤ Stages.fixedField f E from le_sup_left)
      (hK _ (g b).property))

end
end SectionConjecture.LogBound.MarkedCentres
