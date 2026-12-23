import SectionConjecture.LogBound.MarkedSamples.Arithmetic
import SectionConjecture.LogBound.Fibres.Window

/-!
# Height and proximity on the same marked sample

Proposition 12.1(3) and (11.1) (`eq:scaledbounds`). At a fixed position
the proportion precedes the coefficient field, the marking, the open
and the auxiliary ring. The receiver construction uses the same sample.
-/

open OAI.NumberTheory.Transcendence.Arith (affineHeight)
open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)
  (E : IntermediateField f.π.F ℂ_[p])

/-- The parameter height allowance before rounding. -/
def allowance (i : ℕ) (ρ : ℝ) : ℝ :=
  (b.model.centres.scale (r.round.index i) : ℝ) ^ (1 - r.window.γ) * ρ

/-- All arithmetic choices at the indicated scale, before fixing the
extra entries of the auxiliary ring. -/
def Available (i : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ 2 < r.allowance i ρ ∧
    ∀ (E : IntermediateField f.π.F ℂ_[p]) [FiniteDimensional f.π.F E]
      {h N : ℕ} [NeZero N] {D : Generic f.π.A (r.ground E i) h N} {B : D.Charts}
      (Y : Graph.Auxiliary (r.affineGraph E i) B) (a : (r.affineGraph E i).model B), a ≠ 0 →
      ∃ S : Graph.Chosen Y (r.disk i) (r.Nearby E i) (r.allowance i ρ) ρ a,
        1 + affineHeight (r.closedTuple E i B S.s) + Real.log (r.round.k i) ≤
          ρ * (r.round.k i : ℝ) ^ r.window.α

variable {r}

/-- One proportion works for all the models at this position. -/
theorem Affine.available (h : r.Affine) :
    ∀ᶠ i in atTop, ∃ ρ, r.Available i ρ := by
  have hloss := b.model.centres.height_loss
    (div_pos r.window.gamma.1 (by norm_num : (0 : ℝ) < 8))
  filter_upwards [r.has_branches, r.round.asc.tendsto_atTop.eventually hloss,
    r.round.height b.model.centres.scales] with i hb hl ht
  obtain ⟨ρ, hp, hu, hlow, hg⟩ := h.2 i
  refine ⟨ρ, hp, hu, hlow, ?_⟩
  intro E _ q N _ D B Y a ha
  let : NumberField (fixedField f E) := fixed_numberField E
  obtain ⟨a', ha', h'⟩ := r.unmarked_height E i B hl
  obtain ⟨S⟩ := Graph.choose Y (b.model.centres.independent (fixedField f E))
    (r.graph_degree E i).1 hg (hb E) (a * a') (mul_ne_zero ha ha')
  have hn := S.avoids
  rw [map_mul, mul_ne_zero_iff] at hn
  have hh := h' S.s hn.2
  refine ⟨{ S with avoids := hn.1 }, ?_⟩
  apply ht ρ _ hp hlow
  exact hh.trans (mul_le_mul_of_nonneg_left S.gives.height (by positivity))

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
