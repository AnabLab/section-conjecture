import SectionConjecture.LogBound.MarkedSamples.Stage
import SectionConjecture.LogBound.MarkedSamples.Sample
import SectionConjecture.LogBound.Branches.Rescale
import SectionConjecture.LogBound.Scales.Packets

/-!
# Local conditions on the actual affine packet graph

Proposition 12.1(3) and (11.1) (`eq:scaledbounds`). Use the branch
over the dyadic parameter disk at exactly the position selected on the
rounded subsequence. The proximity bound holds on the entire finite
tuple, with the original exponent.
-/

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

/-- Proximity to the original input, including the vector extension. -/
def Nearby (i : ℕ) (g : (r.affineGraph E i).ring →ₐ[fixedField f E] ℂ_[p]) : Prop :=
  dist (fun j => g (r.entry E i (.inl j))) (c.input u) ≤
    Real.exp (-((r.round.k i : ℝ) ^ (1 + r.window.γ / 8)))

/-- Parameter disk of the unrounded approximation. -/
def disk (i : ℕ) :=
  omega b.model.centres.base (b.model.centres.scale (r.round.index i))

private theorem radius :
    ∀ᶠ i in atTop,
      Real.exp (-(b.model.centres.scale (r.round.index i) : ℝ) / 4) ≤
        Real.exp (-((r.round.k i : ℝ) ^ (1 + r.window.γ / 8))) := by
  have ht := b.model.centres.scales.comp r.round.asc.tendsto_atTop
  have hr := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hγ := div_pos r.window.gamma.1 (by norm_num : (0 : ℝ) < 16)
  filter_upwards [ht.eventually_ge_atTop 1, ((tendsto_rpow_atTop hγ).comp hr).eventually_ge_atTop 4]
    with i hi h
  apply r.round.distance i hi
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff]
  have hk : (0 : ℝ) < b.model.centres.scale (r.round.index i) := by exact_mod_cast hi
  rw [Real.rpow_sub hk, Real.rpow_one]
  exact div_le_div_of_nonneg_left hk.le (by norm_num) h

/-- Simultaneous on the entire disk and over all fixed finite fields. -/
theorem has_branches :
    ∀ᶠ i in atTop, ∀ (E : IntermediateField f.π.F ℂ_[p]) [FiniteDimensional f.π.F E],
      (r.affineGraph E i).HasBranches (r.disk i) (r.Nearby E i) := by
  filter_upwards [r.centre, r.radius, r.round.asc.tendsto_atTop.eventually
    b.model.centres.unmarked] with i hc hr hu
  intro E _ z hz
  let : NumberField (fixedField f E) := fixed_numberField E
  obtain ⟨g, hg, near⟩ := hu (fixedField f E) z hz
  refine ⟨g, funext (fun j => hg j _), ?_⟩
  apply (dist_pi_le_iff (Real.exp_pos _).le).mpr
  intro j
  apply (IsUltrametricDist.dist_triangle_max _ (b.model.point (r.round.index i) j) _).trans
  refine max_le ?_ ((dist_le_pi_dist _ _ j).trans hc)
  rw [dist_eq_norm]
  exact (near (.inl j) (r.entry E i (.inl j)).property).trans hr

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
