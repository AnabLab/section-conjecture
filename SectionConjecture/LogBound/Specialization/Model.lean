import SectionConjecture.LogBound.Complexity.Common
import SectionConjecture.LogBound.RelativeHeight.All
import SectionConjecture.LogBound.Specialization.Relations

/-!
# The common equation list on the original affine model

Package the conclusions of Lemma 12.2 (`lem:equations`) on the
principal open on which the undivided point specializes. Use the
height of the original coordinates b of §11. The further estimate
from b to the selected base coordinates A' belongs to Proposition
12.1. As in the manuscript the divisions must stay on the chart.
-/

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations Division Complexity JetHeight

noncomputable section

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {c : x.Coordinates}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {a : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}

namespace Original.Charts.Multiple.Ring

attribute [local instance] completedAlgebra

/-- The original model, before adjoining any projected coordinates. -/
abbrev Base (c : x.Coordinates) (o : x.Original) :=
  Algebra.adjoin k (Set.range (c.entries o))

/-- Restriction of an evaluation to the original model. -/
def restrict {M : Type} [Field M] [Algebra k M] (D : s.Ring c) (g : D.S →ₐ[k] M) :
    Base c o →ₐ[k] M := g.comp (Subalgebra.inclusion D.input)

/-- The equation list and one principal open in the original model.
The coefficient field K, rate a and common exponent e are parameters
because they have to be fixed before the multiple is chosen. -/
structure ListOnOpen (D : s.Ring c) (z : ρ → l.T.R) (a : Rate T.forms)
    (K : IntermediateField ℚ k) (e : ℕ) where
  avoid : Base c o
  nz : avoid ≠ 0
  system : Relations.System k (Slots σ ρ P.a) (2 * P.a)
  forms : Clearing.Forms system.poly
  list : IntegralRows (E := system) a forms
  ground : list.ground.field = K
  local_valid : list.Valid (s.logTuple z)
  extends_point : ∀ {M : Type} [Field M] [Algebra k M] (f : Base c o →ₐ[k] M),
    f avoid ≠ 0 → ∃! g : D.S →ₐ[k] M, D.restrict g = f
  valid : ∀ {M : Type} [Field M] [Algebra k M] (g : D.S →ₐ[k] M),
    D.restrict g avoid ≠ 0 → list.Valid (D.evaluate g z)
  estimate : ∀ R : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {M : Type} [Field M] [CharZero M] [Algebra.IsAlgebraic ℚ M] [Algebra k M]
      (g : D.S →ₐ[k] M), D.restrict g avoid ≠ 0 →
      ∀ (r i : ℕ) (X : Tuple l.T ρ P.a M), T.Allowed r X.q →
        Maps l.sectionAtZero (2 ^ r) X (D.evaluate g z) →
        1 + affineHeight (X.entries u) +
          affineHeight (joint (matrix i (algebraMap k M) (X.entries u) (list.rows r R))) ≤
          C * ((2 : ℝ) ^ r) ^ e *
            (1 + affineHeight (D.restrict g ∘ Specialization.input k (c.entries o)))

/-- Choose the exponent and field before the multiple and the
specialized points, independently of all cutoffs. -/
theorem on_model [Algebra.IsAlgebraic ℚ k] [Fintype σ] [Fintype ρ]
    (T : Tower l.sectionAtZero u) (z : ρ → l.T.R) :
    ∃ (a : Rate T.forms) (K : IntermediateField ℚ k) (e : ℕ),
      FiniteDimensional ℚ K ∧ a.exponent ≤ e ∧
      ∀ (c : x.Coordinates) (s : l.Multiple) (D : s.Ring c), Nonempty (D.ListOnOpen z a K e) := by
  obtain ⟨a⟩ := Rate.exists_for T.forms
  obtain ⟨K, hK, hk⟩ := fixed_field ρ a
  obtain ⟨e, hb⟩ := RelativeHeight.bounds ρ a
  refine ⟨a, K, max a.exponent e, hK, le_max_left _ _, ?_⟩
  intro c s D
  obtain ⟨E, he⟩ := rational (D.S.val ∘ D.tuple u z) (D.tuple_admissible u z) s.J.small
  obtain ⟨H, L, hL⟩ := hk E
  obtain ⟨d, A, hd, hA, ha⟩ := Specialization.simultaneous D.fg D.input D.field he
  refine ⟨⟨d, hd, _, H, L, hL, L.valid (T.valid H ?_), ?_, ?_, ?_⟩⟩
  · rwa [← D.actual z, D.entries]
  · intro M _ _ f hf
    obtain ⟨g, hg, hu, _⟩ := ha f hf
    exact ⟨g, AlgHom.ext hg, fun g' he => hu g' (DFunLike.congr_fun he)⟩
  · intro M _ _ g hg
    obtain ⟨g', _, hu, ht, _⟩ := ha (D.restrict g) hg
    obtain rfl := hu g (fun _ => rfl)
    apply L.valid
    apply T.valid
    rwa [D.entries]
  · intro R
    obtain ⟨B, hB, h⟩ := hb L R
    refine ⟨B * A, one_le_mul_of_one_le_of_one_le hB hA, ?_⟩
    intro M _ _ _ _ g hg r i X hx hy
    obtain ⟨g', _, hu, _, ht⟩ := ha (D.restrict g) hg
    obtain rfl := hu g (fun _ => rfl)
    have hy' := h r i X (D.evaluate g z) hx hy
    rw [D.entries] at hy'
    refine hy'.trans ?_
    rw [mul_right_comm B A, mul_assoc (B * _)]
    have hc : 0 ≤ B := zero_le_one.trans hB
    have hz := affineHeight_nonneg (g ∘ D.tuple u z)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_max_right _ _)) hc)
      ht (by positivity) (by positivity)

end Original.Charts.Multiple.Ring
end
end SectionConjecture.LogBound.Counterexample
