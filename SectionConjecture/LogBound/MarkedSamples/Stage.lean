import SectionConjecture.LogBound.Markings.Cost
import SectionConjecture.LogBound.AffinePackets.Auxiliary
import SectionConjecture.LogBound.Fibres.Translations

/-!
# The actual graph and marking over the enlarged coefficient field

Proposition 12.1 (`prop:two`). The same arithmetic graph gives the
affine rank, the projected point and the Kummer translations. Enlarging
the field and multiplying the projected point cost a fixed number of
bits in (12.2), before choosing the closed sample.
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

/-- The unmarked affine graph at a position on the original subsequence. -/
def affineGraph (i : ℕ) :
    Graph (fixedField f E) b.model.centres.base (r.ground E i) where
  generators := Set.range b.model.centres.base ∪
    Set.range (b.model.centres.point (r.round.index i))
  finite := (Set.finite_range _).union (Set.finite_range _)
  base := Set.subset_union_left
  generates := by rw [adjoin_union, ← sup_assoc, r.ground_eq]; rfl

/-- Arithmetic coordinates in this graph ring. -/
def entry (i : ℕ) (j : ((c.s ⊕ c.t) ⊕ Fin n) ⊕ b.model.params) :
    (r.affineGraph E i).ring :=
  ⟨b.model.centres.point (r.round.index i) j,
    Algebra.subset_adjoin (Or.inr (Set.mem_range_self j))⟩

variable [FiniteDimensional f.π.F E]

theorem fixed_numberField : NumberField (fixedField f E) := by
  let : NumberField f.π.F := NumberField.of_module_finite ℚ _
  have : FiniteDimensional f.π.F (fixedField f E) := finiteDimensional_sup _ _
  exact NumberField.of_module_finite f.π.F _

/-- The affine rank identity used in the mass estimate of (12.3). -/
theorem affine_degree (i : ℕ) {h N : ℕ} [NeZero N]
    {D : Generic f.π.A (r.ground E i) h N} (B : D.Charts) :
    0 < sheetDegree (fixedField f E) ((r.affineGraph E i).coord B) ∧
    Module.finrank ℚ (fixedField f E) *
        sheetDegree (fixedField f E) ((r.affineGraph E i).coord B) =
      r.degreeFactor E i * Nat.card D.H := by
  let : NumberField (fixedField f E) := fixed_numberField E
  have hx := b.model.centres.independent (fixedField f E)
  refine ⟨(r.affineGraph E i).positive B hx (r.graph_degree E i).1, ?_⟩
  rw [(r.affineGraph E i).sheet_degree B hx, ← mul_assoc]
  rfl

/-- A marking with all required translations, before taking a sample. -/
theorem marking {M d : ℕ} (hM : 0 < M) (hd : Module.finrank f.π.F E * M ≤ 2 ^ d)
    (i : ℕ) (hi : (r.increase d).feasible i) :
    let T := (r.increase d).tower i hi
    let _ : NeZero T.n := ⟨T.full.ne'⟩
    ∃ D : Generic f.π.A (r.ground E i) (2 * f.π.a) T.n,
      T.n • D.r = M • b.projected f.π (r.round.index i) ∧
        ∀ z : Records (2 * f.π.a) T.n, ∃ g : D.H, ∀ y, g • y = y + T.M • z := by
  intro T inst
  have ht : T.n = 2 ^ (r.level i + r.level i) := by rw [pow_add]; rfl
  have hg := (r.round.good i).1
  have hf := hg.translations.enlarge E hM hd
  obtain ⟨P,hP⟩ := hg.multiple E M
  obtain ⟨R,hR⟩ := (hf (r.level i + r.level i)).1
  obtain ⟨D, hp, _⟩ := Generic.exists_for f.π.dim P R (n := T.n) (by rw [ht, hR, hP])
  refine ⟨D, D.division.trans (by rw [hp]; exact hP), D.all_records ht ?_⟩
  rw [hp, hP]
  exact hf

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
