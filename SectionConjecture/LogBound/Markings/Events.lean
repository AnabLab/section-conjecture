import SectionConjecture.LogBound.Scales.Packets
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Counting embeddings for one record of a marked point

In Proposition 12.1 (`prop:two`) the field of constants E of a
connected component may admit different embeddings above the fixed
ground data. Each lift specifies its own embedding. We accumulate hits
in the unrestricted set of embeddings of the residue field of the
one chosen closed point.
-/

open Metric MulAction
open scoped BigOperators

namespace SectionConjecture.LogBound.Marking

open Inputs.SplitSheets

noncomputable section

variable {p m : ℕ} [Fact p.Prime] {E : Type} [Field E]
  {C : Cover E m} {a : Fin m → ℂ_[p]} {r : ℝ}

/-- Label the split lifts by the group H of the component. For the
right action of the draft, take H here to be the opposite group.
Separation is required only for two lifts over the same base point. -/
structure SplitLifts (C : Cover E m) (a : Fin m → ℂ_[p]) (r : ℝ) (H : Type) where
  place : H → E →+* ℂ_[p]
  sheet : ∀ g, C.Sheet a r (place g)
  separate : ∀ g h z, z ∈ ball a r → (∀ b, (sheet g).val z b = (sheet h).val z b) → g = h

namespace SplitLifts

variable {H : Type} (s : SplitLifts C a r H) (t : C.Point)

/-- An embedding landing on a lift determines its base parameter, and
hence its lift index. -/
theorem unique {g h : H} {σ : t.D →+* ℂ_[p]}
    (hg : σ ∈ t.hits (s.sheet g)) (hh : σ ∈ t.hits (s.sheet h)) : g = h := by
  obtain ⟨z, hz, hzg⟩ := hg.2
  obtain ⟨w, hw, hwh⟩ := hh.2
  have he : z = w := by
    obtain ⟨φ, hφ, _, h₁⟩ := (s.sheet g).hom z hz
    obtain ⟨ψ, hψ, _, h₂⟩ := (s.sheet h).hom w hw
    funext i
    rw [← h₁, ← h₂, ← hφ, ← hψ, ← hzg, ← hwh]
  subst w
  exact s.separate g h z hz fun b => (hzg b).symm.trans (hwh b)

/-- Union over every lift with the prescribed torsion record. -/
def event {L : Type} [Zero L] [SMul H L] (z : L) : Set (t.D →+* ℂ_[p]) :=
  {σ | ∃ g : H, g • (0 : L) = z ∧ σ ∈ t.hits (s.sheet g)}

variable [Group H] [Finite H] {L : Type} [Zero L] [MulAction H L]

/-- Orbit-stabilizer before any degree normalization. A translate of
the stabilizer supplies disjoint sets of hits. -/
theorem hits_bound {z : L} (hz : z ∈ orbit H (0 : L)) {A : ℝ}
    (hits : ∀ g : H, A ≤ (Nat.card (t.hits (s.sheet g)) : ℝ)) :
    Nat.card (stabilizer H (0 : L)) * A ≤ (Nat.card (s.event t z) : ℝ) := by
  classical
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hz
  let S := stabilizer H (0 : L)
  let _ : Fintype S := Fintype.ofFinite _
  let X (h : S) := ↥(t.hits (s.sheet (g * h.val)))
  let f : (Σ h : S, X h) → s.event t (g • (0 : L)) := fun ⟨h, σ⟩ =>
    ⟨σ.val, g * h.val, by rw [mul_smul, mem_stabilizer_iff.mp h.property], σ.property⟩
  have inj : Function.Injective f := by
    rintro ⟨h, σ⟩ ⟨h', τ⟩ e
    have he : σ.val = τ.val := congrArg Subtype.val e
    have eq : h = h' := by
      apply Subtype.ext
      exact mul_left_cancel (s.unique t σ.property (he.symm ▸ τ.property :
        σ.val ∈ t.hits (s.sheet (g * h'.val))))
    subst h'
    exact congrArg (Sigma.mk h) (Subtype.ext he)
  have le : (Nat.card (Σ h : S, X h) : ℝ) ≤ Nat.card (s.event t (g • (0 : L))) :=
    Nat.cast_le.mpr (Nat.card_le_card_of_injective f inj)
  rw [Nat.card_sigma, Nat.cast_sum] at le
  apply le_trans _ le
  have lb : ∑ _ : S, A ≤ ∑ h : S, (Nat.card (X h) : ℝ) :=
    Finset.sum_le_sum fun h _ => hits (g * h.val)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] using lb

/-- The normalized estimate in Proposition 12.1. The integer d is
[E₀ : ℚ] times the degree of the unmarked model. The hypothesis on
degrees expresses the passage to the relative constants E = F₀.
The event is measured among *all* embeddings at p. -/
theorem mass [NumberField E] [Finite L] {z : L} (hz : z ∈ orbit H (0 : L))
    {d : ℕ} (degree : Module.finrank ℚ E * C.degree = d * Nat.card H)
    {A : ℝ} (hA : 0 ≤ A)
    (hits : ∀ g : H, A / C.degree ≤ (Nat.card (t.hits (s.sheet g)) : ℝ) / Module.finrank E t.D) :
    A / (d * (Nat.card L : ℝ)) ≤
      (Nat.card (s.event t z) : ℝ) / Nat.card (t.D →+* ℂ_[p]) := by
  have he : 0 < C.degree := C.positive
  have hf : 0 < Module.finrank ℚ E := Module.finrank_pos
  have ht : 0 < (Module.finrank E t.D : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank E t.D)
  have hd : 0 < d := Nat.pos_of_mul_pos_right (degree ▸ Nat.mul_pos hf he)
  have _ : Nonempty (orbit H (0 : L)) := ⟨z, hz⟩
  have ho : 0 < Nat.card (orbit H (0 : L)) := Nat.card_pos
  have hs : 0 < Nat.card (stabilizer H (0 : L)) := Nat.card_pos
  have horb : Nat.card (orbit H (0 : L)) ≤ Nat.card L :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hdeg : (Module.finrank ℚ E : ℝ) * C.degree =
      d * ((Nat.card (orbit H (0 : L)) : ℝ) * Nat.card (stabilizer H (0 : L))) := by
    have heq := Nat.card_congr (orbitProdStabilizerEquivGroup H (0 : L))
    rw [Nat.card_prod] at heq
    exact_mod_cast degree.trans (congrArg (d * ·) heq.symm)
  have hb := s.hits_bound t hz
    (A := A / C.degree * Module.finrank E t.D) (fun g => (le_div_iff₀ ht).mp (hits g))
  rw [@Nat.card_eq_fintype_card (t.D →+* ℂ_[p]) _, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E t.D, Nat.cast_mul]
  calc
    _ ≤ A / (d * (Nat.card (orbit H (0 : L)) : ℝ)) :=
      div_le_div_of_nonneg_left hA (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr horb) (by positivity))
    _ = Nat.card (stabilizer H (0 : L)) * (A / C.degree * Module.finrank E t.D) /
        ((Module.finrank ℚ E : ℝ) * Module.finrank E t.D) := by
      field_simp
      linear_combination A * hdeg
    _ ≤ _ := div_le_div_of_nonneg_right hb (by positivity)

end SplitLifts

private theorem indicator_mean {X : Type} [Fintype X] (A : Set X) :
    (𝔼 x, A.indicator (fun _ => (1 : ℝ)) x) = (Nat.card A : ℝ) / Nat.card X := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, Set.indicator, Finset.sum_boole,
    Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]

/-- Higher markings in Proposition 12.1 can be defined over any finite
extension. The proportion does not change on pulling the event back.
Uses OAI `Arith/Adelic/Defs`, `Emb.expect_comp`. -/
theorem extend [NumberField E] {D : Type} [Field D] [NumberField D]
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (i : E →+* D)
    (A : Set (E →+* K)) :
    (Nat.card ((fun τ : D →+* K => τ.comp i) ⁻¹' A) : ℝ) / Nat.card (D →+* K) =
      (Nat.card A : ℝ) / Nat.card (E →+* K) := by
  rw [← indicator_mean, ← indicator_mean]
  exact OAI.NumberTheory.Transcendence.Arith.Emb.expect_comp i (A.indicator (fun _ => 1))
end
end SectionConjecture.LogBound.Marking
