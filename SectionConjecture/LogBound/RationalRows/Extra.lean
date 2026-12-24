import SectionConjecture.LogBound.RationalJets.Validity

/-!
# Fixed costs of adjoining the rational tuple

Lemma 12.2 (`lem:equations`). The additional constants and their
field are chosen from the graph alone, independently of the later
algebraic relations and the division level.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open MvPolynomial Module
open RationalJets Complexity Equations.Jet

variable {k σ τ κ : Type} [Field k] [CharZero k] {P : Data k σ τ}
  {S : Set k} {w : σ → ℕ}

/-- New graph equations use no data from the old list. -/
def extra (P : Data k σ τ) (j : τ) : MvPolynomial (σ ⊕ τ) k :=
  rename Sum.inl (P.den j) * X (Sum.inr j) - rename Sum.inl (P.num j)

/-- A common bound for the entire family, with weight one allowed
on every new variable and weights up to one on the old ones. -/
structure Extra (P : Data k σ τ) where
  constants : Set k
  finite : constants.Finite
  ground : Ground constants
  size : ℕ
  pos : 1 ≤ size
  cost : ∀ v : σ ⊕ τ → ℕ, (∀ i, v i ≤ 1) →
    ∀ j, Built constants v (extra P j) size size

namespace Extra

/-- Choose the graph data before any level or relation is specified. -/
theorem exists_for [Algebra.IsAlgebraic ℚ k] [Finite τ] (P : Data k σ τ) :
    Nonempty (Extra P) := by
  obtain ⟨T, N, ht, hn, h⟩ := Built.family (extra P)
  obtain ⟨G⟩ := Ground.exists_for ht
  exact ⟨⟨T, ht, G, N, hn, fun v hv => by simpa only [mul_one] using h v 1 hv⟩⟩

variable (A : Extra P)

/-- The compositum can be fixed as soon as the two fields are
known, even if the old list of constants has yet to be chosen. -/
theorem compositum (B : Ground S) (hs : S.Finite) [Algebra.IsAlgebraic ℚ k] :
    ∃ G : Ground (S ∪ A.constants), G.field = B.field ⊔ A.ground.field := by
  have := B.finite
  have := A.ground.finite
  obtain ⟨C⟩ := Ground.exists_for (hs.union A.finite)
  refine ⟨⟨B.field ⊔ A.ground.field, IntermediateField.finiteDimensional_sup _ _, ?_, C.den, C.pos, C.integral⟩, rfl⟩
  rintro x (h | h)
  · exact (show B.field ≤ B.field ⊔ A.ground.field from le_sup_left) (B.contains h)
  · exact (show A.ground.field ≤ B.field ⊔ A.ground.field from le_sup_right) (A.ground.contains h)

end Extra

end
end SectionConjecture.LogBound.RationalRows
