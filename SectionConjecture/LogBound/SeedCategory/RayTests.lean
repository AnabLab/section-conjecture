import SectionConjecture.LogBound.SeedCategory.FaceRays
import SectionConjecture.LogBound.SeedCategory.FaceTests

/-!
# The finite list for two rays on one detector

At an ordinary mark, agreement on coordinates and constants fixes all
face values. For the internal comparison the list explicitly includes
the polynomial coefficients themselves. We only need agreement on
that finite list and never transfer a map on the entire coefficient ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups HodgeMetric Availability
open scoped Classical

variable {R P : Type} [CommRing R] {n : FI}

private def entries {I : Type} (M : Matrix n n (MvPolynomial I R)) : Set R :=
  ⋃ a, ⋃ b, Set.range (fun m => (M a b).coeff m)

private theorem finite_entries {I : Type} (M : Matrix n n (MvPolynomial I R)) :
    (entries M).Finite := by
  refine Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_
  let p := M a b
  refine ((p.support.finite_toSet.image (fun m => p.coeff m)).insert 0).subset ?_
  rintro _ ⟨m, rfl⟩
  by_cases h : p.coeff m = 0
  · exact Or.inl h
  · exact Or.inr ⟨m, MvPolynomial.mem_support_iff.mpr h, rfl⟩

variable [Tangent.Current] {Y : HodgeEstimate n}
    {φ : P → R →+* ℂ} {j : P → EmbeddingReturn Y.B.D} {g : GaugeAt φ Y j}

namespace Formula

variable (c : Formula g) (s t : R)

/-- Keep all axes, the base coordinates, both slopes and the
coefficients of every frame and connection entry. -/
def tests : Set R :=
  insert s (insert t (faceTests Y.B.face g.f ∪
    ((entries c.Pg ∪ entries c.Qg) ∪ ⋃ i, entries (c.Pω i) ∪ entries (c.Qω i))))

theorem finite_tests : (c.tests s t).Finite :=
  (((finite_faceTests _ _).union (((finite_entries _).union (finite_entries _)).union
    (Set.finite_iUnion fun _ => (finite_entries _).union (finite_entries _)))).insert t).insert s

/-- A single test applies to every monomial, also to a coefficient
that vanishes after specialization. -/
theorem read_tests {T : Type} {l r : R → T}
    (h : ∀ x ∈ c.tests s t, l x = r x) :
    l s = r s ∧ l t = r t ∧
    (∀ x ∈ faceTests Y.B.face g.f, l x = r x) ∧
    ∀ a b m, l ((c.Pg a b).coeff m) = r ((c.Pg a b).coeff m) ∧
      l ((c.Qg a b).coeff m) = r ((c.Qg a b).coeff m) ∧
      ∀ i, l ((c.Pω i a b).coeff m) = r ((c.Pω i a b).coeff m) ∧
        l ((c.Qω i a b).coeff m) = r ((c.Qω i a b).coeff m) := by
  simp only [tests, Set.forall_mem_insert, Set.forall_mem_union,
    Set.forall_mem_iUnion, entries, Set.forall_mem_range] at h
  obtain ⟨hs, ht, hf, ⟨hp, hq⟩, hw⟩ := h
  exact ⟨hs, ht, hf, fun a b m => ⟨hp a b m, hq a b m,
    fun i => ⟨(hw i).1 a b m, (hw i).2 a b m⟩⟩⟩

/-- At a marked return these tests recover the entire ordinary
face map and both slopes from the single evaluation. -/
theorem recover (p : P) (ρ : R →+* ℂ)
    (h : ∀ x ∈ c.tests s t, ρ x = φ p x) :
    ρ s = φ p s ∧ ρ t = φ p t ∧ ρ.comp g.f = Y.B.D.eval (j p).y := by
  obtain ⟨hs, ht, hc, -⟩ := c.read_tests s t (l := ρ) (r := φ p) h
  exact ⟨hs, ht, (face_ext Y.B.face g.f ρ (φ p) hc).trans (g.returnAt p)⟩

end Formula
end SectionConjecture.LogBound.SeedCategory.GenericArcs
