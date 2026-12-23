import SectionConjecture.LogBound.AffinePackets.Offset

/-!
# The offset and the unmarked coordinates on the counted embeddings

In Proposition 12.1, the sets whose masses enter (12.3) consist of
embeddings satisfying (12.4) with the same algebraic marking. At any
such embedding the unmarked coordinates are those of the local branch
used to select the initial record.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F ι : Type} [Field F] [CharZero F] {p : ℕ} [Fact p.Prime]
  [Algebra F ℂ_[p]] {A : AbVar F} {L E : IntermediateField F ℂ_[p]}
  {h : ℕ} {c : Tower} [NeZero c.n] {x : ι → ℂ_[p]} {G : Graph E x L}
  {D : Generic A L h c.n} {B : D.Charts}
  {s : Sample E (G.model B)} [Algebra F s.L] [IsScalarTower F E s.L]
  {disk : Set (ι → ℂ_[p])} {Y : Auxiliary G B}
  {R : Representatives s disk (G.coord B) E.val.toRingHom}

omit [NeZero c.n] [CharZero F] in
theorem le_model (G : Graph E x L) (B : D.Charts) : G.ring ≤ G.model B :=
  Algebra.adjoin_mono Set.subset_union_left

namespace Extensions

variable (X : Extensions Y R)

omit [Algebra F s.L] [IsScalarTower F E s.L] [CharZero F] in
theorem evaluates_unmarked (i : R.reps) (g : D.H) (y : G.ring) :
    X.lifts.embedding (i,g) (s.point (Subalgebra.inclusion (G.le_model B) y)) =
      X.eval i (Subalgebra.inclusion Y.incl y) := by
  rw [X.evaluates]
  apply congrArg (X.eval i)
  apply Subtype.ext
  exact G.conjugate_fixed g (G.ring_le y.property)

/-- Choose the initial records before the common shift and all requests. -/
theorem receiving (P : Points G B) (r₀ : R.reps → A.Point ℂ_[p])
    (hr : ∀ i, c.n • r₀ i = c.n • A.map (X.atBase i) P.r) :
    ∃ seed : R.reps → Records h c.n, ∀ z w ν τ, τ ∈ X.lifts.receiver seed z w ν →
      ∃ (i : R.reps) (φ : s.L →ₐ[F] ℂ_[p]) (b : Basis h c.n (A.Point ℂ_[p])),
        φ.toRingHom = τ ∧ τ.comp (algebraMap E s.L) = E.val.toRingHom ∧
        (∀ y : G.ring, τ (s.point (Subalgebra.inclusion (G.le_model B) y)) =
          X.eval i (Subalgebra.inclusion Y.incl y)) ∧
        (∀ y, A.map φ (A.map (specialization s) (P.b y)) = b.map y) ∧
        A.map φ (P.alternative s z w) = r₀ i + (c.shortBasis b).map (reduce c.N ν) ∧
        A.map φ (c.N • P.alternative s z w) = c.N • r₀ i := by
  obtain ⟨seed, hseed⟩ := X.seeds P r₀ hr
  refine ⟨seed, ?_⟩
  intro z w ν τ hτ
  obtain ⟨⟨i,g⟩, he, rfl⟩ := hτ
  obtain ⟨b, hb, hv⟩ := X.local_offset P i g (seed i) z w ν (r₀ i) (hseed i) he
  exact ⟨i, X.hom i g, b, rfl, X.extends_place i g, X.evaluates_unmarked i g, hb, hv⟩

end Extensions

end
end SectionConjecture.LogBound.AffinePackets.Graph
