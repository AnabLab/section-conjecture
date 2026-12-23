import SectionConjecture.LogBound.AffinePackets.Offset

/-!
# Full torsion markings at all embeddings of the residue field

In Proposition 12.1 the arithmetic point is chosen before the
archimedean embedding. A single embedding into the original completed
closure detects injectivity on the torsion tuple. It then suffices to
count torsion points over any algebraically closed target field.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound

open Marking

noncomputable section

namespace Marking.Basis

/-- An injective marking has full image if its rank is correct. -/
theorem of_rank {V : Type} [AddCommGroup V] {h N : ℕ} [NeZero N]
    (b : Basis h N V) (f : Records h N →+ V) (hf : Function.Injective f) :
    ∃ a : Basis h N V, ∀ i, f i = a.map i := by
  choose g hg using fun i => b.onto (f i) (by rw [← map_nsmul, killed, map_zero])
  have inj : Function.Injective g := by
    intro i j eq
    exact hf ((hg i).symm.trans ((congrArg b.map eq).trans (hg j)))
  refine ⟨⟨f, hf, ?_⟩, fun i => rfl⟩
  intro v hv
  obtain ⟨z,rfl⟩ := b.onto v hv
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj z
  exact ⟨i, (hg i).symm⟩

end Marking.Basis

namespace AffinePackets.Graph.Points

open Extensions

variable {F K ι : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosed K]
  {A : AbVar F} {L E : IntermediateField F K} {h N : ℕ} [NeZero N]
  {x : ι → K} {G : Graph E x L} {D : Generic A L h N} {B : D.Charts}
  (P : Points G B) (s : Sample E (G.model B)) [Algebra F s.L] [IsScalarTower F E s.L]

/-- Injectivity is a property of the original residue-field tuple. -/
theorem injective :
    Function.Injective (fun z => A.map (specialization s) (P.b z)) := by
  have : Algebra.IsAlgebraic F s.L := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let e : s.L →ₐ[F] K := IsAlgClosed.lift
  obtain ⟨b,hb⟩ := P.full_basis (e.comp (specialization s))
  intro i j h
  apply b.inj
  rw [← hb i, ← hb j, A.map_comp, A.map_comp]
  exact congrArg (A.map e) h

variable [Algebra.IsAlgebraic ℚ F]

/-- Apply this with the algebra structure on the target induced by
the chosen embedding. Every embedding gets the same global tuple. -/
theorem at_field {M : Type} [Field M] [Algebra F M] [IsAlgClosed M]
    (σ : s.L →ₐ[F] M) {a : ℕ}
    (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞)) (hh : h = 2 * a) :
    ∃ b : Basis h N (A.Point M),
      ∀ z, A.map σ (A.map (specialization s) (P.b z)) = b.map z := by
  obtain ⟨b⟩ := Basis.exists_for A M ha (NeZero.pos N)
  have basis : Nonempty (Basis h N (A.Point M)) := hh.symm ▸ ⟨b⟩
  obtain ⟨b'⟩ := basis
  exact b'.of_rank ((A.map σ).comp ((A.map (specialization s)).comp P.translations))
    ((A.map_injective σ).comp (P.injective s))

end AffinePackets.Graph.Points

end
end SectionConjecture.LogBound
