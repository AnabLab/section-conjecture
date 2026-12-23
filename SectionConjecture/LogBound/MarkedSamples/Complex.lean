import SectionConjecture.LogBound.MarkedSamples.Basis

/-!
# The complex reading of the alternative divisions

Proposition 12.1(1) (`prop:two`). At every complex embedding the
uniform list of alternatives maps bijectively to the whole fibre
of multiplication by D. The algebra structure on the complex numbers
is always the one induced by that embedding.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph.Points

open Marking Extensions

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L E : IntermediateField F K} {h : ℕ} {c : Tower}
  {x : ι → K} {G : Graph E x L} {D : Generic A L h c.n} {B : D.Charts}
  (P : Points G B) (s : Sample E (G.model B)) [Algebra F s.L] [IsScalarTower F E s.L]

/-- Common abelian coordinate of the marked point, already over the residue field. -/
def common : A.Point s.L := A.map (specialization s) (c.n • P.r)

/-- The points Q of the proposition. -/
def divisionList (z : Records h c.n) (w : Records h c.D) : A.Point s.L :=
  c.N • P.alternative s z w

theorem divisionList_projects (z : Records h c.n) (w : Records h c.D) :
    c.T • P.divisionList s z w = P.common s := by
  rw [divisionList, ← mul_smul, Nat.mul_comm, common]
  exact P.projects s z w

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed K] [NeZero c.n]

/-- All complex places, with no restriction on the original embedding of F. -/
theorem complex {a : ℕ} (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞))
    (hh : h = 2 * a) (σ : s.L →+* ℂ) :
    let _ : Algebra F ℂ := (σ.comp (algebraMap F s.L)).toAlgebra
    ∃ (t : s.L →ₐ[F] ℂ) (b : Basis h c.n (A.Point ℂ)), t.toRingHom = σ ∧
      (∀ i, A.map t (A.map (specialization s) (P.b i)) = b.map i) ∧
      ∀ (z : Records h c.n) (y : A.Point ℂ),
        c.D • y = c.D • (c.N • A.map t (P.shifted s z)) ↔
        ∃! w, A.map t (P.divisionList s z w) = y := by
  intro alg
  let t : s.L →ₐ[F] ℂ := ⟨σ, fun _ => rfl⟩
  obtain ⟨b,hb⟩ := P.at_field s t ha hh
  exact ⟨t, b, rfl, hb, P.enumerate s (A.map t) b hb⟩

end
end SectionConjecture.LogBound.AffinePackets.Graph.Points
