import SectionConjecture.LogBound.AffinePackets.Evaluations
import SectionConjecture.LogBound.Fibres.Receivers

/-!
# Simultaneous arithmetic and local readings of (12.4)

Choose the comparison root once per retained parameter value. The
shifted global division and all alternative markings live over the
residue field. On every receiving embedding their values are the
corresponding offsets from the chosen comparison root.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L E : IntermediateField F K} {h : ℕ} {c : Tower}
  {x : ι → K} {G : Graph E x L}
  {D : Generic A L h c.n} {B : D.Charts}
  (P : Points G B) (s : Sample E (G.model B))
  [Algebra F s.L] [IsScalarTower F E s.L]

namespace Points

/-- One global shift z of the marked division. -/
def shifted (z : Records h c.n) : A.Point s.L :=
  A.map (Extensions.specialization s) (P.r - P.b z)

/-- The full list of alternatives, independent of the offset ν. -/
def alternative (z : Records h c.n) (w : Records h c.D) : A.Point s.L :=
  P.shifted s z + A.map (Extensions.specialization s) (P.b (c.shift w))

theorem projects (z : Records h c.n) (w : Records h c.D) :
    c.n • P.alternative s z w = A.map (Extensions.specialization s) (c.n • P.r) := by
  have ht (y : Records h c.n) : c.n • P.b y = 0 := by
    apply Equations.injective A (G.down B)
    rw [map_nsmul, P.basis, D.b.annihilated, map_zero]
  rw [alternative, shifted, ← map_add, ← map_nsmul, smul_add, smul_sub, ht, ht,
    sub_zero, add_zero]

/-- Proposition 12.1(1) after any transport carrying the torsion to
a full basis. This includes markings at the complex places. -/
theorem enumerate {V : Type} [AddCommGroup V] (t : A.Point s.L →+ V)
    (b : Basis h c.n V)
    (hb : ∀ y, t (A.map (Extensions.specialization s) (P.b y)) = b.map y)
    (z : Records h c.n) (y : V) :
    c.D • y = c.D • (c.N • t (P.shifted s z)) ↔
      ∃! w : Records h c.D, t (c.N • P.alternative s z w) = y := by
  simp only [map_nsmul, alternative, map_add, hb]
  exact c.enumeration b _ _

end Points

namespace Extensions

variable [NeZero c.n] {s : Sample E (G.model B)} [Algebra F s.L] [IsScalarTower F E s.L]
  {disk : Set (ι → K)} {Y : Auxiliary G B}
  {R : Representatives s disk (G.coord B) E.val.toRingHom}
  (X : Extensions Y R) (P : Points G B) [CharZero F] [IsAlgClosed K]

/-- (12.4) at the labelled embedding. Its basis is the image of the
same global torsion tuple for all requested offsets. -/
theorem local_offset (i : R.reps) (g : D.H) (v z : Records h c.n)
    (w : Records h c.D) (ν : Fin h → ℤ) (r₀ : A.Point K)
    (hr : A.map (X.atBase i) (P.r - P.b v) = r₀)
    (he : g • v = z + c.request w ν) :
    ∃ b : Basis h c.n (A.Point K),
      (∀ y, A.map (X.hom i g) (A.map (specialization s) (P.b y)) = b.map y) ∧
      A.map (X.hom i g) (P.alternative s z w) =
        r₀ + (c.shortBasis b).map (reduce c.N ν) ∧
      A.map (X.hom i g) (c.N • P.alternative s z w) = c.N • r₀ := by
  obtain ⟨b, hb⟩ := X.basis P i g
  have hrec := X.record P i g v
  rw [hr, he, hb, map_add] at hrec
  have hs : A.map (X.hom i g) (P.shifted s z) = r₀ + b.map (c.request w ν) := by
    rw [Points.shifted, map_sub, map_sub, hrec, hb]
    abel
  have ha := c.offset b _ _ w ν hs
  refine ⟨b, hb, ?_⟩
  rw [map_nsmul, Points.alternative, map_add, hb]
  exact ha

end Extensions

end
end SectionConjecture.LogBound.AffinePackets.Graph
