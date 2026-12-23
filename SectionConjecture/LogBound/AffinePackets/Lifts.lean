import SectionConjecture.LogBound.AffinePackets.Auxiliary

/-!
# Realizing the labelled lifts of (12.3) on the affine sample

The local input consists of unmarked points of the graph with the
prescribed parameters. In particular no local branch of the marked
finite cover over the entire ball is needed.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L E : IntermediateField F K} {h N : ℕ} [NeZero N]
  {x : ι → K} {G : Graph E x L}
  {D : Generic A L h N} {B : D.Charts}
  {s : Sample E (G.model B)} {disk : Set (ι → K)}
  {R : Representatives s disk (G.coord B) E.val.toRingHom}

/-- One lift to the auxiliary algebra over each retained base value. -/
structure Extensions (Y : Auxiliary G B)
    (R : Representatives s disk (G.coord B) E.val.toRingHom) where
  eval : R.reps → Y.V →ₐ[E] K
  base : ∀ i j, eval i (Subalgebra.inclusion Y.incl (G.parameters j)) =
    lift s i.val (G.coord B j)

namespace Auxiliary

variable (Y : Auxiliary G B)

/-- Each arbitrary choice of unmarked branches with these parameters
extends, after just one open condition on the sample. -/
theorem extend_all [CharZero F] [IsAlgClosed K] (hx : AlgebraicIndependent E x)
    (hd : 0 < (E ⊔ adjoin F (Set.range x)).relfinrank L) :
    ∃ a : G.model B, a ≠ 0 ∧
    ∀ (s : Sample E (G.model B)), s.point a ≠ 0 →
    ∀ {disk : Set (ι → K)} (R : Representatives s disk (G.coord B) E.val.toRingHom)
      (u : R.reps → G.ring →ₐ[E] K), (∀ i, u i ∘ G.parameters = lift s i.val ∘ G.coord B) →
      ∃ X : Extensions Y R, ∀ i y, X.eval i (Subalgebra.inclusion Y.incl y) = u i y := by
  obtain ⟨a, ha, he⟩ := Y.extension hx hd
  refine ⟨a, ha, ?_⟩
  intro t ht Ω R u hu
  have hτ (i : R.reps) :
      (lift t i.val).comp (algebraMap E (G.model B)) = E.val.toRingHom := by
    refine Eq.trans ?_ (R.over i.val i.property)
    ext z
    change i.val (t.point (algebraMap E _ z)) = _
    rw [t.point.commutes]
    rfl
  choose v hv using fun i => he (u i) (lift t i.val) (hτ i) (hu i)
    (show i.val (t.point _) ≠ 0 from (map_ne_zero i.val).mpr ht)
  refine ⟨⟨v, fun i j => ?_⟩, hv⟩
  rw [hv]
  exact congrFun (hu i) j

end Auxiliary

namespace Extensions

variable {Y : Auxiliary G B} (X : Extensions Y R)

/-- All conjugates of the chosen point on the same closed sample. -/
def lifts : R.Lifts D.H where
  point i g := (X.eval i).toRingHom.comp (Y.labels.branch g).toRingHom
  «over» i g := by
    ext z
    exact ((X.eval i).comp (Y.labels.branch g)).commutes z
  base i g := by
    funext j
    have hj : Y.labels.branch g (G.coord B j) =
        Subalgebra.inclusion Y.incl (G.parameters j) := by
      apply Subtype.ext
      exact G.conjugate_fixed g (G.ring_le (G.parameters j).property)
    exact (congrArg (X.eval i) hj).trans (X.base i j)
  distinct i := Y.labels.injective (X.eval i).toRingHom

/-- The actual residue field embedding on the chosen conjugate. -/
theorem evaluates (i : R.reps) (g : D.H) (y : G.model B) :
    X.lifts.embedding (i, g) (s.point y) = X.eval i (Y.labels.branch g y) :=
  DFunLike.congr_fun (X.lifts.realizes (i, g)) y

end Extensions

end
end SectionConjecture.LogBound.AffinePackets.Graph
