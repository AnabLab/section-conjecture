import SectionConjecture.LogBound.SeedEstimates.FiniteDeskMarks
import SectionConjecture.LogBound.AbelianPanel.OriginOffset
import Mathlib.Topology.DiscreteSubset

/-!
# Finite offsets for every marked origin in the compact window

The selected marks over the original points need not be the actual
starting marks of the outgoing legs. Keep every lift in the window
over the finitely many possible evaluations. A covering map has discrete
fibres, so this enlarged collection of marks is still finite.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems

namespace JetChart

variable {K : IntermediateField ℚ ℂ} {D : Desk K}
    {k : Type} [Field k] {I : Type}

/-- All lifts in the window, before choosing a place or a pairing. -/
def originMarks (D : Desk K) (W : Set D.Mark) (u : I → D.A →+* k) : Set D.Mark :=
  {o | o ∈ W ∧ ∃ (i : I) (ψ : k →+* ℂ), D.eval o = ψ.comp (u i)}

theorem finite_originMarks [StronglyLocallyContractibleSpace D.Pt] [ConnectedSpace D.Pt]
    [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite I]
    {W : Set D.Mark} (comp : IsCompact W) (u : I → D.A →+* k) :
    (originMarks D W u).Finite := by
  let V := ⋃ i, Set.range fun ψ : k →+* ℂ => ψ.comp (u i)
  have hv : V.Finite := Set.finite_iUnion fun i => finite_desk_places (D := D) (u i)
  let S := (fun q : D.Pt => q.toRingHom) ⁻¹' V
  have hs : S.Finite := hv.preimage (by
    intro a _ b _ h
    exact Sol.ext (RingHom.congr_fun h))
  have disc : IsDiscrete (D.toHall.loc ⁻¹' S) :=
    hs.isDiscrete.preimage' D.toHall.loc.continuous.continuousOn
      (fun x => ⟨(D.toHall.mark_properties.1 x).1⟩)
  have hf := (comp.inter_right (hs.isClosed.preimage D.toHall.loc.continuous)).finite
    (disc.mono Set.inter_subset_right)
  apply hf.subset
  rintro o ⟨ho, i, ψ, eq⟩
  refine ⟨ho, ?_⟩
  change D.eval o ∈ V
  exact Set.mem_iUnion.mpr ⟨i, ψ, eq.symm⟩

end JetChart

open AGp AbelianPanel

variable {H J : Hall} {G : AGp (Sp H.E)} {h : ℕ}
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} [ExpTheory]
    (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (L₀ : E.total.Lie (base H))

open scoped Classical in
/-- A total choice, so the array can also be indexed at discarded stages.
Only the first branch is used at a retained origin. -/
def offsetAt (o : H.Mark) : Fin h → ℤ :=
  if ho : E.total.exp (base H) L₀ = atMark E.total Z o then
    originOffset m hm hL o L₀ ho
  else 0

theorem offsetAt_eq (o : H.Mark) (ho : E.total.exp (base H) L₀ = atMark E.total Z o) :
    offsetAt m hm hL L₀ o = originOffset m hm hL o L₀ ho := by
  unfold offsetAt
  exact dif_pos ho

/-- The offsets are evaluated after projection along the actual pass. -/
def originOffsets (r : Pass J H) (S : Set J.Mark) : Set (Fin h → ℤ) :=
  (fun o => offsetAt m hm hL L₀ (r.lift o)) '' S

theorem finite_originOffsets (r : Pass J H) {S : Set J.Mark} (finite : S.Finite) :
    (originOffsets m hm hL L₀ r S).Finite :=
  finite.image _

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
