import SectionConjecture.LogBound.SeedEstimates.OriginalFrame
import SectionConjecture.LogBound.SeedEstimates.PreparedBand

/-!
# Read the two sides of the marked quotient from finite factors

Trmark 189–211, 305–319, 372–379. The finite frame factors belong to
the two original lattices. Read them at the same ordered marks along
the same route. The paths used to put coordinates on the final fibre
are arbitrary. Keep the Tate unit fixed in the comparison of routes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix Transport JointPlan.Centres JointPlan.Centres.Restriction
open AlgebraicGeometry MarkedCharts LevelTorsors EtalePathAction FlagChanges

attribute [local instance] Clarity.holds

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {W : FI} {m n : ℕ}

variable {H : Hall} (f : Pass H D.1)

/-- Pull the two lattices along the same pass. In particular this allows
the projection from the extra punctured line used to price the input. -/
structure Pair (a : p.ArithmeticMarking) (f : Pass H D.1) (j : ℕ) where
  U : Torsor H.A (GL s.root.n.α (ZMod (2 ^ j)))
  input : IsFrameTorsor (a.integral.pull f).onAnchorZ j U
  V : Torsor H.A (GL (PeriodFlags.Ix h d R) (ZMod (2 ^ j)))
  output : IsFrameTorsor (a.output.pull f).onAnchorZ j V

/-- Keep the precise input factor. An output frame can be chosen for
the comparison even when it is absent from the priced product. -/
def withInput {j : ℕ} (U : Torsor H.A (GL s.root.n.α (ZMod (2 ^ j))))
    (hU : IsFrameTorsor (a.integral.pull f).onAnchorZ j U) : a.Pair f j :=
  let ex := exists_frameTorsor (a.output.pull f).onAnchorZ
    (a.output.pull f).continuous_onAnchorZ j
  ⟨U, hU, ex.choose, ex.choose_spec⟩

namespace Pair

variable {a f} {j : ℕ} (m₀ : a.Pair f j) (v w : H.Mark)
  (r : H.Route (H.loc v) (H.loc w))
  (z : Line (H.loc H.zero).toRingHom (H.loc w).toRingHom)

/-- Read the input at the higher precision, before adjusting the lattice. -/
def original {k : ℕ} (hk : k ≤ j) : GL s.root.n.α (ZMod (2 ^ k)) :=
  (LevelTorsors.reduce hk (m₀.input.matrix z (m₀.input.tag.frame w)))⁻¹ *
    LevelTorsors.reduce hk (m₀.input.matrix z (r.sol (m₀.input.tag.frame v)))

theorem original_eq {k : ℕ} (hk : k ≤ j) :
    m₀.original v w r z hk = GeneralLinearGroup.map (PadicInt.toZModPow k)
      (a.input (f.lift v) (f.lift w) (f.sendLift v w r)) := by
  refine (m₀.input.relative z hk (m₀.input.tag.frame_transport v w r)).trans ?_
  refine (reduce_level (a.integral.pull f).onAnchorZ hk (H.moor v w r)).trans ?_
  rw [← a.integral_pull, ← ArithmeticSystem.Integral.onAnchorZ_moor]
  rfl

/-- Current frame on the left, frame carried from the first mark on the
right, in the independently chosen output basis. -/
def active (B : Region) (hb : B.len ≤ j) (c : (Word B)ˣ) :
    AddAut (Columns (PeriodFlags.Ix h d R) B) :=
  twistMatrix c ((LevelTorsors.reduce hb (m₀.output.matrix z (m₀.output.tag.frame w)))⁻¹ *
    LevelTorsors.reduce hb (m₀.output.matrix z (r.sol (m₀.output.tag.frame v))))

theorem active_eq (B : Region) (hb : B.len ≤ j) (c : (Word B)ˣ) :
    m₀.active v w r z B hb c =
      bandMatrix B c (a.output.trZ (f.lift v) (f.lift w) (f.sendLift v w r)) := by
  have he : (a.output.pull f).trZ v w r =
      a.output.trZ (f.lift v) (f.lift w) (f.sendLift v w r) := by
    apply ArithmeticSystem.Integral.up_injective
    rw [ArithmeticSystem.Integral.up_trZ, ArithmeticSystem.Integral.up_trZ]
    rfl
  rw [← he]
  exact congrArg (twistMatrix c) (m₀.output.carried v w r z hb)

end Pair

variable {j : ℕ} {f}

/-- Each comparison uses the ordered pair of marks, their actual route
and the same endpoint ratio as the nominated jet. Changing the chart
or route while retaining the original finite reading leaves the
permutation unchanged, at fixed endpoints and Tate unit. -/
theorem read_quotient (m₀ : a.Pair f j) (b : Module.Basis W.α ℤ (a.adjusted m n))
    (u : Restriction W h d R) (l t : u.Basis) (hm : 0 < m) (hn : 0 < n)
    (hu : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = a.clear.columns z.val.val)
    (v w : H.Mark) (r : H.Route (H.loc v) (H.loc w))
    (z : Line (H.loc H.zero).toRingHom (H.loc w).toRingHom)
    (B : Region) (hj : B.len + (↑(m * n) : ℤ_[2]).valuation ≤ j)
    {S : PadicSchanuel.Polylogarithm.Shape} {y : S.Q → ℂˣ}
    (α β : TorusActions.Endpoint (2 ^ B.len) y) :
    let c := α.ratio β ^ S.D
    let e := fun q => bandMatrix B c (a.markedMatrix b (f.lift v) (f.lift w) (f.sendLift v w q))
    let g := fun q p' => m₀.active v w q p' B (le_trans (Nat.le_add_right ..) hj) c
    let N := Columns u.forgotten.α B
    (∃ (raw : Carries (e r) (l.allowed B) (t.allowed B))
      (k : AddAut N) (s₀ : Columns (PeriodFlags.Ix h d R) B →+ N),
      (∀ x n₀, t.prepared B (raw.restrict ((l.prepared B).symm (x,n₀))) =
        (g r z x, k n₀ + s₀ x)) ∧
      ∀ x : l.allowed B, ∀ p' : N,
        Equiv.prodCongr (g r z).toEquiv (Equiv.refl N) (l.jointRead B x, p') =
          (t.jointRead B (raw.restrict x), p')) ∧
    ∀ q z', m₀.original v w r z hj = m₀.original v w q z' hj →
      e r = e q ∧ ∀ (Z : Type), Equiv.prodCongr (g r z).toEquiv (Equiv.refl Z) =
        Equiv.prodCongr (g q z').toEquiv (Equiv.refl Z) := by
  intro c e g N
  constructor
  · dsimp only [g]
    rw [Pair.active_eq]
    exact a.prepared_band b u l t hm hu hc (f.lift v) (f.lift w) (f.sendLift v w r) B c
  · intro q z' eq
    rw [Pair.original_eq, Pair.original_eq] at eq
    obtain ⟨he, _, hperm⟩ := a.prepared_level b u l t hm hu hc hn
      (f.lift v) (f.lift w) (f.sendLift v w r) (f.sendLift v w q) B c eq
    refine ⟨he, fun Z => ?_⟩
    dsimp only [g]
    rw [Pair.active_eq, Pair.active_eq]
    exact hperm Z

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
