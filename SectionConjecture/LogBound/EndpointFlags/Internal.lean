import SectionConjecture.LogBound.EndpointFlags.PairedPaths

/-!
# Internal markings on a fixed paired run

Trmark 348–360 and 397–410. Keep the nominated common and arc
paths and the ordered scalar steps fixed. The two internal markings
can be changed without affecting either permutation, even on the full
label set before restriction to a tap.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.EndpointFlags

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}


variable {q : Shared b K C i} (r s t : Chart Z K h S Y y)

/-- Cancel an internal moving basis on the complete string of characters. -/
theorem Shared.move_through (q : Shared b K C i) :
    q.indices.move (s.raw t) * q.indices.move (r.raw s) = q.indices.move (r.raw t) := by
  apply Equiv.ext
  intro x
  apply q.indices.split.injective
  simp only [Equiv.Perm.mul_apply, Modes.move, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.prodCongr_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  apply AddChar.ext
  intro u
  change (q.indices.split x).2.1 j (s.raw r (t.raw s u)) =
    (q.indices.split x).2.1 j (t.raw r u)
  rw [t.across s r]

/-- The same cancellation on both moving and scalar labels, with all the
Taylor indices of the shared list left in place. -/
theorem Shared.bridge_through (q : Shared b K C i) :
    q.indices.bridge s.torus t.torus (s.raw t) * q.indices.bridge r.torus s.torus (r.raw s) =
      q.indices.bridge r.torus t.torus (r.raw t) := by
  have comm (g : GL b.shape.Wire (Word K)) :
      q.run.act g * q.indices.move (r.raw s) = q.indices.move (r.raw s) * q.run.act g := by
    apply Equiv.ext
    intro x
    apply q.indices.split.injective
    simp only [Equiv.Perm.mul_apply, Modes.move, q.indices.action,
      Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [Modes.bridge, Modes.bridge, Modes.bridge, _root_.mul_assoc, ← _root_.mul_assoc
    (q.run.act _), comm, _root_.mul_assoc (q.indices.move (r.raw s)), ← map_mul,
    TorusCovariance.middle, ← _root_.mul_assoc, q.move_through r s t]

omit [HasFullValueGroup] in
private theorem faithful_matrix {L : Type} [Fintype L] [DecidableEq L]
    {f g : Equiv.Perm L} (h : matrix f = matrix g) : f = g := by
  have e : f.pmat ℂ = g.pmat ℂ := congrArg Units.val h
  apply Equiv.ext
  intro j
  have he := congrFun (congrFun e (f j)) j
  by_contra hn
  simp [OAI.Analysis.PermutationMatrix.pmat_apply', hn] at he

namespace Paths

attribute [local instance] group
variable (p : Paths q h d)

/-- Invertibility of the common run identifies the permutation picked for
the tap comparisons with the explicit change at the nominated junction. -/
theorem output_eq : p.output = q.indices.bridge p.a.torus p.c.torus (p.a.raw p.c) := by
  apply faithful_matrix
  apply mul_right_cancel (b := q.run.common)
  rw [p.start, p.stop]
  exact p.exists_change.choose_spec.1.symm.trans (q.comparison (p.a.raw p.c))

/-- Factor the two permutations at the same two internal markings.
Neither endpoint of the run nor either of the long paired paths changes. -/
theorem internal (u v : Chart Z K h S p.target q.final.start) :
    let M := fun a c : Chart Z K h S p.target q.final.start => q.indices.move (a.raw c)
    let B := fun a c : Chart Z K h S p.target q.final.start =>
      q.indices.bridge a.torus c.torus (a.raw c)
    M v p.c * M u v * M p.a u = p.input ∧ B v p.c * B u v * B p.a u = p.output := by
  dsimp only
  rw [q.move_through, q.move_through, q.bridge_through, q.bridge_through, p.output_eq]
  exact ⟨rfl, rfl⟩

/-- Substitute the two nominated markings of the physical scalar run into
the permutation before the tap comparisons. The intermediate charts
may have unrelated generators and roots. -/
theorem ofPaired_internal {m j : ℕ} (q : Shared b K C i) (R : Ingress Z K h d)
    (x : PathCoordinates.Mark h (2 ^ (j + m)) Y) (T : A) (ν : Request h d)
    (hp : PathReadings.Paired m j x T ν) (s : ℕ)
    (hl : K.len ≤ j + m) (hb : K.len ≤ (s + 1) * m)
    (F : Frames q h A (j + m))
    {common arc : TorusActions.Endpoint (2 ^ K.len) q.final.start}
    (hc : q.common = common) (ha : q.final.reference.left = arc)
    (u v : Chart Z K h S Y q.final.start) :
    let p := ofPaired q R x T ν hp s hl hb F
    let left := F.common.symm.trans u.moving
    let mid := u.raw v
    let right := v.moving.symm.trans F.arc
    q.indices.move right * q.indices.move mid * q.indices.move left = p.input ∧
    q.indices.bridge v.torus arc right * q.indices.bridge u.torus v.torus mid *
      q.indices.bridge common u.torus left = p.output := by
  subst common arc
  exact (ofPaired q R x T ν hp s hl hb F).internal u v

end Paths
end
end SectionConjecture.LogBound.EndpointFlags
