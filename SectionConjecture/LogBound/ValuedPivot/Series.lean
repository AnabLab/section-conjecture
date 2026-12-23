import SectionConjecture.LogBound.ValuedPivot.Display
import SectionConjecture.LogBound.Pivot.Minor
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.OriginComponent

/-!
# The simultaneous equations in the valued presentation lattice

Lemma 22.2 (`lem:pivot`). The two literal arrows retain the
original scores at every scale. A single fixed branch bounds
their costs in both directions. The result is equality in the
valued lattice and hence agreement with evaluation in its
origin component.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Pairing Filter

variable [HasFullValueGroup]

variable {ι α : Type} {W : ValuedEnvironment ι} {d : Bulk ι} {X : Presentation.Frame ι}

/-- Common sources over a full family of comparison indices.
Only the ordinary size and radius bounds of an [S] representative enter. -/
structure ValuedSeries (α : Type) (W : ValuedEnvironment ι) (d : Bulk ι)
    (X : Presentation.Frame ι) where
  ports : ι → PortLayout
  g : ∀ i, Sources α (X i) (ports i)
  size : W.Mild (fun i => X.dim i / d i)
  rad : W.Mild (fun i => (ports i).rad / W.eps i)

namespace ValuedSeries

variable (S : ValuedSeries α W d X)

/-- Original atom, with shifts applied later at the leaves. -/
def atom (a : α) : ValuedPresentation W d X :=
  ValuedPresentation.ofGen X (fun i => (S.g i).gen a) S.size S.rad

/-- Nested expression using precisely the [S] operations. -/
def nested : Term α → ValuedPresentation W d X
  | .leaf a s => (S.atom a).shift s
  | .sup u v => (nested u).merge (nested v) 1
  | .inf u v => (nested u).guardAlong (nested v) 1

/-- The nested representative has the stated port placements at every scale. -/
theorem nested_pp (u : Term α) (i : ι) :
    (S.nested u).pp i = (ValuedDisplay.ofTerm (S.g i) (W.t i) u).pp := by
  induction u with
  | leaf a s => rfl
  | sup u v hu hv =>
    rw [nested, ValuedPresentation.merge_pp, hu, hv]
    rfl
  | inf u v hu hv =>
    rw [nested, ValuedPresentation.guardAlong_pp, hu, hv]
    rfl

/-- The same fixed equations on the same sources for almost every index. -/
def Matches (A : Branch α) (p : ValuedPresentation W d X) : Prop :=
  ∀ᶠ i in W.U, ∃ D : ValuedDisplay (S.g i) (W.t i) A, p.pp i = D.pp

/-- The two costs remain mild since the expression is fixed before taking the limit. -/
theorem literal {A : Branch α} [Nonempty A.L] {p q : ValuedPresentation W d X}
    (hp : S.Matches A p) (hq : S.Matches A q) : p.Lit q 1 := by
  refine ⟨fun i => (2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i) *
    bits A.L, ?_, ?_⟩
  · have base := ((p.rad.max q.rad).const_mul (show (0 : ℝ) ≤ 2 by norm_num)).add W.mild_t
    simp only [mul_div_right_comm _ (bits A.L), add_div, mul_div_assoc,
      ← max_div_div_right (W.eps_pos _).le]
    exact base.mul (W.mild_const _) (fun _ => bits_nonneg _)
  · filter_upwards [hp, hq] with i hi hj
    obtain ⟨D, hD⟩ := hi
    obtain ⟨E, hE⟩ := hj
    rw [hD, hE]
    exact D.witness E (W.t_pos i)

variable [ValuedLatticeLaws]

/-- The nested representative computes the lattice expression. -/
theorem eval (u : Term α) :
    (S.nested u).lat = u.interp (fun a => (S.atom a).lat)
      (fun s x => ShiftedLattice.shift x s) := by
  induction u with
  | leaf a s => exact ValuedPresentation.shift_lat ..
  | sup u v hu hv =>
    rw [nested, ValuedPresentation.merge_lat, ValuedLattice.merge_one, hu, hv]
    rfl
  | inf u v hu hv =>
    rw [nested, ValuedPresentation.guardAlong_lat, ValuedLattice.guardAlong_one, hu, hv]
    rfl

/-- Any simultaneous realization of the rational equations on these
sources has precisely the same lattice value. -/
theorem equal (u : Term α) (p : ValuedPresentation W d X) (hp : S.Matches (Branch.compile u) p) :
    p.lat = u.interp (fun a => (S.atom a).lat) (fun s x => ShiftedLattice.shift x s) := by
  have : Nonempty (Branch.compile u).L := Fintype.card_pos_iff.mp
    ((Branch.card_leaves u).symm ▸ u.size_pos)
  have hd : S.Matches (Branch.compile u) (S.nested u) :=
    .of_forall fun i => ⟨_, S.nested_pp u i⟩
  rw [← S.eval]
  exact le_antisymm (S.literal hp hd).lat_le (S.literal hd hp).lat_le

/-- For atoms in the origin component, the simultaneous system
evaluates the original term, including all of its shifts. -/
theorem read {R : Reg ι} (T : ValuedSeries α W R.bulk R)
    (u : Term α) (p : ValuedPresentation W R.bulk R) (hp : T.Matches (Branch.compile u) p)
    (f : α → ValuedOriginComponent W R) (hf : ∀ a ∈ u.support, (f a).val = (T.atom a).lat) :
    p.lat = (u.interp f (fun s x => ShiftedLattice.shift x s)).val := by
  rw [T.equal u p hp]
  exact (Term.map_interp ShiftedLattice.Component.val ShiftedLattice.Component.val_inf
    ShiftedLattice.Component.val_sup (fun s x => x.val_shift s) u hf).symm

end ValuedSeries

end
end SectionConjecture.LogBound.Pivot
