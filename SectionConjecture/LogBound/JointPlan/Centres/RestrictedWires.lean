import SectionConjecture.LogBound.JointPlan.Centres.RetainedLift
import SectionConjecture.LogBound.PathCoordinates.Twist
import SectionConjecture.LogBound.FlagChanges.Offset

/-!
# Moving wires from integral equations and marked roots

Trmark 7–45 and 119–160, and Lemma 20.2. Impose the equations on
the integral moving wires before reducing to any band. Each polynomial
or duplicate coefficient has an integral lift with all the other
coefficients zero. In particular a cleared map can use a cold copy
of the target. The kernel rank is determined by the rank of the
equations and the number of output columns.

In each band, keep both path markings, the ratio of Tate generators
and the weight. On the arc, equality of the chosen roots suffices to
kill the displacement even when the two cycle bases differ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open MarkedWires Restriction PathCoordinates
open scoped Alphabet

variable {W : FI} {h d R : ℕ} {b : CentralBand}
  {V V' : Type} [AddCommGroup V] [AddCommGroup V']

/-- The two readings are simultaneous. A lift of a polynomial column
has zero D part, and conversely. -/
structure IntegralCut (W : FI) (h d R : ℕ) (V : Type) [AddCommGroup V] where
  equations : (W.α → ℤ) →ₗ[ℤ] V
  columns : (W.α → ℤ) →ₗ[ℤ] (Request h d ⊕ Coeff h d R → ℤ)
  lift : ∀ i, ∃ x, equations x = 0 ∧ columns x = Pi.single i 1

namespace IntegralCut

variable (c : IntegralCut W h d R V)

/-- Adding a cold target for a cleared map supplies the unit lifts.
There is no invertibility requirement on the cleared map. -/
def withCold (e : (W.α → ℤ) →ₗ[ℤ] V)
    (f : (W.α → ℤ) →ₗ[ℤ] (Request h d ⊕ Coeff h d R → ℤ)) :
    IntegralCut (FI.of (W.α ⊕ Request h d ⊕ Coeff h d R)) h d R V where
  equations := e.comp (LinearMap.funLeft ℤ ℤ Sum.inl)
  columns := f.comp (LinearMap.funLeft ℤ ℤ Sum.inl) + LinearMap.funLeft ℤ ℤ Sum.inr
  lift i := by
    refine ⟨Sum.elim 0 (Pi.single i 1), ?_, ?_⟩
    · exact map_zero e
    · change f 0 + Pi.single i 1 = _
      rw [map_zero, zero_add]

/-- Use the integral lifts jointly, before any reduction. -/
theorem onto (y : Request h d ⊕ Coeff h d R → ℤ) :
    ∃ x, c.equations x = 0 ∧ c.columns x = y := by
  choose v hv hw using c.lift
  refine ⟨∑ j, y j • v j, ?_, ?_⟩
  · simp only [map_sum, map_zsmul, hv, smul_zero, Finset.sum_const_zero]
  rw [map_sum]
  ext i
  simp only [map_zsmul, hw, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    zsmul_eq_mul, Int.cast_id, mul_one]

variable [Module.IsTorsionFree ℤ V] [Module.IsTorsionFree ℤ V']

/-- The defining equations take values in a torsion-free module,
so quotienting by their kernel produces a torsion-free module. -/
def restriction : Restriction W h d R where
  U := c.equations.ker
  saturated := by
    let e := c.equations.quotKerEquivRange
    exact Function.Injective.moduleIsTorsionFree e e.injective (fun r x => map_zsmul e r x)
  read := c.columns.domRestrict c.equations.ker
  onto y := by
    obtain ⟨x, hx, hy⟩ := c.onto y
    exact ⟨⟨x, hx⟩, hy⟩

/-- Account for the two eliminations separately. -/
theorem ranks :
    Module.finrank ℤ c.equations.range +
      (Fintype.card (Request h d ⊕ Coeff h d R) +
        Module.finrank ℤ c.restriction.read.ker) = Fintype.card W.α := by
  have he := c.equations.ker.finrank_quotient_add_finrank
  rw [c.equations.quotKerEquivRange.finrank_eq, Module.finrank_pi] at he
  have hr := c.restriction.read.ker.finrank_quotient_add_finrank
  rw [(c.restriction.read.quotKerEquivOfSurjective c.restriction.onto).finrank_eq,
    Module.finrank_pi] at hr
  rw [hr]
  exact he

theorem kernel_rank (a : IntegralCut W h d R V')
    (he : Module.finrank ℤ c.equations.range = Module.finrank ℤ a.equations.range) :
    Module.finrank ℤ c.restriction.read.ker = Module.finrank ℤ a.restriction.read.ker := by
  have h := c.ranks.trans a.ranks.symm
  rw [he] at h
  exact Nat.add_left_cancel (Nat.add_left_cancel h)


section Cold

variable (e : (W.α → ℤ) →ₗ[ℤ] V)
  (f : (W.α → ℤ) →ₗ[ℤ] (Request h d ⊕ Coeff h d R → ℤ))

/-- The forgotten lattice of the cleared map is still the full
restricted input. Its cold coordinates have to be exactly the
negatives of the cleared columns. This is an integral equivalence,
including when the denominator is even. -/
def coldKernel : e.ker ≃ₗ[ℤ] (withCold e f).restriction.read.ker where
  toFun x := ⟨⟨Sum.elim x.val (-f x.val), x.property⟩, by
    change f x.val + -f x.val = 0
    exact add_neg_cancel _⟩
  invFun x := ⟨fun i => x.val.val (.inl i), x.val.property⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have hx := x.property
    change f (fun i => x.val.val (.inl i)) + (fun i => x.val.val (.inr i)) = 0 at hx
    have h' := neg_eq_of_add_eq_zero_right hx
    funext j
    cases j with
    | inl _ => rfl
    | inr i => exact congrFun h' i
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases j with
    | inl _ => rfl
    | inr i =>
      change (-f (x.val + y.val)) i = (-f x.val + -f y.val) i
      rw [map_add, neg_add]
  map_smul' r x := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases j with
    | inl _ => rfl
    | inr i =>
      change (-f (r • x.val)) i = (r • -f x.val) i
      rw [map_zsmul, smul_neg]

end Cold

end IntegralCut

/-- Each band carries its own pair of path markings and ratio of
generators. The weight of the arithmetic twist is fixed. -/
structure PathChanges (b : CentralBand) (h : ℕ) (A : ℕ → Type)
    [∀ j, AddCommGroup (A j)] where
  endpoint : ∀ j, A j
  old : ∀ j, Mark h (2 ^ (b.band j).len) (endpoint j)
  new : ∀ j, Mark h (2 ^ (b.band j).len) (endpoint j)
  ratio : ∀ j, (ZMod (2 ^ (b.band j).len))ˣ
  weight : ℕ

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)]

namespace PathChanges

variable (m : PathChanges b h A) (j : ℕ)

/-- Keep the affine change on the whole ring of the band. -/
def polynomial : ShortTranslations.Frame h (b.band j).len :=
  (m.old j).frame (m.new j) (m.ratio j) m.weight

/-- The shift is read in the original cycle basis. -/
theorem root :
    (m.new j).root + (m.old j).basis.map (m.polynomial j).c = (m.old j).root :=
  (m.old j).shift_eq (m.new j)

/-- The linear part of the coordinate change can be arbitrary. -/
theorem zero_iff :
    (m.polynomial j).c = 0 ↔ (m.new j).root = (m.old j).root := by
  constructor
  · intro hc
    simpa only [hc, map_zero, add_zero] using m.root j
  intro he
  apply (m.old j).basis.inj
  rw [map_zero]
  apply add_left_cancel (a := (m.new j).root)
  rw [m.root, add_zero, he]

/-- If the difference is given integrally at two levels, the
actual shift has the prescribed short digits. -/
theorem agrees {N l : ℕ} {G : Type} [AddCommGroup G]
    (B : Marking.Basis h N G) {x s : G} {ν : Request h d}
    (v : Fin h → ℤ)
    (hv : (m.new j).root + (m.old j).basis.map (Marking.reduce _ v) = (m.old j).root)
    (hs : x = s + B.map (Marking.reduce N v))
    (hx : x = s + B.map (Marking.reduce N fun i => ν.exp i)) (hn : 2 ^ l ∣ N) :
    ShortTranslations.Agrees l ν (m.polynomial j).c := by
  apply FlagChanges.agreement (B := B) (common := x) (split := s) _ hx hn
  refine ⟨v, (m.old j).basis.inj ?_, hs⟩
  exact add_left_cancel ((m.root j).trans hv.symm)

end PathChanges

namespace IntegralCut

variable [Module.IsTorsionFree ℤ V] [Module.IsTorsionFree ℤ V']
  {A' : ℕ → Type} [∀ j, AddCommGroup (A' j)]
  (c : IntegralCut W h d R V) (a : IntegralCut W h d R V')

/-- This choice is made once, before seeing a band. The constructions
below accept any such splitting, including a prescribed adapted one. -/
def splitting : c.restriction.Basis := c.restriction.basis.some

variable (p : c.restriction.Basis) (q : a.restriction.Basis)
    (μ : c.restriction.forgotten.α → ℝ) (ν : a.restriction.forgotten.α → ℝ)
    (m : PathChanges b h A) (n : PathChanges b h A')

/-- The basis of the restriction and the original kernel markers
are independent of the length and of every choice of lift. -/
def side : WireSide W h d R b where
  source := c.restriction
  basis := p
  forgotten := μ
  polynomial := m.polynomial

/-- The resulting integral graph represents an actual solution of the
equations and reads back the exact two blocks, before reduction. -/
theorem reads (y : Source c.restriction.forgotten h d R → ℤ) :
    c.equations (((c.side p μ m).basis.lift y).val) = 0 ∧
    ∀ i, c.columns (((c.side p μ m).basis.lift y).val) i = y (.inr i) :=
  ⟨(p.lift y).property, p.read y⟩

/-- The rank comparison used in the paired display. -/
theorem hr (he : Module.finrank ℤ c.equations.range = Module.finrank ℤ a.equations.range) :
    Module.finrank ℤ (c.side p μ m).source.read.ker =
      Module.finrank ℤ (a.side q ν n).source.read.ker :=
  c.kernel_rank a he

/-- The arc test on the actual scheduled labels, before selecting
a retained pair. No constraint on the linear part is needed. -/
theorem ha (w : ℕ → ℕ)
    (hs : ∀ i, (n.new (w i)).root = (n.old (w i)).root) :
    ∀ i, ((a.side q ν n).polynomial (w i)).c = 0 :=
  fun i => (n.zero_iff (w i)).mpr (hs i)

/-- Preserve the displacement on the common side. The
constant term reads the translated polynomial. -/
theorem common_entry (j : ℕ) (x : Ranks.Block h d (b.band j).len) :
    ((c.side p μ m).polynomial j).act d x (DigitBlocks.origin h d) =
      (m.ratio j).val ^ m.weight * ShortTranslations.value ((m.old j).shift (m.new j)) x :=
  (m.polynomial j).entry x

/-- The canonical ordering of the two kernel indices is available
from rank alone. The marker comparison may also use a permutation. -/
def identify (he : Module.finrank ℤ c.equations.range = Module.finrank ℤ a.equations.range) :
    c.restriction.forgotten.α ≃ a.restriction.forgotten.α :=
  finCongr (c.kernel_rank a he)

end IntegralCut

namespace WireSide

open FlagInterpolation

variable {I X O : FI} (c a : WireSide W h d R b) (w : ℕ)
    (M N : Matrices W I X O h d R)

/-- Compare the forgotten part of a single flag level by level.
The two kernel subspaces need not have the same coordinates. -/
def KernelRanks (U V : FlagMatrix (systems W h d R I X O).shape) : Prop :=
  ∀ t, Module.finrank ℂ ((c.presentation I X O w).kernel U.tape t) =
    Module.finrank ℂ ((a.presentation I X O w).kernel V.tape t)

theorem KernelRanks.height {c a : WireSide W h d R b} {w : ℕ}
    {U V : FlagMatrix (systems W h d R I X O).shape} (hr : c.KernelRanks a w U V) :
    ht ((c.presentation I X O w).kernel U.tape) =
      ht ((a.presentation I X O w).kernel V.tape) := by
  unfold KernelRanks at hr
  unfold FlagInterpolation.ht OAI.NumberTheory.PadicHodge.hodgeNumber
  apply finsum_congr
  intro t
  rw [top_inf_eq, top_inf_eq, top_inf_eq, top_inf_eq, hr, hr]

/-- A permutation preserving the forgotten markers and equality of
the active and dormant level ranks suffice for the kernel comparison
required on a retained lift. -/
theorem sameKernel_of_ranks (e : c.source.forgotten.α ≃ a.source.forgotten.α)
    (hm : ∀ j, c.forgotten j = a.forgotten (e j))
    (hf : c.KernelRanks a w M.first N.first)
    (hg : c.KernelRanks a w M.second N.second) :
    c.sameKernel a w M N := by
  refine ⟨Fintype.card_congr e, ?_, hf.height, hg.height⟩
  exact (Finset.sum_congr rfl fun j _ => hm j).trans (e.sum_comp a.forgotten)

end WireSide

end

end SectionConjecture.LogBound.JointPlan.Centres
