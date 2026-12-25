import SectionConjecture.LogBound.TapTemplates.Labels
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplatePresentations
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws

/-!
# Exact squared distances for products with given partitions

Section 16 and [S, cloud-templates]. Keep two normalized
generators together with their row partitions. Squared distances
add for balanced pairs by the tensor geometry of the pinned
price system. This does not posit additivity for arbitrary points.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice FlagTests
open Matrix Filter
open scoped Classical

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X Y : Safe C.mood}


/-- The row tests before the scalar correction, and the point
after the correction, are specified by a single track. -/
def Shows (x : Hall C X) (R : ∀ i, Tests (X i)) : Prop :=
  vol x = 0 ∧ ∃ p : Track X, x.val = p.lat C ∧ ∀ i, Reads (p.tile i).gen (R i)

/-- An exact squared distance, retaining the partition at
every position for each of the two points. -/
def Pair (C : PriceSystem ι) (X : Safe C.mood)
    (R S : ∀ i, Tests (X i)) (d : ℝ) : Prop :=
  ∃ x y : Hall C X, Shows x R ∧ Shows y S ∧ Balanced x y ∧ dist x y ^ 2 = d

variable {R S : ∀ i, Tests (X i)} {U V : ∀ i, Tests (Y i)} {d e : ℝ}
    (l : Laced C)

include l in
/-- Product with an independent track. -/
theorem Shows.prod {x : Hall C X} {y : Hall C Y} (hx : Shows x R) (hy : Shows y U) :
    Shows (x ⊠ y) (fun i a u v => R i a u.1 v.1 ∧ U i a u.2 v.2) := by
  obtain ⟨h₁,p,hp,ep⟩ := hx
  obtain ⟨h₂,q,hq,eq⟩ := hy
  exact ⟨by rw [LatticeAction.vol_pack, h₁, h₂, add_zero],
    p.prod q, l.pack hp hq, fun i => (ep i).prod (eq i)⟩

include l in
/-- The two pairs can use different numbers of symbols, rates,
and site lists. Both products use the same decomposition. -/
theorem Pair.prod (p : Pair C X R S d) (q : Pair C Y U V e) :
    Pair C (X ◇ Y)
      (fun i a u v => R i a u.1 v.1 ∧ U i a u.2 v.2)
      (fun i a u v => S i a u.1 v.1 ∧ V i a u.2 v.2) (d+e) := by
  obtain ⟨x,y,hx,hy,hb,rfl⟩ := p
  obtain ⟨x',y',hx',hy',hb',rfl⟩ := q
  exact ⟨_, _, hx.prod l hx', hy.prod l hy', hb.pack hb', hb.sq_pack_left ..⟩

include l in
/-- A change of alphabet on the input label. -/
theorem Shows.rows {x : Hall C X} (hx : Shows x R)
    (f : ∀ i, Y i ≃ X i) :
    Shows (run (AdmissibleGate.perm fun i => (f i).symm) x)
      (fun i a u v => R i a (f i u) (f i v)) := by
  obtain ⟨h₁,p,hp,ep⟩ := hx
  refine ⟨by rw [LatticeAction.vol_run, h₁], _, l.relabel _ hp, ?_⟩
  exact fun i => (ep i).rows (f i)

include l in
/-- Use a common change of coordinates. The row tests can be
specified by any equivalent predicates at each site. -/
theorem Pair.rows (p : Pair C X R S d) (f : ∀ i, Y i ≃ X i)
    (h : ∀ i a u v, R i a (f i u) (f i v) ↔ U i a u v)
    (k : ∀ i a u v, S i a (f i u) (f i v) ↔ V i a u v) :
    Pair C Y U V d := by
  obtain ⟨x,y,hx,hy,hb,rfl⟩ := p
  have hU : U = fun i a u v => R i a (f i u) (f i v) := by
    funext i a u v
    exact propext (h i a u v).symm
  have hV : V = fun i a u v => S i a (f i u) (f i v) := by
    funext i a u v
    exact propext (k i a u v).symm
  rw [hU, hV]
  exact ⟨_, _, hx.rows l f, hy.rows l f, hb.run _, by rw [dist_run]⟩

/-- An extra origin register. There is no growth or prime
condition on the number of unused Taylor modes. -/
theorem idle (C : PriceSystem ι) (X : Safe C.mood) :
    Pair C X (fun _ a x y => a = 0 → x = y) (fun _ a x y => a = 0 → x = y) 0 := by
  have h : Shows (hallO C X) (fun _ a x y => a = 0 → x = y) := by
    refine ⟨vol_roomO C X, Track.wireAt X 0, (Track.lat_wire_zero ..).symm, ?_⟩
    intro i
    change Reads (Gen.wire (0 * C.step i) (X i)) _
    rw [zero_mul]
    refine ⟨id, ?_, fun _ _ _ => Iff.rfl⟩
    rw [Gen.wire_mat]
    ext i j
    simp [one_apply, probe_apply]
  exact ⟨_, _, h, h, Balanced.refl _, by simp⟩

end
end SectionConjecture.LogBound.TapTemplates
