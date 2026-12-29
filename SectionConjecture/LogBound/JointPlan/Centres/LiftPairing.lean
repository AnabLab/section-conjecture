import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import SectionConjecture.LogBound.JointPlan.Centres.Frame
import SectionConjecture.LogBound.JointPlan.Centres.LiftPopulation

/-!
# Full lift representatives at the two centres

Trmark 119–160 and trsync 112–131, 179–186. Work on the finite free
étale spread before the translation, using its two algebraic points.
A single indexing enumerates both full complex fibres. At a receiver,
the local inverse determines a separate permutation on these indices.
Keep the original place of the common point throughout the rank tests.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence
open MeasuredFlags Filter Topology

variable {S E k L : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field k] [IsAlgClosed k] [Field L]

section Cover

variable [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]

/-- The full fibre at any of the places of the spread. -/
@[instance_reducible] def fibreFintype (u : S →+* L) (E : Type) [CommRing E] [Algebra S E]
    [Module.Free S E] [Module.Finite S E] : Fintype (Sol u E) :=
  @Fintype.ofFinite _ (Sol.finite u)

attribute [local instance] fibreFintype

/-- Equal degree suffices to pair the full fibres when the rank
calculation imposes no further condition on the pairing. -/
theorem exists_lift_pairing (b a : ℕ → S →+* k) :
    Nonempty (∀ i, Sol (b i) E ≃ Sol (a i) E) :=
  ⟨fun i => Fintype.equivOfCardEq (by rw [Sol.card, Sol.card])⟩

/-- The actual map on lifts induced by changing the ground embedding
is bijective. The receiving field need not be algebraically closed. -/
def liftsAt (u : S →+* k) (v : k →+* L) : Sol u E ≃ Sol (v.comp u) E :=
  Equiv.ofBijective (fun x => x.map v) (((Sol.isSplitting u).map v).bijective)

/-- Evaluation at each representative commutes with the change of place. -/
@[simp] theorem liftsAt_apply (u : S →+* k) (v : k →+* L) (x : Sol u E) (t : E) :
    liftsAt u v x t = v (x t) := rfl

end Cover

/-- The original points and a prescribed geometric pairing. The pairing
can be chosen to respect the rank witnesses, before the requests. -/
structure LiftPairing (E : Type) [CommRing E] [Algebra S E] (k : Type) [Field k] where
  common : ℕ → S →+* k
  arc : ℕ → S →+* k
  pair : ∀ i, Sol (common i) E ≃ Sol (arc i) E

namespace LiftPairing

variable (P : LiftPairing (S := S) E k)

/-- The shared index at a scale is the original full common fibre. -/
abbrev Γ (i : ℕ) := Sol (P.common i) E

variable [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]

attribute [local instance] fibreFintype

/-- The common list in its original order, evaluated at the given place. -/
def commonAt (i : ℕ) (v : k →+* L) : P.Γ i ≃ Sol (v.comp (P.common i)) E :=
  liftsAt (P.common i) v

/-- The arc list uses that same index through the geometric pairing. -/
def arcAt (i : ℕ) (v : k →+* L) : P.Γ i ≃ Sol (v.comp (P.arc i)) E :=
  (P.pair i).trans (liftsAt (P.arc i) v)

/-- The common centre in ordinary coordinates. -/
@[simp] theorem commonAt_apply (i : ℕ) (v : k →+* L) (x : P.Γ i) (t : E) :
    P.commonAt i v x t = v (x t) := rfl

/-- The actual coordinates of the paired arc centre. -/
@[simp] theorem arcAt_apply (i : ℕ) (v : k →+* L) (x : P.Γ i) (t : E) :
    P.arcAt i v x t = v (P.pair i x t) := rfl

/-- Read a receiver's local correspondence on the fixed indices.
This permutation may vary with the embedding and the request. -/
def receiver (i : ℕ) (v : k →+* L)
    (m : Sol (v.comp (P.common i)) E ≃ Sol (v.comp (P.arc i)) E) :
    Equiv.Perm (P.Γ i) :=
  ((P.commonAt i v).trans m).trans (P.arcAt i v).symm

/-- At the receiver, the arc lift read at the transported position
is exactly the one matched to the original common lift. -/
theorem arcAt_receiver (i : ℕ) (v : k →+* L)
    (m : Sol (v.comp (P.common i)) E ≃ Sol (v.comp (P.arc i)) E) (x : P.Γ i) :
    P.arcAt i v (P.receiver i v m x) = m (P.commonAt i v x) :=
  (P.arcAt i v).apply_symm_apply _

/-- The inverse transport used for the negative term of H. -/
theorem commonAt_receiver_symm (i : ℕ) (v : k →+* L)
    (m : Sol (v.comp (P.common i)) E ≃ Sol (v.comp (P.arc i)) E) (x : P.Γ i) :
    P.commonAt i v ((P.receiver i v m).symm x) = m.symm (P.arcAt i v x) :=
  (P.commonAt i v).apply_symm_apply _

variable [Nontrivial E]

omit [Algebra.Etale S E] in
/-- A nonempty finite free spread has positive covering degree. -/
theorem degree_pos (u : S →+* k) : 0 < Module.finrank S E := by
  let := u.domain_nontrivial
  exact (Module.finrank_pos_iff_of_free S E).mpr inferInstance

/-- Every geometric fibre of the spread is nonempty. -/
theorem fibreNonempty (u : S →+* k) : Nonempty (Sol u E) :=
  Fintype.card_pos_iff.mp (by rw [Sol.card]; exact degree_pos u)

attribute [local instance] fibreNonempty

/-- Use every common lift once before the repetition over markings. -/
def law : Population P.Γ := Population.uniform P.Γ

/-- The mass of each representative is the reciprocal of the original
covering degree, independent of the scale. -/
theorem weight (i : ℕ) (x : P.Γ i) :
    P.law.weight i x = (Module.finrank S E : ℝ)⁻¹ := by
  change (Fintype.card (Sol (P.common i) E) : ℝ)⁻¹ = _
  rw [Sol.card]

variable (v : ℕ → k →+* ℂ)
    (G : ∀ i, Set (Sol ((v i).comp (P.common i)) E))
    (H : ∀ i, Set (Sol ((v i).comp (P.arc i)) E))

/-- The tests on the two complex fibres, pulled back to the same lifts. -/
def good (i : ℕ) : Set (P.Γ i) :=
  P.commonAt i (v i) ⁻¹' G i ∩ P.arcAt i (v i) ⁻¹' H i

omit [Nontrivial E] in
/-- The two tests are evaluated on the specified conjugates. -/
theorem mem_good (i : ℕ) (x : P.Γ i) :
    x ∈ P.good v G H i ↔ x.map (v i) ∈ G i ∧ (P.pair i x).map (v i) ∈ H i := Iff.rfl

/-- Each side can estimate exceptional lifts in its own geometric fibre. -/
theorem loss_le (i : ℕ) :
    P.law.loss (P.good v G H) i ≤
      (Population.uniform (fun j => Sol ((v j).comp (P.common j)) E)).loss G i +
      (Population.uniform (fun j => Sol ((v j).comp (P.arc j)) E)).loss H i := by
  rw [← Population.uniform_loss_preimage (fun j => P.commonAt j (v j)) G i]
  exact Population.uniform_loss_pair_le (fun j => P.arcAt j (v j)) _ H i

/-- The loss condition of the measured layer, in terms of the actual
two sets of successful conjugates. -/
theorem loss_tendsto_iff {l : Filter ℕ} :
    Tendsto (P.law.loss (P.good v G H)) l (𝓝 0) ↔
      ∀ᶠ i in l, G i = Set.univ ∧ H i = Set.univ := by
  rw [law, Population.uniform_loss_tendsto_iff _ (degree_pos (E := E) (P.common 0))
    (Eventually.of_forall fun i => (Sol.card (A := E) (P.common i)).le)]
  refine eventually_congr (Eventually.of_forall fun i => ?_)
  constructor
  · intro h
    have hall (x : P.Γ i) := Set.eq_univ_iff_forall.mp h x
    exact ⟨Set.eq_univ_of_forall ((P.commonAt i (v i)).surjective.forall.mpr fun x => (hall x).1),
      Set.eq_univ_of_forall ((P.arcAt i (v i)).surjective.forall.mpr fun x => (hall x).2)⟩
  · rintro ⟨hg, hh⟩
    simp [good, hg, hh]

/-- Vanishing exceptional mass in each of the original complex fibres
suffices even when the exceptional sets are dependent. -/
theorem loss_tendsto {l : Filter ℕ}
    (hg : Tendsto ((Population.uniform (fun j => Sol ((v j).comp (P.common j)) E)).loss G)
      l (𝓝 0))
    (hh : Tendsto ((Population.uniform (fun j => Sol ((v j).comp (P.arc j)) E)).loss H)
      l (𝓝 0)) :
    Tendsto (P.law.loss (P.good v G H)) l (𝓝 0) := by
  have hp := hg.congr (fun i =>
    (Population.uniform_loss_preimage (fun j => P.commonAt j (v j)) G i).symm)
  exact Population.uniform_loss_pair (fun j => P.arcAt j (v j)) hp hh

section Frame

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] {Z : MarkedWires.Shape} {h d : ℕ}
    (c a : MarkedWires.Family Z h d)
    (F : ∀ i, Sol ((v i).comp (P.common i)) E → Display Z)
    (A : ∀ i, Sol ((v i).comp (P.arc i)) E → Display Z)
    (D : ∀ i, P.Γ i → Reference h d → ℝ)

/-- Both flag calculations use the selected place of the same field.
In particular this is the embedding to use for the ordinary minors. -/
def place (i : ℕ) : Place where
  K := k
  embedding := v i
  algebraic x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).ringHom_of_comp_eq
    (RingHom.id ℚ) (v i) (fun _ _ h => h) (Subsingleton.elim ..)

/-- Assemble the frame on the complete original lift set. The displays
are given in their own geometric fibres. As in `Frame.withDistances`,
the prescribed distances are recorded in real signal units. -/
def frame : Frame Z h d where
  common := c
  arc := a
  Γ := P.Γ
  law := P.law
  good := P.good v G H
  place i _ := place v i
  mainFlags i x := F i (P.commonAt i (v i) x)
  arcFlags i x := A i (P.arcAt i (v i) x)
  space _ _ := ℝ
  metric _ _ := inferInstance
  base _ _ := 0
  alongArc _ _ := 0
  ray := D

/-- Both centres keep the same lift in every prescribed reference. -/
theorem frame_distance (i : ℕ) (x : P.Γ i) (j : Reference h d) :
    (P.frame v G H c a F A D).distance i x j = |D i x j| := by
  have he (r : ℝ) : dist 0 r = |r| := by simp [Real.dist_eq]
  cases j <;> exact he _

/-- Universal two-centre tests on the good lifts in the frame can be
checked before building the frame, in the original fibre coordinates. -/
theorem frame_test (i : ℕ) (t : Place → Display Z → Display Z → Prop) :
    let f := P.frame v G H c a F A D
    (∀ x ∈ f.good i, t (f.place i x) (f.mainFlags i x) (f.arcFlags i x)) ↔
      ∀ x : P.Γ i, x.map (v i) ∈ G i → (P.pair i x).map (v i) ∈ H i →
        t (place v i) (F i (x.map (v i))) (A i ((P.pair i x).map (v i))) :=
  ⟨fun h x hg hh => h x ⟨hg, hh⟩, fun h x hx => h x hx.1 hx.2⟩

end Frame
end LiftPairing

end
end SectionConjecture.LogBound.JointPlan.Centres
