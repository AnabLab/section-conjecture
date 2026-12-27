import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves

/-!
# Widening a marked region after both formal arcs have been constructed

The estimated family is an index of each internal mark and slope type.
Use the identity in the native fibre after transfer, preserving the two
formal transports, the full comparison diagram and the reference gauge.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Rechart

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries

variable [Tangent.Current]

/-- Only the marked region and the cusp constant change. -/
def wider {I : Type} [DecidableEq I] [Fintype I] (X : HodgeEstimate I)
    (U : Set X.B.D.Mark) (k : ℕ) : HodgeEstimate I :=
  { X with S := X.S ∪ U, K := k }

def Extends {I : Type} [DecidableEq I] [Fintype I] (X Y : HodgeEstimate I) : Prop :=
  ∃ (U : Set X.B.D.Mark) (k : ℕ), Y = wider X U k

/-- A fixed enlargement of the ordinary template, with its new estimates. -/
theorem issue {n : FI} (H : HodgeEstimate n) (U : Set H.B.D.Mark) (k d : ℕ)
    (hg : (wider H U k).Good d) (hs : ∃ b, (wider H U k).Sharp b) :
    ∀ᵂ M, ∀ X : EstimateFamily ☆n, ☆(X = H) →
      ∃ Y : EstimateFamily ☆n, ☆(Y = wider H U k) ∧ ☆(Extends X Y) ∧
        ☆(Y.Good ⬡((d : ★ℕ))) ∧ Y.Sharp := by
  obtain ⟨b, hb⟩ := hs
  eventually M =>
  intro X hX
  obtain ⟨Y, e⟩ : ∃ Y : EstimateFamily ☆n, ☆(Y = wider H U k) := by
    transfer
    exact ⟨_, rfl⟩
  refine ⟨Y, e, ?_, ?_, b, standard_natCast b, ?_⟩
  · transfer [hX, e]
    subst X
    exact ⟨_, _, e⟩
  · rw [‡(natCast_fixed d)]
    transfer [e]
    subst Y
    exact hg
  · rw [‡(natCast_fixed b)]
    transfer [e]
    subst Y
    exact hb

private theorem coordinates :
    ∀ᵂ M, ∀ {i : Ix} {X Y : EstimateFamily i}, ☆(Extends X Y) →
      (∀ j : Y.Axis, ∃ a : X.Axis, ☆(HEq j a)) ∧
      (∀ s : X.Step, ∃ t : Y.Step, ☆(HEq t s)) ∧
      (∀ x : X.Mark, ∃ y : Y.Mark, ☆(HEq y x)) ∧
      (∀ a : X.Slope, ∃ b : Y.Slope, ☆(HEq b a)) := by
  eventually M =>
  intro i X Y h
  transfer [h]
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨fun j => ⟨j, HEq.rfl⟩, fun s => ⟨s, HEq.rfl⟩, fun x => ⟨x, HEq.rfl⟩,
    fun a => ⟨a, HEq.rfl⟩⟩

/-- The old pins and all admissibility assertions remain valid. -/
private theorem cert :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Transport.Scale} {i : Ix}
      {X Y : EstimateFamily i} {d d' : ℕ} {x : X.Mark} {y : Y.Mark}
      {f : S.Pick → X.Step} {g : S.Pick → Y.Step},
      ☆(Extends X Y) → ☆(Y.Good ⬡((d' : ★ℕ))) → ☆(HEq y x) →
      (∀ p, ☆(HEq ⬡(g p) ⬡(f p))) → X.Cert S d x f → Y.Cert S d' y g := by
  eventually M =>
  intro _ _ S i X Y d d' x y f g h good xy steps c
  refine ⟨good, ?_, ?_, ?_⟩
  · have e : Y.flower = X.flower := by
      transfer [h]
      obtain ⟨_, _, rfl⟩ := h
      rfl
    rw [e]
    exact c.rooted
  · intro j
    obtain ⟨a, ha⟩ := (‡coordinates h).1 j
    have e : Y.startPt y j = X.startPt x a := by
      transfer [h, xy, ha]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq xy
      obtain rfl := eq_of_heq ha
      rfl
    rw [e]
    exact c.pin a
  · intro p
    have st := steps p
    have right := (c.admits p).right
    have mem := (c.admits p).mem
    have unit := (c.admits p).unit
    refine ⟨?_, ?_, ?_, ?_⟩
    · transfer +merge [h, xy, st, right]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq xy
      obtain rfl := eq_of_heq st
      exact right
    · transfer +merge [h, st, mem]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq st
      exact Or.inl mem
    · transfer +merge [h, st, unit]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq st
      exact unit
    · have e : ☆(Y.floor (⬡(g p)).y) = ☆(X.floor (⬡(f p)).y) := by
        transfer +merge [h, st]
        obtain ⟨_, _, rfl⟩ := h
        obtain rfl := eq_of_heq st
        rfl
      rw [e]
      exact (c.admits p).soft

private theorem strings :
    ∀ᵂ M, ∀ [AutWorld M] {S : Transport.Scale} {i : Ix}
      {X Y : EstimateFamily i} {x : X.Mark} {y : Y.Mark} {a : X.Slope} {b : Y.Slope}
      {p : S.Pick} {L : FormalTransport S.K i.E},
      ☆(Extends X Y) → ☆(HEq y x) → ☆(HEq b a) →
      X.FormalSpecialization S p x a L → Y.FormalSpecialization S p y b L := by
  eventually M =>
  intro _ S i X Y x y a b p L h xy ba r
  have path : {z | Y.straight y b z} = {z | X.straight x a z} := by
    ext z
    change Y.straight y b z ↔ X.straight x a z
    transfer [h, xy, ba]
    obtain ⟨_, _, rfl⟩ := h
    obtain rfl := eq_of_heq xy
    obtain rfl := eq_of_heq ba
    rfl
  have form (z : ★ℂ) : Y.form (Y.visit y b z) b = X.form (X.visit x a z) a := by
    apply congrArg (asMat ℂ i.E i.E)
    transfer [h, xy, ba]
    obtain ⟨_, _, rfl⟩ := h
    obtain rfl := eq_of_heq xy
    obtain rfl := eq_of_heq ba
    rfl
  have frame (z : ★ℂ) : Y.frame (Y.visit y b z) = X.frame (X.visit x a z) := by
    apply congrArg (asMat ℂ i.E i.E)
    transfer [h, xy, ba]
    obtain ⟨_, _, rfl⟩ := h
    obtain rfl := eq_of_heq xy
    obtain rfl := eq_of_heq ba
    rfl
  constructor
  · intro j k
    simp only [path, form]
    exact r.form j k
  · intro j k
    simp only [path, frame]
    exact r.frame j k

private theorem arc :
    ∀ᵂ M, ∀ [AutWorld M] {S : Transport.Scale} {i : Ix} [Finite i.E]
      {X Y : EstimateFamily i} {f : S.Pick → X.Step} {g : S.Pick → Y.Step}
      {a : X.Slope} {b : Y.Slope} {L : FormalTransport S.K i.E},
      ☆(Extends X Y) → (∀ p, ☆(HEq ⬡(g p) ⬡(f p))) → ☆(HEq b a) →
      X.ArcInput S f a L → Y.ArcInput S g b L := by
  eventually M =>
  intro _ S i _ X Y f g a b L h steps ba r
  refine ⟨?_, ?_, r.ready, r.horizontal, ?_⟩
  · intro j
    obtain ⟨a₀, ha⟩ := (‡coordinates h).1 j
    have e : Y.valAt b j = X.valAt a a₀ := by
      transfer [h, ba, ha]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq ba
      obtain rfl := eq_of_heq ha
      rfl
    rw [e]
    exact r.pin a₀
  · refine r.labels.trans ?_
    apply congrArg (asVec ℤ i.E)
    transfer [h]
    obtain ⟨_, _, rfl⟩ := h
    rfl
  · intro p
    refine ‡strings h ?_ ?_ (r.strings p)
    · have st := steps p
      transfer +merge [h, st]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq st
      exact HEq.rfl
    · transfer [h, ba]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq ba
      exact HEq.rfl

/-- The protocol consumes the original comparison and gauge, without
changing the order or the native dyadic transport on any return. -/
private theorem fixed :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Transport.Scale} {i : Ix} [Finite i.E]
      {X Y : EstimateFamily i} {f : S.Pick → X.Step} {g : S.Pick → Y.Step},
      ☆(Extends X Y) → (∀ p, ☆(HEq ⬡(g p) ⬡(f p))) →
      Y.snap S g = X.snap S f ∧ Y.duo S g = X.duo S f := by
  eventually M =>
  intro _ _ S i _ X Y f g h steps
  constructor
  · apply congrArg (ComparisonFamily.fromPointComparison S.twist i.E)
    funext p
    have st := steps p
    transfer +merge [h, st]
    obtain ⟨_, _, rfl⟩ := h
    obtain rfl := eq_of_heq st
    rfl
  · funext p
    have e : Y.gauge S g p = X.gauge S f p := by
      apply congrArg (asGL ℝ i.E)
      have st := steps p
      transfer +merge [h, st]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq st
      rfl
    unfold EstimateFamily.duo
    rw [e]

variable {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}

/-- Change only the analytic window and its cost. The two formal inputs
and all three ingredients of the reference node agree exactly. -/
theorem lift :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M] {S : Transport.Scale}
      {u : Stage R P S} {i : Ix} [Finite i.E] {X Y : EstimateFamily i}
      {measured : Set S.Pick} (r : PairLift u measured X H j W V) (d : ℕ),
      ☆(Extends X Y) → ☆(Y.Good ⬡((d : ★ℕ))) → Y.Sharp →
      ∃ t : PairLift u measured Y H j W V, t.cost = d ∧ t.e = r.e ∧
        t.first = r.first ∧ t.second = r.second ∧
        Y.snap S t.pick = X.snap S r.pick ∧ Y.duo S t.pick = X.duo S r.pick ∧
        (∀ p, ☆(HEq ⬡(t.pick p) ⬡(r.pick p))) ∧ ☆(HEq ⬡(t.point) ⬡(r.point)) ∧
        ☆(HEq ⬡(t.a) ⬡(r.a)) ∧ ☆(HEq ⬡(t.b) ⬡(r.b)) := by
  eventually M =>
  intro _ _ _ S u i _ X Y measured r d h good sharp
  obtain ⟨_, step, mark, slope⟩ := ‡coordinates h
  choose f steps using fun p => step (r.pick p)
  obtain ⟨y, xy⟩ := mark r.point
  obtain ⟨a, ha⟩ := slope r.a
  obtain ⟨b, hb⟩ := slope r.b
  obtain ⟨snap, duo⟩ := ‡fixed (S := S) (f := r.pick) (g := f) h steps
  refine ⟨⟨r.e, r.ordered, f, ?_, y, d, ?_, sharp, ?_, a, b, r.first, r.second,
    ?_, ?_, r.first_eq, r.second_eq⟩, rfl, rfl, rfl, rfl, snap, duo, steps, xy, ha, hb⟩
  · intro p
    have st := steps p
    have old := r.marked p
    transfer +merge [h, st, old]
    obtain ⟨_, _, rfl⟩ := h
    obtain rfl := eq_of_heq st
    exact old
  · exact ‡cert h good xy steps r.cert
  · intro p hp
    have e : Y.bulk (Y.landing (f p)) = X.bulk (X.landing (r.pick p)) := by
      have st := steps p
      transfer +merge [h, st]
      obtain ⟨_, _, rfl⟩ := h
      obtain rfl := eq_of_heq st
      rfl
    unfold EstimateFamily.ReturnEstimates
    rw [e]
    exact r.low p hp
  · exact ‡arc h steps ha r.left
  · exact ‡arc h steps hb r.right

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Rechart
