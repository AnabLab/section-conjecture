import SectionConjecture.LogBound.TorusExpansion.PairedLevels
import SectionConjecture.LogBound.MarkedCentres.Branch

/-!
# The two fibres for the trace at each packet label

Trmean 190–268, trperiod 982–1013. At offset zero retain only the
restrictions on the pair chart in `ReferencePairs`. In `JointPairs` also
retain the comparison at every event of that same packet. Neither the choice of event nor the
resulting bijection of fibres is imposed on the receiver comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

attribute [local instance] PairPatch.ring PairPatch.alg

variable {den : l.T.R} (B : PairPatch l.T den (u ∘ ν.index) ν.coord)
    (E' : Type) [CommRing E'] [Algebra (Localization.Away den) E']

local notation "ringC" => Cover B.plus.toRingHom E'
local notation "inc" => algebraMap B.A ringC

variable [Module.Finite (Localization.Away den) E']
    (p₀ : Localization.Away den →ₐ[k] k)
    (hp₀ : B.atOrigin.toRingHom.comp B.plus.toRingHom = p₀.toRingHom)

local notation "incl" => fromCover B.plus.toRingHom E'

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

variable {E : IntermediateField f.π.F ℂ_[p]} {D : s.Ring c}
  {W : Set (D.S → ℂ_[p])}
  {Z : MarkedJets.Preparation T z} {H : D.ListOnOpen z Z.rate Z.field Z.exponent}

set_option maxHeartbeats 400000 in
/-- Choose one conjugation for the packet and a full pairing for every
label. These are the three restrictions used by `on_tape_of_readings`.
The level prices are uniform in the place at offset zero. -/
def ReferencePairs [Fintype σ] [Fintype ρ] (Y : Interpolation A c₀ d)
    (r : Stages f C₁) (H₀ : B.RightData) (R₀ ε δ η : ℝ) : Prop :=
  ActualPairs (E := E) (D := D) (W := W) (H := H) B E' p₀ hp₀ Y r H₀ R₀ ε δ η →
  ∀ {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E') (_hπ : π₀ (Wc.u 0) = 0)
    (_price : ∀ χ : k →+* qbar, ∃ w : Sol p₀.toRingHom E' → Ink Wc.Var,
      ∀ ξ, PairPriced B E' p₀ hp₀ (H₀.r ∘ H₀.coord) χ ξ R₀ η Wc π₀ w),
    ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q)
      (C : ∀ a : P.Label, Centre P a H),
    ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ a x, g (Q.ground.φ x) = (C a).ext.toQ x.val) ∧
    ∀ a, let χ := g.symm.toRingEquiv.toRingHom.comp (C a).ext.toQ
         let v := (C a).g.q (r.level i)
         ∃ (hdv : IsUnit (v den))
           (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
           (qb : Sol p₀.toRingHom E' → ringC →+* qbar),
           (∀ x, (qb x).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom) ∧
           (∀ x, (qb x).comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom) ∧
           ∀ x, (qb x).comp incl = χ.comp (pair x).toRingHom

set_option maxHeartbeats 400000 in
/-- The actual packet, with one conjugation for all the reference markings and
all receiver events. The reference permutation need not be the event permutation.
At each event all seeds use the same corrected tuple and outer pairing. -/
def JointPairs [Fintype σ] [Fintype ρ] (Y : Interpolation A c₀ d)
    (r : Stages f C₁) (H₀ : B.RightData) (R₀ ε δ η : ℝ) : Prop :=
  ActualPairs (E := E) (D := D) (W := W) (H := H) B E' p₀ hp₀ Y r H₀ R₀ ε δ η →
  ∀ {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E') (_hπ : π₀ (Wc.u 0) = 0)
    (_price : ∀ χ : k →+* qbar, ∃ w : Sol p₀.toRingHom E' → Ink Wc.Var,
      ∀ ξ, PairPriced B E' p₀ hp₀ (H₀.r ∘ H₀.coord) χ ξ R₀ η Wc π₀ w),
    ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q)
      (C : ∀ a : P.Label, Centre P a H),
    ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ a x, g (Q.ground.φ x) = (C a).ext.toQ x.val) ∧
    (∀ a,
         let χ := g.symm.toRingEquiv.toRingHom.comp (C a).ext.toQ
         let v := (C a).g.q (r.level i)
         ∃ (hdv : IsUnit (v den))
           (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
           (qb : Sol p₀.toRingHom E' → ringC →+* qbar),
           (∀ x, (qb x).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom) ∧
           (∀ x, (qb x).comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom) ∧
           ∀ x, (qb x).comp incl = χ.comp (pair x).toRingHom) ∧
    ∀ a (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
      w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ →
      ∃ (ξ : qbar →+* PadicAlgCl p) (j : P.point.C.sample.R.reps),
        (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom ∧ Actual P a μ w j ∧
        (w.comp (C a).ext.toQ) ∘ MarkedJets.entries (C a).g (r.level i) =
          localEntries P u z j ∧
        (∀ e : Slots σ ρ f.π.a,
          ‖localEntries P u z j e - Y.truncAt (r.level i) (r.round.k i) (.inl e)‖ ≤
            exp (-((r.round.k i : ℝ) ^ (1 + ε)))) ∧
        let χ := g.symm.toRingEquiv.toRingHom.comp (C a).ext.toQ
        let v := (C a).g.q (r.level i)
        let ω := (localPlace ξ).cHom
        (∀ e : σ, ω (χ (v (u e))) = (P.point.middle j).val (u e)) ∧
        ∀ {L : Type} [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
          (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : Option (Slots σ ρ f.π.a) → ℕ+) (eL : L → ℕ+)
          (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar),
          ∃ z' : Option (Slots σ ρ f.π.a) → ℂ_[p],
            z' none ^ (eJ none : ℕ) = algebraMap k ℂ_[p] Q.rule.t.val ∧
            (∀ e, z' (some e) ^ (eJ (some e) : ℕ) =
              localEntries P u z j e - Y.truncAt (r.level i) (r.round.k i) (.inl e)) ∧
            Corrected ⟨p, Fact.out⟩ c₀ ⌊(r.round.k i : ℝ) ^ 2⌋₊ R₀ (r.round.k i) δ
              (ω.comp Q.ground.φ) (Y.arc (r.level i) ∘ fun j => .inl (.inl (ν.index j)))
              none (designated ν) eJ (algebraMap k ℂ_[p] Q.rule.t.val)
              (fun i => ω (χ (v (u (ν.index i))))) z' ∧
            ∃ hdv : IsUnit (v den),
            ∃ pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E',
            ∀ {S' : Bottom} (U : Coords S') (ι : S'.A →+* E'), ι (U.u 0) = 0 →
            ∀ ink : Sol p₀.toRingHom E' → Ink U.Var,
              PairPriced B E' p₀ hp₀ (H₀.r ∘ H₀.coord) χ ξ R₀ η U ι ink →
            ∃ b₀ : L → ℂ_[p], (∀ y, b₀ y ≠ 0) ∧
            ∀ x, LevelsAt B E' p₀ hp₀ (H₀.r ∘ H₀.coord) Y (r.level i) v χ ξ (r.round.k i)
              U ι hE eJ eL none (designated ν) Δ hd E₁ z' (ink x) b₀ hdv pair x

set_option maxHeartbeats 400000 in
/-- Retain all event-level identifications when selecting the zero-offset reference. -/
theorem joint_pairs [Fintype σ] [Fintype ρ] (Y : Interpolation A c₀ d)
    (r : Stages f C₁) (H₀ : B.RightData) (R₀ ε δ η : ℝ) :
    JointPairs (E := E) (D := D) (W := W) (H := H) B E' p₀ hp₀ Y r H₀ R₀ ε δ η := by
  intro h S Wc π₀ hπ price
  unfold ActualPairs at h
  filter_upwards [h] with i hi
  intro t q P C
  refine (hi P C).elim fun g hg => ⟨g, hg.1, ?_, ?_⟩
  · intro a χ v
    obtain ⟨_, φ, he, _⟩ := MarkedCentres.branch P a
    obtain ⟨w, hw⟩ := Emb.exists_comp_eq (subq P.point.C.sample.s.L) φ.toRingHom
    have hw' : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a 0 := by
      rw [hw]
      exact he
    refine (hg.2 a 0 w hw').elim fun ξ hξ => hξ.elim fun j hj => ?_
    -- Only the underlying full fibres are used. Forget the Taylor
    -- readings and the roots after applying the pairing at unit powers.
    let ax : Axes (Option Bool) := ⟨some true, some false, by simp⟩
    let Δ : ν.J → Option Bool := fun _ => none
    have hd : ∀ i, Δ i ∈ ax.free := fun i => (ax.mem_free _).mpr ⟨by simp [Δ, ax], by simp [Δ, ax]⟩
    have hE : ∀ x, Q.ground.φ x ∈ (⊤ : IntermediateField ℚ qbar) := fun _ => trivial
    refine (hj.2.2.2.2.2 Wc π₀ hπ hE (fun _ => 1) (fun _ => 1) Δ hd ⊤).elim fun z' hz => ?_
    obtain ⟨ink, hi'⟩ := price χ
    refine (Pairs.toAt B E' p₀ hp₀ (H₀.r ∘ H₀.coord) Y (r.level i)
      v χ ξ Wc π₀ hE (fun _ => 1) (fun _ => 1) none (designated ν) Δ hd ⊤ z' hz.2.2.2
      ink (hi' ξ)).elim
      fun hdv hh => hh.elim fun pair hp' => ?_
    refine ⟨hdv, pair, fun x => (hp' x).choose, ?_⟩
    have hq (x) := (hp' x).choose_spec.choose_spec.choose_spec
    exact ⟨fun x => (hq x).1, fun x => (hq x).2.1, fun x => (hq x).2.2.1⟩
  · intro a μ w hw
    refine (hg.2 a μ w hw).elim fun ξ hξ => hξ.elim fun j hj =>
      ⟨ξ, j, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, ?_⟩
    intro χ v ω
    refine ⟨hj.2.2.2.2.1, ?_⟩
    intro L _ b' E₀ hE eJ eL Δ hd E₁
    refine (hj.2.2.2.2.2 Wc π₀ hπ hE eJ eL Δ hd E₁).elim fun z' hz =>
      ⟨z', hz.1, hz.2.1, hz.2.2.1, ?_⟩
    obtain ⟨ink, hi'⟩ := price χ
    exact Pairs.all_seeds B E' p₀ hp₀ (H₀.r ∘ H₀.coord) Y (r.level i) v χ ξ Wc π₀
      hE eJ eL none (designated ν) Δ hd E₁ z' hz.2.2.1 hz.2.2.2 ink (hi' ξ)

set_option maxHeartbeats 400000 in
/-- Take the left, right and cover restrictions at the zero-offset event. -/
theorem reference_pairs [Fintype σ] [Fintype ρ] (Y : Interpolation A c₀ d)
    (r : Stages f C₁) (H₀ : B.RightData) (R₀ ε δ η : ℝ) :
    ReferencePairs (E := E) (D := D) (W := W) (H := H) B E' p₀ hp₀ Y r H₀ R₀ ε δ η := by
  intro h S Wc π₀ hπ price
  filter_upwards [joint_pairs B E' p₀ hp₀ Y r H₀ R₀ ε δ η h Wc π₀ hπ price] with i hi
  intro t q P C
  exact (hi P C).elim fun g hg => ⟨g, hg.1, hg.2.1⟩

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
