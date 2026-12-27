import SectionConjecture.LogBound.TorusExpansion.CorrectedRecords
import SectionConjecture.LogBound.TorusExpansion.CompareDivisions
import SectionConjecture.LogBound.SignedSamples.ReceiverRoots

/-!
# Doubt 4b: the actual corrections and the two base points

Register #3672, doubt 4b. Proof-Bands §§12, 14–15, Proof-InternalSpecialization §1 and
Proof-MarkedFibres, "Equality of germs and weights".

Fix a receiver event of the packet: a label `a`, a request `μ` and an embedding `w` in
`P.readings.event a μ`. Take the representative `j` of `MarkedAgreement.Plan.record`. Its divided
sample tuple `localEntries P u z j` is the actual receiver tuple.

* `actual_corrections`: there is one receiver time, the image `θ` of the arc time. At `θ`, every
  ordinary slot of the actual tuple differs from the truncated arc by at most `exp (-k ^ (1 + ε))`.
  The bound is uniform in the label, the request, the embedding and the slot. The coefficients of
  the truncation are read on the fixed coefficient field, so the truncated values do not depend
  on the event.
* `actual_deep`: for any assignment of slots to the error axes of a lead block, these differences
  are the `hd` input of `ReceiverRoots.deep_corrections`.
* `actual_base`: at the same representative, the designated corrections are those of
  `Interpolation.Corrects`, read at the algebraic centre of the label. Under the embedding, its
  designated values are the actual ones. This is the hypothesis of `compare_divisions`, which
  pairs the full fibres and identifies the arc and common readings on the shared increments.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds LocalSplitting.Receiver
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}
  {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]} {D : s.Ring c}
  {W : Set (D.S → ℂ_[p])}
  {Z : MarkedJets.Preparation T z} {H : D.ListOnOpen z Z.rate Z.field Z.exponent}

/-- The arc of a slot at level `n`, truncated after degree `⌊h ^ 2⌋₊` and evaluated at the arc
time. The coefficients are read on the fixed coefficient field, so the value is the same for
every receiver agreeing with it there. -/
def truncAt (Y : Interpolation A c₀ d) (n : ℕ) (h : ℝ) (i : Slots σ ρ f.π.a ⊕ τ) : ℂ_[p] :=
  (PowerSeries.trunc (⌊h ^ 2⌋₊ + 1) (Y.arc n i)).eval₂
    ((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom) (algebraMap k ℂ_[p] Q.rule.t.val)

/-- **Doubt 4b, the actual corrections.** At a receiver event take the representative of
`Plan.record`. Every ordinary slot of its divided sample tuple, designated or not, is within
`exp (-k ^ (1 + ε))` of the truncated arc at the one receiver time. Here `k` is the arithmetic
size of the stage. The bound is uniform in the packet, the label, the request, the embedding and
the slot. The torus values `τ` are not corrected: both sides evaluate them on the displaced
section. -/
theorem actual_corrections (Y : Interpolation A c₀ d) (r : Stages f C₁) {ε : ℝ}
    (hε : ε < 1) (hγ : ε < r.window.γ / 8) (hu : ∀ a, u a ∈ B₀.s)
    (X : Plan s c Z) (hi : X.Included E) (hg : W ⊆ X.guard D)
    (hF : TorusCharts.Contains E Q.ground.F) :
    ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q)
      (C : ∀ a : P.Label, Centre P a H) (a : P.Label) (μ : Fin (2 * f.π.a) → ℤ)
      (w : qbar →+* ℂ_[p]), w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ →
      ∃ j, Actual P a μ w j ∧
        (w.comp (C a).ext.toQ) ∘ MarkedJets.entries (C a).g (r.level i) =
          localEntries P u z j ∧
        ∀ e : Slots σ ρ f.π.a,
          ‖localEntries P u z j e - Y.truncAt (r.level i) (r.round.k i) (.inl e)‖ ≤
            exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
  sorry

open SignedSamples in
/-- **The consumer.** Assign a slot to each axis of a lead block. On its error axes, differences
bounded as in `actual_corrections` are the `hd` input of `ReceiverRoots.deep_corrections`, so
they pay for the correction disks of depth at most `C₀ κ`, whatever the root orders. -/
theorem actual_deep {κ α s₁ G₁ count : ℝ} {hk : 2 ≤ κ} {n₁ j₁ h₁ o₁ : ℕ} {q₁ : ℝ}
    {v : MarkedRows hk n₁ j₁ h₁ q₁ o₁} {Bd : Scales.Band} {Qs : Finset ℚ} {Cc : ℝ}
    {τ' : qbar →+* ℂ_[p]} (L : v.LeadGates Bd s₁ G₁ count ⟨p, Fact.out⟩ Qs Cc τ')
    {Sl : Type} (actual trunc : Sl → ℂ_[p]) (slot : v.L → Sl)
    {C₀ ε : ℝ} (hC : C₀ ≤ κ ^ ε) (ha : 0 ≤ α) (hS : ∀ l ∈ L.errors, v.S l ≤ C₀ * κ)
    (hd : ∀ e, ‖actual e - trunc e‖ ≤ exp (-(κ ^ (1 + ε)))) :
    ∀ l ∈ L.errors, ‖actual (slot l) - trunc (slot l)‖ ≤ exp (-(v.S l / κ ^ α)) :=
  L.deep_corrections hC ha hS (actual ∘ slot) (trunc ∘ slot) fun l _ => hd (slot l)

/-- **Doubt 4b, the base point at the same representative.** For each packet fix one conjugation
`g` of the algebraic numbers, aligning the coefficient field of the tape with the centres. At a
receiver event take a place `ξ` reading the conjugated embedding and the representative `j` of
`Plan.record`. Read the algebraic centre `v` of the label at the level through
`χ = g⁻¹ ∘ ext`. Then its group coordinates are those of the actual sample point `Q_ϖ` at `j`.
Its designated coordinates have corrections (`Interpolation.Corrects`) at the same receiver time.
These are the hypotheses on the centre in `compare_divisions` with `n = r.level i` and
`h = k`. That theorem then pairs the full fibres and identifies the arc and common readings for
every shared increment. -/
theorem actual_base (Y : Interpolation A c₀ d) (r : Stages f C₁) {R₀ ε δ : ℝ}
    (hγ : ε < r.window.γ / 8) (hu : ∀ a, u (ν.index a) ∈ B₀.s)
    (htail : ∀ᶠ h : ℝ in atTop, ∀ n, Y.CorrectsAt n R₀ h ε δ)
    (X : Plan s c Z) (hi : X.Included E) (hg : W ⊆ X.guard D)
    (hF : TorusCharts.Contains E Q.ground.F) :
    ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q)
      (C : ∀ a : P.Label, Centre P a H),
      ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ a x, g (Q.ground.φ x) = (C a).ext.toQ x.val) ∧
      ∀ a (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
        w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ →
        ∃ (ξ : qbar →+* PadicAlgCl p) (j : P.point.C.sample.R.reps),
          (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom ∧ Actual P a μ w j ∧
          (w.comp (C a).ext.toQ) ∘ MarkedJets.entries (C a).g (r.level i) =
            localEntries P u z j ∧
          let χ := g.symm.toRingEquiv.toRingHom.comp (C a).ext.toQ
          let v := (C a).g.q (r.level i)
          (∀ e : σ, (localPlace ξ).cHom (χ (v (u e))) = (P.point.middle j).val (u e)) ∧
          Y.Corrects (r.level i) R₀ (r.round.k i) δ (localPlace ξ).cHom
            (fun e => χ (v (u (ν.index e)))) := by
  filter_upwards [Y.records (H := H) r hγ hu htail X hi hg hF] with i h
  intro t q P C
  have h' : Y.CorrectsRecords (P := P) (H := H) R₀ δ C := h P C
  unfold CorrectsRecords at h'
  obtain ⟨g, hcopy, hrec⟩ := h'
  refine ⟨g, hcopy, fun a μ w he => ?_⟩
  refine (hrec a μ w he).elim fun ξ h2 => h2.elim fun j h2 => ?_
  refine ⟨ξ, j, h2.1, h2.2.1, h2.2.2.1, fun e => ?_, ?_⟩
  · have hh : w ((C a).ext.toQ ((C a).g.q (r.level i) (u e))) =
        (P.point.middle j).val (u e) := congrFun h2.2.2.1 (.inl e)
    refine (RingHom.congr_fun h2.1 _).trans ?_
    exact (congrArg w (g.apply_symm_apply ((C a).ext.toQ ((C a).g.q (r.level i) (u e))))).trans hh
  · exact (congrArg (fun ω : qbar →+* ℂ_[p] => Y.Corrects (r.level i) R₀ (r.round.k i) δ ω
      (fun e => g.symm ((C a).ext.toQ ((C a).g.q (r.level i) (u (ν.index e)))))) h2.1).mpr
      h2.2.2.2

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
