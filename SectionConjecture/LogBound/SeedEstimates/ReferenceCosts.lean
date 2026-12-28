import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves
import OAI.AlgebraicGeometry.ZilberPink.Availability.GaugeCost
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm
import OAI.AlgebraicGeometry.ZilberPink.Availability.ExponentialCost

/-!
# The cost of a paired leaf at its reference picks

For #2721 and doubt 3 of #3672. At a displaced centre the comparison
and gauge in the tree still use the two certified rays at the original
pick. The exponent used for this part of the band budget is twice the
one for that certificate. A displaced lift does not need a certificate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.LeafData

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport
open scoped LaurentSeries

universe v z w

section
variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    {Ctr : Type z} {L : Ctr → Type v}

/-- These are costs of the installed occurrence itself, before displacement. -/
structure ReferenceCostsOn (a : LeafData S Ctr L) (m : ℕ) {J : Type w} (f : J → S.Pick) : Prop where
  gauge : ∀ p, Both (Cost S.k m) (a.ν.E (f p))
  dormant : ∀ p, Casts (a.ν.Y.H (f p)) m

/-- Use all original picks when the arithmetic scale is available. -/
abbrev ReferenceCosts (a : LeafData S Ctr L) (m : ℕ) : Prop :=
  a.ReferenceCostsOn m (id : S.Pick → S.Pick)

variable {a b : LeafData S Ctr L} {m n : ℕ} [Giant S.k] {J : Type w} {f : J → S.Pick}

omit [Giant S.k] in
theorem ReferenceCostsOn.mono (h : a.ReferenceCostsOn m f) (le : m ≤ n) :
    a.ReferenceCostsOn n f :=
  ⟨fun p => (h.gauge p).relax (.cost (Nat.cast_le.mpr le)), fun p => (h.dormant p).mono le⟩

theorem unit_costs : (unit S L).ReferenceCostsOn 0 f :=
  ⟨fun _ => Both.one, fun _ => Casts.one⟩

theorem ReferenceCostsOn.plus (x : a.ReferenceCostsOn m f) (y : b.ReferenceCostsOn n f) :
    (a.plus b).ReferenceCostsOn (max m n) f :=
  ⟨fun p => ((x.mono (le_max_left m n)).gauge p).sum ((y.mono (le_max_right m n)).gauge p),
    fun p => (x.dormant p).sum (y.dormant p)⟩

theorem ReferenceCostsOn.tensor (x : a.ReferenceCostsOn m f) (y : b.ReferenceCostsOn n f) :
    (a.tensor b).ReferenceCostsOn (m + n) f := by
  refine ⟨fun p => ?_, fun p => (x.dormant p).tensor (y.dormant p)⟩
  rw [Nat.cast_add]
  exact (x.gauge p).tens (y.gauge p)

omit [Giant S.k] in
theorem ReferenceCostsOn.dual (x : a.ReferenceCostsOn m f) :
    a.dual.ReferenceCostsOn m f :=
  ⟨fun p => (x.gauge p).dual, fun p => (x.dormant p).dual⟩

end

variable [Tangent.Current] [HodgeMetric.Rules] {R P : Type} [CommRing R]
    {k : FI} {H : HodgeEstimate k} {j : P → EmbeddingReturn H.B.D}
    {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K k}

/-- A fixed upper bound on the certificate cost suffices at every pick. -/
theorem pair_costs :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {Ctr : Type z} {L : Ctr → Type v}
      {pk : Ctr → S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : PairChart r pk L) (d : ℕ),
      S.Good → r.cost ≤ d → (pair r t).ReferenceCosts (d + d) := by
  eventually M =>
  intro _ _ _ S u i _ X Ctr L pk measured r t d good hd
  have := good.giant
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have g := ‡EstimateFamily.Cert.gauge_cost r.cert good p
    exact (g.tens g.dual).relax (.cost (by exact_mod_cast Nat.add_le_add hd hd))
  · have h := (‡EstimateFamily.Cert.casts r.cert p).1.mono hd
    exact h.tensor h.dual

/-- The local version uses only the depth of the displaced lift and its
comparison with the reference gauge. It has no arithmetic scale hypothesis. -/
theorem pair_costs_at :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {Ctr : Type z} {L : Ctr → Type v}
      {pk : Ctr → S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : PairChart r pk L) (d : ℕ),
      Limited S.C → 1 ≤ S.C → r.cost ≤ d → (∀ c, Nonempty (L c)) →
      (pair r t).ReferenceCostsOn (d + d) pk := by
  eventually M =>
  intro _ _ _ S _ u i _ X Ctr L pk measured r t d hC hC1 hd nonempty
  have hk : Huge S.k := Giant.huge
  have hCk : Huge (S.C * S.k) :=
    fun n => (hk n).trans_le (le_mul_of_one_le_left hk.nonneg hC1)
  have c1 : Cost S.k 1 (S.C * S.k) := by
    simpa using (hC.subpower hk).cost.mul hk.cost (zero_le_one.trans hC1) hk
  have a : Cost S.k r.cost ((S.C * S.k) ^ r.cost) := by
    simpa using c1.pow hCk.nonneg r.cost hk
  have le : X.price * t.depth ≤ S.C * S.k :=
    ((Limited.mul (‡EstimateFamily.Cert.price r.cert) t.limited).lt hCk).le
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨l⟩ := nonempty c
    let G := asGL ℝ i.E ✧(X.gaugeAt ⬡(X.landing (t.step c l)) ⬡(S.C * S.k))
    have g : Both (Cost S.k r.cost) G := by
      apply ‡(asGL_bound ℝ) ‡readsReal a
      have k := r.cert.good
      have w := t.ready c l
      transfer [k, w, le, hCk.one_le]
      exact (k.cuspEstimate.gauge_bound _ w.mem _ _ w.one_le w.bulk ‹_›).trans
        (pow_le_pow_right₀ ‹_› (by simpa using k.K_le))
    have gp : Both (Cost S.k (↑(d + d : ℕ))) (pairedGauge X S (X.landing (t.step c l))) :=
      (g.tens g.dual).relax (.cost (by exact_mod_cast Nat.add_le_add hd hd))
    exact GaugeClose.unit.mp ((GaugeClose.unit.mpr gp).trans (t.gauge c l).symm)
  · have h := (‡EstimateFamily.Cert.casts r.cert (pk c)).1.mono hd
    exact h.tensor h.dual

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.LeafData
