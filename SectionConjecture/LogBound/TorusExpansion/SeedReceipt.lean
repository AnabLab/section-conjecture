import SectionConjecture.LogBound.TorusExpansion.SeedEvent

/-!
# Receiver data on the original packet entries

Part of the matching task for #2098 and #2120. The geometric choices
on a packet are shared by all event tests on that packet. The terms
equality lets us apply the geometric test to the given blocks, depths
and trace cover without issuing another sequence.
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

open TraceCharts LevelTorsors

variable [IsAlgClosed k]
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Sd : Type} {Jᵣ Iᵣ Hᵣ : Sd → Type} {D : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : (Centre.Paths.jointPaths D).OnCover sᵣ zᵣ σᵣ}
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  (lines : SeedLines C) [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]

variable (B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord)
open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

variable {E : IntermediateField f.π.F ℂ_[p]} {Dg : s.Ring c}
  {W : Set (Dg.S → ℂ_[p])}
  {Zp : MarkedJets.Preparation T z} {H : Dg.ListOnOpen z Zp.rate Zp.field Zp.exponent}

open TorusLevels Equations JetHeight
variable [Algebra.IsAlgebraic ℚ k]
open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance seedReceiptLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance seedReceiptDigit : Digit := ⟨2, Nat.prime_two⟩
local instance seedReceiptArena : Arena.Facts := Arena.Facts.holds

open TraceCharts.SpreadSheets JointPlan.Centres OperandLetters PriceChange.RoleSlots
attribute [local instance] TraceCharts.SpreadSheets.domain JointPlan.Centres.fibreFintype
  JointPlan.Centres.LiftPairing.fibreNonempty

variable [IsDomain Bᵣ.ring] [Nontrivial (C.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  [Fintype σ] [Fintype ρ] [Fintype Sd]
  (H₀ : B.RightData) (Y : Interpolation A c₀ d) (st : Stages f C₁)
  {t i dq : ℕ} {U₀ : Opens Dg} {w₁ : Working U₀} {z₀ : Regime}
  (a : PreparedPlan st E B₀ t w₁ z₀) (hi : a.plan.threshold ≤ i)
  (P : Packet st E Dg B₀ U₀.W t i w₁.w.q)
  (Ce : ∀ l : P.Label, Centre P l H)
  (R₀ ε δ : ℝ) (F : ∀ t, SeedFrames (lines.line t).cage.W)
  (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (C₀ : ℕ)
  (lifts : ℕ+) {roof : Roof qbar Set.univ}

set_option maxHeartbeats 400000 in
/-- The conjugation, the common points and both orderings are fixed
for all requests of this packet before one observes an event. -/
def SeedPoints : Type :=
  Σ' (g : qbar ≃ₐ[ℚ] qbar)
    (_ : ∀ l x, g (Q.ground.φ x) = (Ce l).ext.toQ x.val)
    (hdv : ∀ l, IsUnit ((Ce l).g.q (st.level i) C.P.d))
    (_ : ∀ l, CommonPointsAt B ((Ce l).g.q (st.level i))
      (g.symm.toRingEquiv.toRingHom.comp (Ce l).ext.toQ) (hdv l))
    (_ : ∀ l (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
      w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event l μ →
        SeedEvent lines B H₀ Y st P Ce g l μ w R₀ ε δ F b₀ h₀ C₀)
    (Z : ∀ _ : P.Label, LiftPairing (S := Localization.Away C.P.d) (C.P.Cover Bᵣ.ring) k)
    (iz : P.Label → ℕ)
    (_ : ∀ l, (Z l).Γ (iz l) ≃ Sol C.P.zeroPoint (C.P.Cover Bᵣ.ring))
    (_ : ∀ l, (Z l).Γ (iz l) ≃ Sol
      (AlgHom.toRingHom (Fractions.lift C.P.d ((Ce l).g.q (st.level i)) (hdv l)))
      (C.P.Cover Bᵣ.ring)),
    ∀ (_ : P.Label) t, (lines.line t).M.D.R →+* qbar

set_option maxHeartbeats 400000 in
/-- The original direct issue at a packet, with the choices from
`seed_inputs` and the data of the two ticket orders. The ambient type
fixes the packet and its entire family of centres. -/
structure SeedReceipt (entry : a.Entries i hi P dq roof) where
  points : SeedPoints lines B H₀ Y st P Ce R₀ ε δ F b₀ h₀ C₀
  levels : Request (2 * f.π.a) dq → a.plan.Active → Sd → ℕ
  e : Request (2 * f.π.a) dq → a.plan.Active → ℕ+
  he : ∀ rq y t, Nat.card (GL (F t).I (ZMod (2 ^ levels rq y t))) ∣ (e rq y).val
  hb : ∀ rq alt t, b₀ t ≤ levels rq alt t
  dvd : ∀ rq alt, ∃ a : ℕ, (e rq alt).val ∣ C₀ * 2 ^ a
  five : Request (2 * f.π.a) dq → a.plan.Active → Five
  ξc : C.P.Cover Bᵣ.ring →+* ℂ
  delay : ℕ → ℕ
  hk : 1 < (st.round.k i : ℝ)
  terms : entry.terms = seedTerms lines st a F levels e he five ξc delay hk lifts
  ord : ∀ n j, (a.plan.packetCounts P hi (a.calendar i hi) entry.terms).start j ≤ n →
    Request (2 * f.π.a) dq → a.plan.Active → Orders
  E₀ : IntermediateField ℚ qbar
  hE : ∀ x, Q.ground.φ x ∈ E₀
  E₁ : IntermediateField ℚ qbar

variable {lines B H₀ Y st a hi P Ce R₀ ε δ F b₀ h₀ C₀ lifts}

set_option maxHeartbeats 400000 in
/-- Use the original entry. Only its terms need transport, since the
blocks and both proofs are already fields of this particular entry. -/
def SeedReceipt.supplied {entry : a.Entries i hi P dq roof}
    (r : SeedReceipt lines B H₀ Y st a hi P Ce R₀ ε δ F b₀ h₀ C₀ lifts entry)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)) :
    { T : entry.programs.EventTest // T.Supplied } := by
  obtain ⟨terms, blocks, depths, slices⟩ := entry
  obtain ⟨points, levels, e, he, hb, dvd, five, ξc, delay, hk, ht, ord, E₀, hE, E₁⟩ := r
  obtain ⟨g, -, hdv, href, events, Z, iz, baseA, baseB, q₀⟩ := points
  change terms = _ at ht
  subst terms
  exact suppliedTest lines B H₀ Y st a hi P Ce g R₀ ε δ F b₀ h₀ C₀
    hopen hdv href levels e he five ξc Z delay hk iz lifts hlifts baseA baseB hb q₀
    blocks depths slices ord hE E₁ events dvd

variable (lines B H₀ Y st R₀ ε δ F b₀ h₀ C₀ lifts)
  {O : ℕ → Opens Dg} {wk : ∀ j, Working (O j)}
  (run : GateSequence st E B₀ t dq roof H wk z₀)

/-- One table and interpolation for the sequence. Each receipt uses
the very entry issued at that packet and those centres. -/
structure SeedRegister where
  hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right)
  hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)
  receipt : ∀ n i hi ha P Ce,
    SeedReceipt lines B H₀ Y st (run.lists n) hi P Ce R₀ ε δ F b₀ h₀ C₀ lifts
      (run.entries n i hi ha P Ce)

variable {lines B H₀ Y st R₀ ε δ F b₀ h₀ C₀ lifts run}
  (reg : SeedRegister lines B H₀ Y st R₀ ε δ F b₀ h₀ C₀ lifts run)

/-- The geometric tests for every packet of the original sequence. -/
def SeedRegister.tests : run.EventTests :=
  fun n i hi ha P Ce => ((reg.receipt n i hi ha P Ce).supplied reg.hopen reg.hlifts).1

omit [Algebra.IsAlgebraic ℚ k] [NumberField ↥f.π.F] in
/-- The choices are simultaneous over all calendar indices, days, requests,
alternatives and observed packet events. -/
theorem SeedRegister.tests_supplied : reg.tests.Supplied :=
  fun n i hi ha P Ce => ((reg.receipt n i hi ha P Ce).supplied reg.hopen reg.hlifts).2

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
