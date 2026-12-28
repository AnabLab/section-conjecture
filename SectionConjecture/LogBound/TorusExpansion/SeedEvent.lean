import SectionConjecture.LogBound.TorusExpansion.SeedReception
import SectionConjecture.LogBound.PriceChange.RoleSlots
import SectionConjecture.LogBound.TorusLevels.WitnessPin
import SectionConjecture.LogBound.TorusLevels.DirectIssue

/-!
# Issue the physical receiver witness on a packet event

Use the common axes consumed by the marked wires. The event keeps the
actual representative of the draw, its entries, their truncations and the
corrected roots, together with the ordered witness on the two full fibres.
The time has its own root equation. The actual and truncated error arrays use zero at that
unused index.

The packet uses one conjugation and both lift orders before observing a day.
The result `suppliedTest` is the test on the original packet programs paired
with its proof at every observed event.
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

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "arcSol" => Sol C.P.zeroPoint cover

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

variable {E : IntermediateField f.π.F ℂ_[p]} {Dg : s.Ring c}
  {W : Set (Dg.S → ℂ_[p])}
  {Zp : MarkedJets.Preparation T z} {H : Dg.ListOnOpen z Zp.rate Zp.field Zp.exponent}

section Observed

variable [Fintype σ] [Fintype ρ]
  (H₀ : B.RightData) (Y : Interpolation A c₀ d) (st : Stages f C₁)
  {t i q : ℕ} (P : Packet st E Dg B₀ W t i q)
  (Ce : ∀ a : P.Label, Centre P a H)
  (g : qbar ≃ₐ[ℚ] qbar) (a : P.Label) (μ : Fin (2 * f.π.a) → ℤ)
  (w : qbar →+* ℂ_[p]) (R₀ ε δ : ℝ)
  (F : ∀ t, SeedFrames (lines.line t).cage.W) (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t)
  (C₀ : ℕ)

/-- The final event clause of `seed_inputs`, after choosing one packet
conjugation and observing a label and a receiver. -/
def SeedEvent : Prop :=
  ∃ (ξ : qbar →+* PadicAlgCl p) (j : P.point.C.sample.R.reps),
    (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom ∧ Actual P a μ w j ∧
    (w.comp (Ce a).ext.toQ) ∘ MarkedJets.entries (Ce a).g (st.level i) =
      localEntries P u z j ∧
    (∀ e' : Slots σ ρ f.π.a,
      ‖localEntries P u z j e' - Y.truncAt (st.level i) (st.round.k i) (.inl e')‖ ≤
        exp (-((st.round.k i : ℝ) ^ (1 + ε)))) ∧
    let χ := g.symm.toRingEquiv.toRingHom.comp (Ce a).ext.toQ
    let v := (Ce a).g.q (st.level i)
    let ω := (localPlace ξ).cHom
    (∀ e' : σ, ω (χ (v (u e'))) = (P.point.middle j).val (u e')) ∧
    ∀ {L : Type} [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
      (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : Option (Slots σ ρ f.π.a) → ℕ+) (eL : L → ℕ+)
      (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar),
      ∃ z' : Option (Slots σ ρ f.π.a) → ℂ_[p],
        z' none ^ (eJ none : ℕ) = algebraMap k ℂ_[p] Q.rule.t.val ∧
        (∀ e', z' (some e') ^ (eJ (some e') : ℕ) =
          localEntries P u z j e' - Y.truncAt (st.level i) (st.round.k i) (.inl e')) ∧
        Corrected ⟨p, Fact.out⟩ c₀ ⌊(st.round.k i : ℝ) ^ 2⌋₊ R₀ (st.round.k i) δ
          (ω.comp Q.ground.φ) (Y.arc (st.level i) ∘ fun j => .inl (.inl (ν.index j)))
          none (designated ν) eJ (algebraMap k ℂ_[p] Q.rule.t.val)
          (fun i => ω (χ (v (u (ν.index i))))) z' ∧
        ∃ (hdv : IsUnit (v C.P.d))
          (pair : arcSol ≃ Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover),
          ∀ (levels : Sd → ℕ) (e : ℕ+)
            (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
            (hb : ∀ t, b₀ t ≤ levels t), (∃ a : ℕ, e.val ∣ C₀ * 2 ^ a) →
            SeedInputsAt lines B F levels e he b₀ h₀ hb (H₀.r ∘ H₀.coord) Y (st.level i) v χ
              ξ (st.round.k i) hE eJ eL none (designated ν) Δ hd E₁ z' hdv pair

open PriceChange.RoleSlots SpreadSheets JointPlan.Centres OperandLetters
attribute [local instance] TraceCharts.SpreadSheets.domain JointPlan.Centres.fibreFintype
  JointPlan.Centres.LiftPairing.fibreNonempty

local notation "letters" => Slots σ ρ f.π.a
local notation "increment" => (fun j : ν.J => Sum.inr (Sum.inl (ν.index j) : letters))
local notation "freedom" => (fun j : ν.J => wire_free (Sum.inl (ν.index j) : letters))

variable (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
  (hdv : IsUnit ((Ce a).g.q (st.level i) C.P.d))
  (href : CommonPointsAt B ((Ce a).g.q (st.level i))
    (g.symm.toRingEquiv.toRingHom.comp (Ce a).ext.toQ) hdv)
  {hq dq : ℕ} {Alt : Type} [Fintype Sd] [Fintype Alt]
  (levels : Request hq dq → Alt → Sd → ℕ) (e : Request hq dq → Alt → ℕ+)
  (he : ∀ rq y t, Nat.card (GL (F t).I (ZMod (2 ^ levels rq y t))) ∣ (e rq y).val)
  (five : Request hq dq → Alt → Five)
  (ξc : C.P.Cover Bᵣ.ring →+* ℂ) (rq : Request hq dq) (alt : Alt)
  [IsDomain Bᵣ.ring] [Nontrivial (C.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover Bᵣ.ring) k)
  (delay : ℕ → ℕ) (hk : 1 < (st.round.k i : ℝ)) (iz windows : ℕ) (lifts : ℕ+)
  (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)) (mq : ℕ)
  (baseA : Z.Γ iz ≃ Sol C.P.zeroPoint (C.P.Cover Bᵣ.ring))
  (baseB : Z.Γ iz ≃ Sol (AlgHom.toRingHom (Fractions.lift C.P.d ((Ce a).g.q (st.level i)) hdv))
    (C.P.Cover Bᵣ.ring))
  (hb : ∀ t, b₀ t ≤ levels rq alt t)
  (q₀ : ∀ t, (lines.line t).M.D.R →+* qbar)
  (ord : Orders) {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀)
  (E₁ : IntermediateField ℚ qbar)

local notation "book" => SeedLines.AtOrder.issueFactors lines (fun _ _ => F) levels e he five
local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (Family.spread (SeedFactors.family book) ξc)) lifts
local notation "eJ" => (ord.extra (Δ := letters))
local notation "eL" => (ord.common ∘ (wire (Δ := letters)))
local notation "θ₀" => algebraMap k ℂ_[p] Q.rule.t.val

set_option maxHeartbeats 400000 in
/-- Evidence retained with a physical witness. All levels use the same
representative, time, tuple and outer pairing. The two fibre orders are
fixed by the issue, before the event. -/
def ReceivedAt (r : SuccessWitness p ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows)) : Prop :=
  let χ := g.symm.toRingEquiv.toRingHom.comp (Ce a).ext.toQ
  let v := (Ce a).g.q (st.level i)
  ∃ (ξ : qbar →+* PadicAlgCl p) (j : P.point.C.sample.R.reps)
    (hω : (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom),
    Actual P a μ w j ∧
    (w.comp (Ce a).ext.toQ) ∘ MarkedJets.entries (Ce a).g (st.level i) = localEntries P u z j ∧
    (∀ l : letters, ‖localEntries P u z j l -
      Y.truncAt (st.level i) (st.round.k i) (.inl l)‖ ≤ exp (-((st.round.k i : ℝ) ^ (1 + ε)))) ∧
    (∀ l : σ, (localPlace ξ).cHom (χ (v (u l))) = (P.point.middle j).val (u l)) ∧
    ∃ (roots : Option letters → ℂ_[p]) (ht : roots none ^ (eJ none : ℕ) = θ₀)
      (herr : ∀ l, roots (some l) ^ (eJ (some l) : ℕ) = localEntries P u z j l -
        Y.truncAt (st.level i) (st.round.k i) (.inl l)),
      Corrected ⟨p, Fact.out⟩ c₀ ⌊(st.round.k i : ℝ) ^ 2⌋₊ R₀ (st.round.k i) δ
        ((localPlace ξ).cHom.comp Q.ground.φ)
        (Y.arc (st.level i) ∘ fun j => .inl (.inl (ν.index j))) none (designated ν)
        eJ θ₀ (fun axis => (localPlace ξ).cHom (χ (v (u (ν.index axis))))) roots ∧
      ∃ (pair : arcSol ≃ Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover)
        (hs : SeedInputsAt lines B F (levels rq alt) (e rq alt) (he rq alt) b₀ h₀ hb
          (H₀.r ∘ H₀.coord) Y (st.level i) v χ ξ (st.round.k i) hE eJ eL none (designated ν)
          increment (b' := wireAxes) freedom E₁ roots hdv pair),
        r = seedReception lines (fun _ _ => F) levels e he five ξc rq alt Z delay hk
          iz windows lifts hlifts mq baseA baseB b₀ h₀ hb q₀ pair href hs θ₀
          (Option.elim · 0 (localEntries P u z j))
          (Option.elim · 0 (fun l => Y.truncAt (st.level i) (st.round.k i) (.inl l)))
          ht (by
            rintro (_ | l) h
            · exact (h rfl).elim
            · exact herr l)
          g.toRingEquiv.toRingHom (Ce a).ext.toQ (event_conj g _) w hω H₀.etale hopen

set_option maxHeartbeats 400000 in
/-- Supply the physical witness of one observed event at the given
orders and levels, retaining its evidence and the receiver pin. -/
private theorem SeedEvent.supply
    (ready : SeedEvent lines B H₀ Y st P Ce g a μ w R₀ ε δ F b₀ h₀ C₀)
    (dvd : ∃ a : ℕ, (e rq alt).val ∣ C₀ * 2 ^ a) :
    ∃ r : SuccessWitness p ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows),
      ReceivedAt lines B H₀ Y st P Ce g a μ w R₀ ε δ F b₀ h₀ hopen hdv href levels e he five
        ξc rq alt Z delay hk iz windows lifts hlifts mq baseA baseB hb q₀ ord hE E₁ r ∧
      r.R.σ = w := by
  obtain ⟨ξ, j, hω, hj, entries, bound, centre, pairs⟩ := ready
  obtain ⟨roots, ht, herr, hc, _, pair, hpair⟩ :=
    pairs (b' := wireAxes) hE eJ eL increment freedom E₁
  have hs := hpair (levels rq alt) (e rq alt) (he rq alt) hb dvd
  exact ⟨_, ⟨ξ, j, hω, hj, entries, bound, centre, roots, ht, herr, hc, pair, hs, rfl⟩, rfl⟩

end Observed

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
local instance seedTestLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance seedTestDigit : Digit := ⟨2, Nat.prime_two⟩
local instance seedTestArena : Arena.Facts := Arena.Facts.holds

open TraceCharts.SpreadSheets JointPlan.Centres OperandLetters PriceChange.RoleSlots
attribute [local instance] TraceCharts.SpreadSheets.domain JointPlan.Centres.fibreFintype
  JointPlan.Centres.LiftPairing.fibreNonempty

variable [Fintype σ] [Fintype ρ] [Fintype Sd]
  (H₀ : B.RightData) (Y : Interpolation A c₀ d) (st : Stages f C₁)
  {t i dq : ℕ} {U₀ : Opens Dg} {w₁ : Working U₀} {z₀ : Regime}
  (a : PreparedPlan st E B₀ t w₁ z₀) (hi : a.plan.threshold ≤ i)
  (P : Packet st E Dg B₀ U₀.W t i w₁.w.q)
  (Ce : ∀ l : P.Label, Centre P l H) (g : qbar ≃ₐ[ℚ] qbar)
  (R₀ ε δ : ℝ) (F : ∀ t, SeedFrames (lines.line t).cage.W)
  (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (C₀ : ℕ)
  (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
  (hdv : ∀ l, IsUnit ((Ce l).g.q (st.level i) C.P.d))
  (href : ∀ l, CommonPointsAt B ((Ce l).g.q (st.level i))
    (g.symm.toRingEquiv.toRingHom.comp (Ce l).ext.toQ) (hdv l))
  (levels : Request (2 * f.π.a) dq → a.plan.Active → Sd → ℕ)
  (e : Request (2 * f.π.a) dq → a.plan.Active → ℕ+)
  (he : ∀ rq y t, Nat.card (GL (F t).I (ZMod (2 ^ levels rq y t))) ∣ (e rq y).val)
  (five : Request (2 * f.π.a) dq → a.plan.Active → Five)
  (ξc : C.P.Cover Bᵣ.ring →+* ℂ)
  [IsDomain Bᵣ.ring] [Nontrivial (C.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  (Z : ∀ _ : P.Label, LiftPairing (S := Localization.Away C.P.d) (C.P.Cover Bᵣ.ring) k)
  (delay : ℕ → ℕ) (hk : 1 < (st.round.k i : ℝ)) (iz : P.Label → ℕ) (lifts : ℕ+)
  (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring))
  (baseA : ∀ l, (Z l).Γ (iz l) ≃ Sol C.P.zeroPoint (C.P.Cover Bᵣ.ring))
  (baseB : ∀ l, (Z l).Γ (iz l) ≃ Sol
    (AlgHom.toRingHom (Fractions.lift C.P.d ((Ce l).g.q (st.level i)) (hdv l)))
    (C.P.Cover Bᵣ.ring))
  (hb : ∀ rq alt t, b₀ t ≤ levels rq alt t)
  (q₀ : ∀ (_ : P.Label) t, (lines.line t).M.D.R →+* qbar)
  {roof : Roof qbar Set.univ}

local notation "book" => SeedLines.AtOrder.issueFactors lines (fun _ _ => F) levels e he five
local notation "issued" => PreparedPlan.FramesAt.table
  (SpreadFrames.generic (Family.spread (SeedFactors.family book) ξc)) lifts

/-- The exact table appearing in the terms field of the packet. -/
abbrev seedTerms := (issued).terms delay hk

variable (blocks : a.plan.PacketBlocks P hi (a.calendar i hi)
    (seedTerms lines st a F levels e he five ξc delay hk lifts))
  (depths : blocks.Depths) (slices : blocks.Covers roof a.trace)
  (ord : ∀ n j, (a.plan.packetCounts P hi (a.calendar i hi)
    (seedTerms lines st a F levels e he five ξc delay hk lifts)).start j ≤ n →
      Request (2 * f.π.a) dq → a.plan.Active → Orders)
  {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀)
  (E₁ : IntermediateField ℚ qbar)

set_option maxHeartbeats 400000 in
/-- The evidence used after selecting the receiver lists. The length
of the witness is the packet length by definition. -/
def seedTest :
    (PreparedPlan.Entries.programs (a := a) (P := P) (hi := hi) (d := dq) (Y := roof)
      ⟨(issued).terms delay hk, blocks, depths, slices⟩).EventTest :=
  fun j n hn rq alt l w _ =>
    ReceivedAt lines B H₀ Y st P Ce g l (fun t => rq.exp t) w R₀ ε δ F b₀ h₀
      hopen (hdv l) (href l) levels e he five ξc rq alt (Z l) delay hk (iz l)
      (((a.calendar i hi alt.1).raw j).window n) lifts hlifts j (baseA l) (baseB l)
      (hb rq alt) (q₀ l) (ord n j hn rq alt) hE E₁

local notation "test₀" => seedTest lines B H₀ Y st a hi P Ce g R₀ ε δ F b₀ h₀
  hopen hdv href levels e he five ξc Z delay hk iz lifts hlifts baseA baseB hb q₀
  blocks depths slices ord hE E₁

set_option maxHeartbeats 400000 in
/-- `seed_inputs` supplies the event premise before the packet. This
applies it to every issued day and request at its observed label. -/
def suppliedTest
    (events : ∀ l (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
      w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event l μ →
        SeedEvent lines B H₀ Y st P Ce g l μ w R₀ ε δ F b₀ h₀ C₀)
    (dvd : ∀ rq alt, ∃ a : ℕ, (e rq alt).val ∣ C₀ * 2 ^ a) :
    { T : (PreparedPlan.Entries.programs (a := a) (P := P) (hi := hi) (d := dq) (Y := roof)
        ⟨(issued).terms delay hk, blocks, depths, slices⟩).EventTest // T.Supplied } := by
  refine ⟨test₀, ?_⟩
  intro j n hn rq alt l w hw
  exact SeedEvent.supply lines B H₀ Y st P Ce g l (fun t => rq.exp t) w R₀ ε δ F b₀ h₀ C₀
    hopen (hdv l) (href l) levels e he five ξc rq alt (Z l) delay hk (iz l)
    (((a.calendar i hi alt.1).raw j).window n) lifts hlifts j (baseA l) (baseB l)
    (hb rq alt) (q₀ l) (ord n j hn rq alt) hE E₁ (events l _ w hw) (dvd rq alt)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
