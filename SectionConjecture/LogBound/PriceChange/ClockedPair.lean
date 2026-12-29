import SectionConjecture.LogBound.PriceChange.ClockedWalk

/-!
# Both physical Taylor targets on a single marked table

Trwindow 316–352 and trcal 449–475. The ordinary and arc roots can be
chosen at unrelated samples and depths. Retain the continued logarithms
and both approximation estimates along with the exact scalar inputs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems
open PadicSchanuel Encoding EncodingParameters Filter Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns ScalarSteps Polylogarithm
open OAI.NumberTheory.RankCircuits.EC TorusExpansion

variable {F : Type} [Field F] [NumberField F] {P : Nat.Primes} {θ : F} {R : ℕ}

open SmallColumns

variable {B : Band} {V T W : FI} {h d m a k : ℕ} {q : Coding.OutputJets.Pair V P θ R}
    {b : Polynomials V q.β R} {hR : 1 < R} {c T₀ ε C : ℝ} {G H : Hall} {r : Pass G H}
    {logs : Fin h → C(H.Mark, ℂ)} {window : Set G.Mark} {e s : ℝ} {vb va : G.Mark}
    {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} {A : HodgeData S J}
    {ι : A.jets.equationGenerators.α ↪ T.α} {α : F →+* A.jets.field}
    {anchor : Fin h} {f : A.jets.pointVariables.α → PowerSeries F}

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι

set_option maxHeartbeats 400000 in
/-- Use the two estimates at the prescribed samples. The ordinary
point stays at the first shutter value, and the arc supplies *all*
three readings for the extended path. -/
theorem ClockedWalkAt.pair
    (paid : ClockedWalkAt B V T W h d m q b hR c T₀ ε C r logs window k)
    (adm : B.admits e s) (mb : vb ∈ window) (ma : va ∈ window) (fixed : V₀ = V)
    (U : SmallColumns.Table α (tableCodingAt fixed q b).1 (tableCodingAt fixed q b).2
      T W d hR (fun i => A.jets.torusAndLie (.inl i)) (fun i => A.jets.torusAndLie (.inr i))
      anchor a B m c k (A₀).jets.ordinaryEquationColumn f)
    (left : Location A₀ false) (right : Location A₀ true)
    {L : Type} [Field L] [CharZero L] {N : ℕ} [NeZero N] {β θ' : L}
    (M : ShutterRoots.Marking N (multiplier P ⌊ramp B k⌋₊ ^ m) (code B true R R k) β θ')
    (hb : β ≠ 0) (σ : L →+* completedAt none) (τ : F →ₐ[ℚ] ℂ)
    (basis : σ β = τ q.β) (agree : τ.toRingHom = A.jets.embedding.comp α)
    {u tb ta : ℂˣ} (lb : PaidLocationBounds left B k s T₀ (τ θ) a N u tb)
    (la : PaidLocationBounds right B k s T₀ (τ θ) a N u ta)
    (small : right.theta = τ θ ∨ ‖right.theta‖ ≤ Real.exp (-C))
    {I : Type} [Fintype I] {w : I → completedAt none} {l : I → ℕ+} {g : I → ℝ}
    (Xb : PointRoots.Sample (V₀).α N σ w l g)
    {I' : Type} [Fintype I'] {w' : I' → completedAt none} {l' : I' → ℕ+} {g' : I' → ℝ}
    (Xa : PointRoots.Sample (V₀).α N σ w' l' g') {xb xa : ℝ} (hb' : 1 ≤ xb) (ha' : 1 ≤ xa)
    (nearB : ∀ i, ‖Xb.value i - left.point i‖ ≤ Real.exp (-(xb + k)))
    (nearA : ∀ i, ‖Xa.value i - right.point i‖ ≤ Real.exp (-(xa + k)))
    {j : Fin R} (last : j.val + 1 = R) {radius : ℝ}
    (gb : U.Germs τ false left.theta left.point A.jets.displacement radius)
    (ga : U.Germs τ true right.theta right.point A.jets.displacement radius) :
    let value := Units.mk0 (σ β) ((map_ne_zero σ).mpr hb)
    let yb := terminalValues (V := V₀) false
      (M.values (V := V₀) hb σ (Xb.roots (RingHom.id ℂ)) u tb)
    let ya := terminalValues (V := V₀) true
      (M.values (V := V₀) hb σ (Xa.roots (RingHom.id ℂ)) u ta)
    let zb := terminalValues (V := V₀) false
      (sampledValues (A := A₀) B P m k left lb.units value (u ^ N))
    let za := terminalValues (V := V₀) true
      (sampledValues (A := A₀) B P m k right la.units value (u ^ N))
    let Zb := (A₀).chosenOutputLog zb (fun i => logs i (r.lift vb))
    let Za := (A₀).chosenOutputLog za (fun i => logs i (r.lift va))
    let Yb := nearbyOutputLog zb yb Zb
    let Ya := nearbyOutputLog za ya Za
    let seed := tableCodingAt fixed q b
    let scale := playbackScale R (seed.1.a * seed.2.a)
    (∀ i, Complex.exp (logs i (r.lift vb)) = (zb ((A₀).endpointSlot i)).val) →
    (∀ i, Complex.exp (logs i (r.lift va)) = (za ((A₀).endpointSlot i)).val) →
    (∀ i, ‖Yb i - Zb i‖ ≤ Real.exp (-xb)) ∧ (∀ i, ‖Ya i - Za i‖ ≤ Real.exp (-xa)) ∧
    PairedInputs seed.1 B c C k ε U.physical.stage (shutterLogs (τ θ) Ya) Yb
      (scale • taylorLifts left j tatePeriodUnit yb Yb (.inr 2) (.inr 5) hR anchor)
      (scale • taylorLifts right j tatePeriodUnit ya Ya (.inr 2) (.inr 5) hR anchor) := by
  subst V
  intro value yb ya zb za Zb Za Yb Ya seed scale markB markA
  obtain ⟨cb, sb, first⟩ := paid.sample e s adm vb mb A rfl ι U left M hb σ τ basis agree
    Xb u tb lb hb' nearB markB j last gb
  obtain ⟨ca, sa, final⟩ := paid.sample e s adm va ma A rfl ι U right M hb σ τ basis agree
    Xa u ta la ha' nearA markA j last ga
  obtain ⟨lo, hi⟩ := paid.middle τ (ta ^ N).val (la.time.symm ▸ small)
  obtain ⟨table, height, slots, ramp, same, main, bounds, low⟩ :=
    marked_walk_inputs q B U M τ hb σ paid.two paid.one paid.large paid.factorial basis sb sa lo hi
  exact ⟨cb, ca, table, height, slots, ramp, same, main, bounds, low, first, final⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
