import SectionConjecture.LogBound.ReceiverRamp.Projected
import SectionConjecture.LogBound.ReceiverRamp.WireValue
import SectionConjecture.LogBound.MarkedCharts.AllLifts

/-!
# Reading a receiver at a pair of fixed lifts

Trmark 374–425. The two lifts can be selected after making the
nominations. Use the specialisation of the arc series on the
original units and the ordinary displacements on the smaller wire.
The two end markings are calculated on the corrected tuple.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open TorusCharts.LevelMarkings RegisterMatch MarkedWindows MvPolynomial
open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}
open Equations.Jet Polylogarithm

variable (A : Table ι q b T W d hR sel v anchor a B m c k E x)

open VolumeComparison Puiseux ArcGates ShutterMonomials
open ShutterRoots TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue ReceiverRamp
open InitialMotions MarkedWires EndpointFlags TerminalFrames
variable [HasFullValueGroup] [CharZero K] [NumberField K] {G : Region}
  (U : ShutterRoots.Marking (2 ^ G.len) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ))
  {R₀ K₀ : Type} [CommRing R₀] [Field K₀] [CharZero K₀]
  [ConnectedSpace (PrimeSpectrum R₀)] {u : V.α → R₀ˣ}
  {ω : K₀ →+* completedAt (some p)} (φ : K →+* K₀)
  (τ : completedAt (some p) →+* ℂ) (P : V.α → K)
  (hk : 0 ≤ k) (hN : ¬ p.val ∣ 2 ^ G.len)
  (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
  (hθ : ‖(ω.comp φ) (ι θ)‖ < 1)

open ScalarGates MarkedCharts.LevelFactors
open PriceChange.RoleSlots
open AlgebraicGeometry Matrix MarkedSystems EtalePathAction

variable {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    (o : Orders) (ho : G.len ≤ o.level)
    (z : Arc Δ → completedAt (some p))
    (hz₀ : z (PriceChange.RoleSlots.shared deep) ≠ 0)
    (hz₁ : z (PriceChange.RoleSlots.shared PriceChange.RoleSlots.ramp) ≠ 0)
    {g₀ : Common Δ → ℝ} {g₁ : Arc Δ → ℝ}
    (h₀ : ∀ i, ‖z (PriceChange.RoleSlots.shared i)‖ < rad o.common g₀ i)
    (h₁ : ∀ i, ‖z i‖ < rad o.arc g₁ i)
    (hpos : 0 ≤ g₁)
    (hne : z time ≠ 0) (htime : z time ^ (o.arc time : ℕ) = (ω.comp φ) (ι θ))
    (f : V.α → Puiseux (Bool ⊕ Δ) K)
    {rate : (v : Option Nat.Primes) → (K →+* completedAt v) → Common Δ → ℝ}
    {B₀ : Common Δ → ℝ}
    (rate_ok : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => rate v σ i) (B₀ i))
    {N : Type}
    {inds : N → Type} [∀ n, Fintype (inds n)] [∀ n, DecidableEq (inds n)]
    {d₀ : ℕ} {Dg : ∀ n, Torsor R₀ (GL (inds n) (ZMod (2 ^ (d₀ + 1))))}
    (h₂ : IsUnit (2 : R₀))
    {B' : Type} {x₀ : B' → R₀ →+* K₀}
    {s₀ : ∀ i, TorusActions.Endpoint (2 ^ G.len) (fun j => Units.map (x₀ i).toMonoidHom (u j))}
    {level : G.len ≤ d₀ + 1}
    (m₀ : Nominations Dg u x₀ s₀ level) (i i' : B')
    (C : ChartEnd u (x₀ i) ω (Bool ⊕ Δ)) (C' : ChartEnd u (x₀ i') ω (Option Δ ⊕ Bool ⊕ Δ))
    (p₀ : C.Above τ) (p₁ : C'.Above τ)
    (hw : C.w = z ∘ PriceChange.RoleSlots.shared ∘ wire) (hw' : C'.w = z ∘ arcWire)
    (hs : ∀ j, Specialize.spec ω (z ∘ Sum.inl) (C'.ρ (u j)).val = up ω (C.ρ (u j)).val)

local notation "L₀" => Orders.commonRamp o ho z hz₀ hz₁ h₀
local notation "L₁" => Orders.arcRamp o ho z hz₀ hz₁ h₁

open MarkedCharts

local notation "σ₀" => RingHom.comp ω φ
local notation "dsp" => (fun j => rename wire (f j))
local notation "F₀" => projectedTuple τ C Dg h₂ p₀ (Nominations.frame m₀ i)
local notation "F₁" => projectedTuple τ C' Dg h₂ p₁ (Nominations.frame m₀ i')
local notation "E₀" =>
  TorusActions.RootNames.atLevel (MarkedCharts.LevelFactors.roots Dg u (ChartEnd.point C τ)) level F₀
local notation "E₁" => TorusActions.RootNames.atLevel
  (overCommon Dg u (ChartEnd.match_wire C C' τ z hw hw' hs)) level F₁

include hN hν odd hθ hpos

/-- Read the fixed nominations on the actual registered slots.
The only formal series comparison between the two lifts is on the
original units, before extracting roots. -/
theorem receiver_nominated
    (hf₀ : ∀ j, Based (f j))
    (H₀ : ∀ j, Bill (o.common ∘ wire) (some p) σ₀ (rate (some p) σ₀ ∘ wire) 0
      (-10 * wild (some p) (2 ^ G.len)) (f j))
    (hp : ∀ j, φ (P j) = (s₀ i).r j) (gen : φ U.ζ = (s₀ i).ζ)
    (hg : ∀ j, C.g j = up φ (f j))
    {n : ℕ} (ord : Fin n ≃ (parameters V T W hR sel anchor).model.Q) (D : ℕ+)
    (hh : (A.ordinaryBudget U D P rate_ok hk false deep PriceChange.RoleSlots.ramp o.common
      (o.step_pos G.len)).h (some p) σ₀ ≤ g₀) :
    let hf := fun j => PointRoots.based_rename wire (hf₀ j)
    let H := fun j => PointRoots.bill_rename (e := o.common) (g := rate (some p) σ₀) wire (H₀ j)
    ∃ hY : ∀ i, τ (σ₀ (P i) * eval σ₀ (z ∘ PriceChange.RoleSlots.shared)
      (radical (2 ^ G.len) (dsp i) : Puiseux (Common Δ) K)) = (E₀).r i,
    let hP := fun i => ((E₀).power i).trans ((E₁).power i).symm
    let tm := U.atTime σ₀ τ z time hne htime
    let eq := o.ramp_matches ho z hz₀ hz₁ h₀ h₁
    let ex := o.time_order ho z hz₀ hz₁ h₁
    let w := A.receiverToward U L₀ L₁ σ₀ τ P dsp rate_ok hk hN hν odd
      (E₀).r (E₁).r tm time (o.step G.len) rfl hne (time_not_shared PriceChange.RoleSlots.ramp).symm ex
      hθ htime hpos eq hP hf H hY ord D hh
    let ψ := τ.comp σ₀
    let hβ := basis_ne q ι σ₀
    let he := U.same_values hβ ψ hP ((L₀).last_eq (L₁) τ eq)
      (U.same_time (e := o.arc) σ₀ τ (t := tm) rfl hne ex htime)
    ∀ J₀ : FI, let a := w.run.shared J₀
      a.common = U.withSlots hβ ψ (E₀) ((L₀).last τ) tm he ∧
      a.final.reference.left = U.withSlots hβ ψ (E₁) ((L₁).last τ)
        (slotRoot z τ time hne (o.step G.len)) rfl := by
  intro hf H
  have equal := C.match_wire C' τ z hw hw' hs
  have hwild := LocalEstimates.Facet.wild_coprime hN
  have hlong : wild (some p) (2 ^ (d₀ + 1)) = 0 := by
    have htwo : ‖(2 : completedAt (some p))‖ = 1 := by
      rw [← hν, map_ofNat, odd]
    simp [wild, norm_pow, htwo]
  have marks := m₀.pair h₂ i i' τ hν ultrametric odd hlong hwild C C' p₀ p₁ equal
  have hpow (j : V.α) : φ (P j) ^ (2 ^ G.len : ℕ) = x₀ i (u j) := by
    rw [hp]
    exact congrArg Units.val ((s₀ i).power j)
  have hy := C.priced_wire τ z hw φ P f hpow hg
  exact A.receiver_projected U σ₀ τ P hk hN hν odd hθ C (s₀ i) o ho z hz₀ hz₁ h₀ h₁ hpos
    hne htime dsp rate_ok Dg h₂ C' p₀ p₁ equal (m₀.frame i) (m₀.frame i') level hf H
    (fun j => congrArg ω (hp j)) (congrArg ω gen) hy marks.1 marks.2.1 marks.2.2.1 ord D hh

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
