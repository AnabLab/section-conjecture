import SectionConjecture.LogBound.PointRoots.Time
import SectionConjecture.LogBound.PriceChange.RoleSlots
import SectionConjecture.LogBound.MarkedCharts.ChartEnd
import SectionConjecture.LogBound.ReceiverRamp.NamedJunction

/-!
# Nominated tuples on the two registered receiver ramps

Trmark 386–425. The price already used for the ordinary ramp pays
for the comparison of the short root over the arithmetic coefficient
field with the one read at a projected algebraic marking. Use the
time and ramp slots of one corrected sample for both lists.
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
  {L : Type} [Fintype L] [DecidableEq L]
  (l : ReceiverRamp.Ramp L p (2 ^ G.len))
  (σ : K →+* completedAt (some p)) (τ : completedAt (some p) →+* ℂ)
  (P : V.α → K) (f : V.α → Puiseux L K)
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Rρ i))
  (hk : 0 ≤ k) (hN : ¬ p.val ∣ 2 ^ G.len)
  (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
  (hθ : ‖σ (ι θ)‖ < 1)

open ScalarGates MarkedCharts.LevelFactors

variable {R₀ K₀ J : Type} [CommRing R₀] [Field K₀] [CharZero K₀] [Fintype J]
    {u : V.α → R₀ˣ} {a₀ : R₀ →+* K₀} {ω : K₀ →+* completedAt (some p)}
    (C : ChartEnd u a₀ ω J)
    (s : TorusActions.Endpoint (2 ^ G.len) (fun i => Units.map a₀.toMonoidHom (u i)))

include hN hν in
theorem ramp_priced_root (hf : ∀ i, Based (f i))
    (H : ∀ i, Bill l.e (some p) σ (ρ (some p) σ) 0 (-10 * wild (some p) (2 ^ G.len)) (f i))
    (D : ℕ+)
    (hh : (A.ordinaryBudget U D P hρ hk false l.u₀ l.u l.e l.positive).h (some p) σ ≤ l.g)
    (hp : ∀ i, σ (P i) = ω (s.r i))
    (hy : ∀ i, τ ((σ (P i)) ^ (2 ^ G.len : ℕ) * (1 + eval σ l.z (f i))) =
      C.point τ (u i)) (i : V.α) :
    τ (σ (P i) * eval σ l.z (radical (2 ^ G.len) (f i) : Puiseux L K)) =
      τ (ω (s.r i)) * C.short τ G.len i := by
  have hm : ((↑(2 ^ G.len : ℕ) : ℤ) * l.j) = (l.e l.u₀ : ℤ) := by exact_mod_cast l.hj₀
  have hn : ((↑(2 ^ G.len : ℕ) : ℤ) * l.j) = (l.e l.u : ℤ) := by exact_mod_cast l.hj
  have le : ρ (some p) σ ≤ l.g :=
    rho_le_of_slope (parameters V T W hR sel anchor).model.R hm hn
      (add_nonneg (envelope_nonneg A.physical.rampIndex (A.sharedRates_nonneg hk)
        (A.rampCoeffs U P false) σ)
        (radEnvelope_nonneg A.physical.rampIndex (A.sharedRates_nonneg hk) (some p) (2 ^ G.len))) hh
  have hw := LocalEstimates.Facet.wild_coprime hN
  have H' := (H i).mono le ((show 0 ≤ ρ (some p) σ from fun j => (hρ j).nonneg _ _).trans le)
    le_rfl le_rfl
  rw [hw, mul_zero] at H'
  exact C.priced_root τ hw hν ultrametric (hf i) H' l.strict
    (congrArg Units.val (s.power i)) (hp i) (hy i)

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
    (hne : z time ≠ 0) (htime : z time ^ (o.arc time : ℕ) = σ (ι θ))
    (dsp : V.α → Puiseux (Common Δ) K)
    {rate : (v : Option Nat.Primes) → (K →+* completedAt v) → Common Δ → ℝ}
    {B₀ : Common Δ → ℝ}
    (rate_ok : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => rate v σ i) (B₀ i))
    [ConnectedSpace (PrimeSpectrum R₀)] {N J' : Type} [Fintype J']
    {inds : N → Type} [∀ n, Fintype (inds n)] [∀ n, DecidableEq (inds n)]
    {d₀ : ℕ} {a₁ : R₀ →+* K₀}
    (Dg : ∀ n, Torsor R₀ (GL (inds n) (ZMod (2 ^ (d₀ + 1)))))
    (h₂ : IsUnit (2 : R₀))
    (C' : ChartEnd u a₁ ω J') (p₀ : C.Above τ) (p₁ : C'.Above τ)
    (equal : ∀ i, C'.point τ (u i) = C.point τ (u i))
    (t₁ : Frames (MarkedCharts.LevelFactors.family Dg u) a₀)
    (t₂ : Frames (MarkedCharts.LevelFactors.family Dg u) a₁)
    (level : G.len ≤ d₀ + 1)

local notation "L₀" => Orders.commonRamp o ho z hz₀ hz₁ h₀
local notation "L₁" => Orders.arcRamp o ho z hz₀ hz₁ h₁

open MarkedCharts

/-- Evaluate the full system tuple using the chosen projected path. -/
def projectedTuple : Frames (MarkedCharts.LevelFactors.family Dg u) (C.point τ) :=
  letI := etale Dg u h₂
  fun j => sol (C.project τ p₀) ((t₁ j).map (τ.comp ω))

local notation "F₀" => projectedTuple τ C Dg h₂ p₀ t₁
local notation "F₁" => projectedTuple τ C' Dg h₂ p₁ t₂
local notation "E₀" =>
  TorusActions.RootNames.atLevel (MarkedCharts.LevelFactors.roots Dg u (ChartEnd.point C τ)) level F₀
local notation "E₁" => TorusActions.RootNames.atLevel (overCommon Dg u equal) level F₁

include hN hν odd hθ hpos

/-- Use the two readings of `projected_readings` for the same indexed
tuple of time, error and common arguments. The proof supplies the
priced root, common time, both ramp slots, and projected arc time. -/
theorem receiver_projected
    (hf : ∀ i, Based (dsp i))
    (H : ∀ i, Bill o.common (some p) σ (rate (some p) σ) 0
      (-10 * wild (some p) (2 ^ G.len)) (dsp i))
    (hp : ∀ i, σ (P i) = ω (s.r i)) (gen : σ U.ζ = ω s.ζ)
    (hy : ∀ i, τ ((σ (P i)) ^ (2 ^ G.len : ℕ) * (1 + eval σ (z ∘ PriceChange.RoleSlots.shared) (dsp i))) =
      C.point τ (u i))
    (hgen : ((E₀).ζ : ℂ) = τ (ω s.ζ)) (hgen' : ((E₁).ζ : ℂ) = τ (ω s.ζ))
    (hroot : ∀ i, τ (ω (s.r i)) * C.short τ G.len i = ((E₀).r i : ℂ))
    {n : ℕ} (ord : Fin n ≃ (parameters V T W hR sel anchor).model.Q) (D : ℕ+)
    (hh : (A.ordinaryBudget U D P rate_ok hk false deep PriceChange.RoleSlots.ramp o.common
      (o.step_pos G.len)).h (some p) σ ≤ g₀) :
    ∃ hY : ∀ i, τ (σ (P i) * eval σ (z ∘ PriceChange.RoleSlots.shared)
      (radical (2 ^ G.len) (dsp i) : Puiseux (Common Δ) K)) = (E₀).r i,
    let hP := fun i => ((E₀).power i).trans ((E₁).power i).symm
    let tm := U.atTime σ τ z time hne htime
    let eq := o.ramp_matches ho z hz₀ hz₁ h₀ h₁
    let ex := o.time_order ho z hz₀ hz₁ h₁
    let w := A.receiverToward U L₀ L₁ σ τ P dsp rate_ok hk hN hν odd
      (E₀).r (E₁).r tm time (o.step G.len) rfl hne (time_not_shared PriceChange.RoleSlots.ramp).symm ex
      hθ htime hpos eq hP hf H hY ord D hh
    let ψ := τ.comp σ
    let hβ := basis_ne q ι σ
    let he := U.same_values hβ ψ hP ((L₀).last_eq (L₁) τ eq)
      (U.same_time (e := o.arc) σ τ (t := tm) rfl hne ex htime)
    ∀ J₀ : FI, let a := w.run.shared J₀
      a.common = U.withSlots hβ ψ (E₀) ((L₀).last τ) tm he ∧
      a.final.reference.left = U.withSlots hβ ψ (E₁) ((L₁).last τ)
        (slotRoot z τ time hne (o.step G.len)) rfl := by
  have hY := fun i => (A.ramp_priced_root U L₀ σ τ P dsp rate_ok hk hN hν C s
    hf H D hh hp hy i).trans (hroot i)
  refine ⟨hY, ?_⟩
  intro hP tm eq ex w ψ hβ he J₀
  exact A.receiverToward_named U L₀ L₁ σ τ P dsp rate_ok hk hN hν odd
    tm time (o.step G.len) rfl hne (time_not_shared PriceChange.RoleSlots.ramp).symm ex hθ htime hpos eq
    (MarkedCharts.LevelFactors.roots Dg u (C.point τ)) (overCommon Dg u equal)
    level F₀ F₁ hf H hY ord D hh J₀
    (hgen.trans (congrArg τ gen.symm)) (hgen'.trans (congrArg τ gen.symm))

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
