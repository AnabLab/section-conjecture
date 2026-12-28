import SectionConjecture.LogBound.ReceiverRamp.FixedAddress
import SectionConjecture.LogBound.SeedEstimates.ReceiverInputs
import SectionConjecture.LogBound.MarkedCharts.SectionReset
import SectionConjecture.LogBound.MarkedCharts.Repoint
import SectionConjecture.LogBound.EndpointFlags.SharedPair

/-!
# Both issued level tuples at one receiver

trmark 374–425. Keep the two given paths on the convergence rings.
Their projections carry both the system factors and the point roots.
Only the scalar calculation adds the stationary, ramp and time slots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open TorusCharts.LevelMarkings RegisterMatch MarkedWindows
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
  {κ : qbar →+* closureAt (some p)} (φ : K →+* qbar)
  (τ : completedAt (some p) →+* ℂ) (P : V.α → K)

variable (hk : 0 ≤ k) (hN : ¬ p.val ∣ 2 ^ G.len)
  (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
  (hθ : ‖(Arith.Emb.cHom (Arith.Emb.mk (some p) κ) |>.comp φ) (ι θ)‖ < 1)

open MarkedCharts LevelTorsors
open OAI.AlgebraicGeometry.ZilberPink.Transport (TensorBand)
open HodgeBounds.FourierGates (PrescribedBranch)
open PointEndpoint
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
    (hne : z time ≠ 0) (htime : z time ^ (o.arc time : ℕ) =
      (Arith.Emb.cHom (Arith.Emb.mk (some p) κ) |>.comp φ) (ι θ))
    {rate : (v : Option Nat.Primes) → (K →+* completedAt v) → Common Δ → ℝ}
    {B₀ : Common Δ → ℝ}
    (rate_ok : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => rate v σ i) (B₀ i))
    {Hm : Hall} {u : V.α → Hm.Aˣ}
    {N : Type}
    {inds : N → Type} [∀ n, Fintype (inds n)] [∀ n, DecidableEq (inds n)]
    {d₀ : ℕ} {Dg : ∀ n, Torsor Hm.A (GL (inds n) (ZMod (2 ^ (d₀ + 1))))}
    (h₂ : IsUnit (2 : Hm.A))
    {B' : Type} {x₀ : B' → Hm.A →+* qbar}
    {s₀ : ∀ i, TorusActions.Endpoint (2 ^ G.len) (fun j => Units.map (x₀ i).toMonoidHom (u j))}
    {level : G.len ≤ d₀ + 1}
    (m₀ : Nominations Dg u x₀ s₀ level) (i i' : B')
    {b₁ b₂ : TensorBand} {ℓ ℓ' : PrescribedBranch ℂ} {σ σ' : qbar →+* ℂ}
    {w₀ : SeedEstimates.ArchSlice.Wire b₁ ℓ σ} {w₁ : SeedEstimates.ArchSlice.Wire b₂ ℓ' σ'}
    {j₀ : w₀.A ↪ (Bool ⊕ Δ)} {j₁ : w₁.A ↪ (Option Δ ⊕ Bool ⊕ Δ)}
    {D₀ D₁ : ℕ} {arcRate : Arc Δ → ℝ}
    {z₀ : (Bool ⊕ Δ) → completedAt (some p)}
    {z₁ : (Option Δ ⊕ Bool ⊕ Δ) → completedAt (some p)}
    (a₀ : w₀.Placed φ D₀ (Arith.Emb.mk (some p) κ : Arith.Emb qbar) j₀ (o.common ∘ wire)
      (rate (some p) (Arith.Emb.cHom (Arith.Emb.mk (some p) κ) |>.comp φ) ∘ wire)
      z₀ (z ∘ PriceChange.RoleSlots.shared ∘ wire))
    (a₁ : w₁.Placed φ D₁ (Arith.Emb.mk (some p) κ : Arith.Emb qbar) j₁ (o.arc ∘ arcWire)
      (arcRate ∘ arcWire) z₁ (z ∘ arcWire))
    (φ₀ : Hm.A →+* w₀.S.A) (φ₁ : Hm.A →+* w₁.S.A)
    (paid₀ : PaidUnits w₀.U w₀.M (2 ^ G.len)
      (fun l => Units.map φ₀.toMonoidHom (u l)) w₀.w)
    (paid₁ : PaidUnits w₁.U w₁.M (2 ^ G.len)
      (fun l => Units.map φ₁.toMonoidHom (u l)) w₁.w)
    (e₀ : w₀.M.q.comp φ₀ = x₀ i) (e₁ : w₁.M.q.comp φ₁ = x₀ i')
    (p₀ : (a₀.chart φ₀ u paid₀).Above τ) (p₁ : (a₁.chart φ₁ u paid₁).Above τ)

local notation "place₀" => (Arith.Emb.mk (some p) κ : Arith.Emb qbar)
local notation "ω" => Arith.Emb.cHom place₀
local notation "σ₀" => RingHom.comp ω φ

local notation "C₀" => ChartEnd.atLift (a₀.chart φ₀ u paid₀) e₀
local notation "C₁" => ChartEnd.atLift (a₁.chart φ₁ u paid₁) e₁
local notation "inc₀" => (fun l => rename j₀ (w₀.motion φ₀ u φ l))
local notation "dsp" => (fun l => rename wire (inc₀ l))
local notation "Z₀" => Parameters.systems (parameters V T W hR sel anchor) (Request h d)
local notation "L₀" => Orders.commonRamp o ho z hz₀ hz₁ h₀
local notation "L₁" => Orders.arcRamp o ho z hz₀ hz₁ h₁
local notation "F₀" => projectedTuple τ C₀ Dg h₂ p₀ (Nominations.frame m₀ i)
local notation "F₁" => projectedTuple τ C₁ Dg h₂ p₁ (Nominations.frame m₀ i')
local notation "E₀" =>
  TorusActions.RootNames.atLevel
    (MarkedCharts.LevelFactors.roots Dg u (ChartEnd.point C₀ τ)) level F₀

variable {X : ∀ n, ArithmeticSystem 2 Hm (inds n)} {integral : ∀ n, (X n).Integral}
    (full : ∀ n, IsFrameTorsor (integral n).onAnchorZ (d₀ + 1) (Dg n))
    {Occ : Type} (name : Occ → N) (order : W.α ≃ Σ o, inds (name o))

include hN hν odd hθ hpos

set_option maxHeartbeats 400000 in
/-- One corrected address. The reference path in the common endpoint
fibre is used on both sides. The projections from the original lifts
come from the two paths supplied to `Source.at_placed_cusp`. -/
theorem receiver_placed_pair
    (same : (C₀).point τ = (C₁).point τ)
    (hs : ∀ l, Specialize.spec ω (z ∘ Sum.inl)
      (rename j₁ (w₁.s.run (w₁.U.baseSeries w₁.M.q (φ₁ (u l))))) =
        up ω (rename j₀ (w₀.s.run (w₀.U.baseSeries w₀.M.q (φ₀ (u l))))))
    (hp : ∀ j, φ (P j) = (s₀ i).r j) (gen : φ U.ζ = (s₀ i).ζ)
    {n : ℕ} (ord : Fin n ≃ (parameters V T W hR sel anchor).model.Q) (D : ℕ+)
    (hh : (A.ordinaryBudget U D P rate_ok hk false deep PriceChange.RoleSlots.ramp o.common
      (o.step_pos G.len)).h (some p) σ₀ ≤ g₀)
    (request : Request h d) :
    (∀ j, HEq ((C₀).project τ p₀)
      (restrictLine φ₀ (restrictLine (algebraMap w₀.S.A w₀.S.C.B)
        (restrictLine (a₀.vertex j) p₀)))) ∧
    (∀ j, HEq ((C₁).project τ p₁)
      (restrictLine φ₁ (restrictLine (algebraMap w₁.S.A w₁.S.C.B)
        (restrictLine (a₁.vertex j) p₁)))) ∧
    (∀ n, F₀ (.inl n) = sol ((C₀).project τ p₀) ((m₀.sections i n).map (τ.comp ω)) ∧
      F₁ (.inl n) = sol ((C₁).project τ p₁) ((m₀.sections i' n).map (τ.comp ω))) ∧
    ∃ (hf₀ : ∀ j, Based (inc₀ j))
      (H₀ : ∀ j, Bill (o.common ∘ wire) (some p) σ₀ (rate (some p) σ₀ ∘ wire) 0
        (-10 * wild (some p) (2 ^ G.len)) (inc₀ j))
      (hY : ∀ l, τ (σ₀ (P l) * eval σ₀ (z ∘ PriceChange.RoleSlots.shared)
        (radical (2 ^ G.len) (dsp l) : Puiseux (Common Δ) K)) = (E₀).r l),
    let hf := fun j => PointRoots.based_rename wire (hf₀ j)
    let H := fun j => PointRoots.bill_rename (e := o.common) (g := rate (some p) σ₀) wire (H₀ j)
    let E₁ := (overCommon Dg u (x := (C₀).point τ) (y := (C₁).point τ)
      (fun j => RingHom.congr_fun same.symm (u j))).atLevel level F₁
    let hP := fun i => ((E₀).power i).trans ((E₁).power i).symm
    let tm := U.atTime σ₀ τ z time hne htime
    let eq := o.ramp_matches ho z hz₀ hz₁ h₀ h₁
    let ex := o.time_order ho z hz₀ hz₁ h₁
    let w := A.receiverToward U L₀ L₁ σ₀ τ P dsp rate_ok hk hN hν odd
      (E₀).r (E₁).r tm time (o.step G.len) rfl hne
      (time_not_shared PriceChange.RoleSlots.ramp).symm ex
      hθ htime hpos eq hP hf H hY ord D hh
    let ψ := τ.comp σ₀
    let hβ := basis_ne q ι σ₀
    let he := U.same_values hβ ψ hP ((L₀).last_eq (L₁) τ eq)
      (U.same_time (e := o.arc) σ₀ τ (t := tm) rfl hne ex htime)
    ∀ (path : Line (Hm.loc Hm.zero).toRingHom ((C₀).point τ)) (J₀ : FI),
      let path' : Line (Hm.loc Hm.zero).toRingHom ((C₁).point τ) := same ▸ path
      let M := LevelFactors.movingAt (Z := Z₀) (K := G) full u name order path F₀ level
      let M' := LevelFactors.movingAt (Z := Z₀) (K := G) full u name order path' F₁ level
      (w.run.shared J₀).OnPair M M'
        (U.withSlots hβ ψ (E₀) ((L₀).last τ) tm he)
        (U.withSlots hβ ψ E₁ ((L₁).last τ) (slotRoot z τ time hne (o.step G.len)) rfl) request := by
  have H := a₀.receiver_inputs a₁ φ₀ φ₁ u paid₀ paid₁ hs
  obtain ⟨hY, ends⟩ := A.receiver_nominated U φ τ P hk hN hν odd hθ o ho z hz₀ hz₁
    h₀ h₁ hpos hne htime inc₀ rate_ok h₂ m₀ i i' C₀ C₁ p₀ p₁ rfl rfl H.2.2.2.1
    H.1 H.2.1 hp gen H.2.2.1 ord D hh
  refine ⟨fun j => (ChartEnd.atLift_project (a₀.chart φ₀ u paid₀) e₀ τ p₀).trans
      (a₀.project_vertex φ₀ u paid₀ τ p₀ j),
    fun j => (ChartEnd.atLift_project (a₁.chart φ₁ u paid₁) e₁ τ p₁).trans
      (a₁.project_vertex φ₁ u paid₁ τ p₁ j),
    fun _ => ⟨rfl, rfl⟩, H.1, H.2.1, hY, ?_⟩
  intro hf bill E₁ hP tm eq ex w ψ hβ he path J₀ path' M M'
  exact EndpointFlags.Shared.onPair_of_ends (w.run.shared J₀) M M' _ _ request
    (ends J₀).1 (ends J₀).2

end SectionConjecture.LogBound.Coding.SmallColumns.Table
