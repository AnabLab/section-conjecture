import SectionConjecture.LogBound.TraceCharts.LetterFares
import SectionConjecture.LogBound.LocalSplitting.CommonTuple
import SectionConjecture.LogBound.TraceCharts.ShotFamily
import SectionConjecture.LogBound.TraceCharts.IssuedRoute
import SectionConjecture.LogBound.PriceChange.ChargedWire

/-!
# A charged tag at an issued position

Trmean 190–255. Work at one occurrence of one wire before the
collection. The two uses take the two marking lists of the same
witness, with their original deck changes and all intermediate shears.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

variable [DecidableEq J] {b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open Arith LocalSplitting FullRows Specialize EndpointBase

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice (HRead Moving issuedWire_onAxes)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {R paths frames levels u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}

namespace BeltSource

variable {D₀ : TensorBand} (x : R.BeltSource paths frames levels b₀ D₀)
    (a₁ : R.ShotPrice paths frames levels u x.i h₀ x.hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle)

local notation "coord" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames x.i) b₀)
local notation "subst₀" => u₁.plug (L₁.increments coord (π.comp R.coverBase))
local notation "line₀" => R.lineLevel (frames x.i) (levels x.i)
local notation "shot" => x.wire a₁ σ₁ depth hs₁ hc₁ phase

set_option maxHeartbeats 400000 in
/-- The equality of the entire gate, before evaluation or shifting frequency.
The same lemma serves both sides of the receiver comparison. -/
theorem issued_tag (page : ℕ → ℕ) (r D : ℕ)
    (base : N₁ →+* k) (χ : k →+* qbar) (q₀ : R.M.D.R →+* qbar)
    (δ : ∀ j, Sol base (R.sheet (frames x.i) (levels x.i) j))
    (h : ∀ j, (R.sampledSheet paths frames levels u x.i j).toRingHom = χ.comp (δ j).toRingHom)
    (γ : Fin (x.l + 1) → (line₀).A →+* Puiseux J₁ qbar)
    (hγ : ∀ j f, γ j f = (subst₀).run ((line₀).push (x.g (x.pr j))
      ((R.issuedList (frames x.i) (levels x.i) (x.pr j) h₀ x.hi base χ q₀).γ
        (δ (x.pr j)) 0) f)) :
    (shot).full page r D =
      gate (R := Puiseux J₁ qbar) (M := R.marked (frames x.i) h₀ x.hi q₀)
        HahnSeries.C (x.act page r) D (x.jets * D) (x.sh page r) γ := by
  have he := R.sampledRoute_issued paths frames levels u x.i h₀ x.hi x.pr x.g
    (x.sh page r) base χ q₀ δ h
  have full := R.sampledWire_full paths frames levels u x.i h₀ x.hi x.pr x.g L₁ π u₁
    a₁.ink a₁.lit e₁ a₁.change a₁.lifts a₁.degree a₁.slots a₁.fits σ₁ a₁.ramification
    depth hs₁ hc₁ phase x.jets x.act x.sh u ⟨rfl, fun _ => rfl⟩ π rfl page r D γ
  refine Eq.trans (full ?_) ?_
  · intro j f
    exact (hγ j f).trans (congrArg (subst₀).run (DFunLike.congr_fun (congrFun he j).symm f))
  · rfl

set_option maxHeartbeats 400000 in
/-- At a common occurrence all new slots carry the main slope, up to the
automatic test for a vanishing slope over the rational place. -/
theorem common_pass (hslots : a₁.slots = fun _ => ∅)
    {F : Type} [Field F] [NumberField F] (φ : F →+* qbar) (D : ℕ)
    {v : Option Nat.Primes} (ω : qbar →+* completedAt v) (r : J₁ → ℝ)
    (paid : ∀ j, ((shot).wireBudget φ D).h v (ω.comp φ) j < r j / 2) (j : J₁) :
    (newRate I₁ a₁.ink a₁.change a₁.lifts a₁.degree).press φ (Emb.ofCompleted v (ω.comp φ)) <
        r j / 2 ∨
      (j = d₁.sigma ∧ 0 < r j ∧ ∀ o : Emb qbar, o.base = v → a₁.ink.h o (some 0) = 0) := by
  refine (shot).receiver_pass φ D ω r ?_ paid j
  intro y hc hs o
  have hy : y ∈ (subst₀).new := (Axes.mem_free d₁ _).mpr ⟨hc, hs⟩
  have hz := (subst₀).after_new I₁ a₁.ink a₁.change a₁.lifts a₁.degree a₁.slots o y hy
  have hn : y ∉ a₁.slots o.base := by
    rw [hslots]
    exact Finset.notMem_empty _
  exact hz.trans (ite_eq_right hn)

section Common

variable (δ : I₁ → J₁) (hd : ∀ i, δ i ∈ d₁.free)
local notation "args₀" => Axes.common E₁ e₁ δ hd
local notation "sub₁" => Axes.Inputs.plug args₀ (Lift.increments L₁ coord (π.comp R.coverBase))

set_option maxHeartbeats 400000 in
/-- Common convergence for the charged occurrence in its issued order.
Use the coefficient field of the actual wire at the actual place. -/
theorem common_conv [Algebra.Etale (MvPolynomial X₁ k₁) A₁]
    (a₂ : R.ShotPrice paths frames levels u x.i h₀ x.hi L₁ π args₀ e₁ ℓ)
    (hslots : a₂.slots = fun _ => ∅)
    (change : a₂.change = (L₁.feasible coord (π.comp R.coverBase)).lowest)
    {F : Type} [Field F] [NumberField F] (φ : F →+* qbar) (D : ℕ)
    {v : Option Nat.Primes} (ω : qbar →+* completedAt v) (r : J₁ → ℝ)
    (paid : ∀ j, ((x.wire a₂ σ₁ depth hs₁ hc₁ phase).wireBudget φ D).h v (ω.comp φ) j < r j / 2)
    (cover : ↑(x.wire a₂ σ₁ depth hs₁ hc₁ phase).routeTest ⊆ Set.range φ)
    (inputs : (x.wire a₂ σ₁ depth hs₁ hc₁ phase).InputsOver φ)
    (hδ : ∀ i, 2 * chartDepth I₁ 0 1 ≤ r (δ i))
    (y : J₁ → completedAt v) (hy : ∀ j, ‖y j‖ = rad e₁ r j)
    (base : N₁ →+* k) (χ : k →+* qbar) (q₀ : R.M.D.R →+* qbar)
    (β : ∀ j, Sol base (R.sheet (frames x.i) (levels x.i) j))
    (h : ∀ j, (R.sampledSheet paths frames levels u x.i j).toRingHom = χ.comp (β j).toRingHom) :
    ∀ j f, RunConv sub₁ ω y ((line₀).push (x.g (x.pr j))
      ((R.issuedList (frames x.i) (levels x.i) (x.pr j) h₀ x.hi base χ q₀).γ
        (β (x.pr j)) 0) f) := by
  let p₀ := x.wire a₂ σ₁ depth hs₁ hc₁ phase
  let τ := fun _ : Fin (x.l + 1) => Equiv.refl Unit
  let visits := R.sampledRoute paths frames levels u x.i h₀ x.hi x.pr x.g τ
  have he := R.sampledRoute_issued paths frames levels u x.i h₀ x.hi x.pr x.g
    τ base χ q₀ β h
  have hF := (Route.field_test p₀.M p₀.U p₀.r).choose_spec φ cover visits
  have pass := x.common_pass a₂ σ₁ depth hs₁ hc₁ phase hslots φ D ω r paid
  have hs : e₁ d₁.sigma = 1 := a₂.fits.root_kept (some 0) p₀.js
  have hc : e₁ d₁.cusp = p₀.M.e := a₂.fits.root_kept none a₂.fits.kept
  have cost := add_le_newRate I₁ a₂.ink a₂.change a₂.lifts a₂.degree
  have good := common_on_receiver_sigma (v := v) E₁ δ hd hs hc hy hδ
    (L₁.increments coord (π.comp R.coverBase)) (L₁.feasible coord (π.comp R.coverBase))
    (a₂.lit x.pr τ visits) φ _ (fun o =>
      (congrArg (fun b : Airy qbar => b o + a₂.ink.s o) change.symm).le.trans (cost o))
    pass hF inputs
  intro j f
  exact (congrArg (RunConv sub₁ ω y) (DFunLike.congr_fun (congrFun he j) f)).mp (good j f)

end Common
end BeltSource

section Placed

variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
    (σ₁ : qbar →+* ℂ)
    (θ : Λ → Circle) (ψ : J₁ ↪ Λ) (ax : Bool ↪ Λ)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ j, R.ShotPrice paths frames levels u (f j).i h₀ (f j).hi L₁ π u₁ (e ∘ ψ) ℓ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)

local notation "read₀" => beltRead v f paid σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)
local notation "place₀" => beltChart v f σ₁ e W θ ψ ax hψ paid hs hc
local notation "coord₀" t:max =>
  R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames (BeltSource.i (f t))) b₀)
local notation "plug₀" t:max => Axes.Inputs.plug u₁ (Lift.increments L₁ (coord₀ t) (π.comp R.coverBase))
local notation "level₀" t:max => R.lineLevel (frames (BeltSource.i (f t))) (levels (BeltSource.i (f t)))

omit [Fintype Λ] in
set_option maxHeartbeats 400000 in
/-- One chart tag of the actual registered pair, read in the issued
coordinates of a single sheet. Both sides retain the full wire. -/
theorem chartTag_issued
    (p₀ : HRead v) (c₀ : p₀.moving.Chart Λ)
    (he : (⟨p₀, c₀⟩ : Σ p : HRead v, p.moving.Chart Λ) = ⟨read₀, place₀⟩)
    (η₀ : ℝ) (n₀ r : ℕ) (t : B₀ × Fin v.N)
    (base : N₁ →+* k) (χ : k →+* qbar) (q₀ : R.M.D.R →+* qbar)
    (δ : ∀ j, Sol base (R.sheet (frames (f t).i) (levels (f t).i) j))
    (h : ∀ j, (R.sampledSheet paths frames levels u (f t).i j).toRingHom =
      χ.comp (δ j).toRingHom)
    (γ : Fin ((f t).l + 1) → (level₀ t).A →+* Puiseux J₁ qbar)
    (hγ : ∀ j y, γ j y = (plug₀ t).run ((level₀ t).push ((f t).g ((f t).pr j))
      ((R.issuedList (frames (f t).i) (levels (f t).i) ((f t).pr j) h₀ (f t).hi base χ q₀).γ
        (δ ((f t).pr j)) 0) y)) :
    let D := TensorBand.tone κ η₀ n₀ r
    p₀.moving.chartTags η₀ c₀.wire n₀ r t =
      renameGate ψ (gate (R := Puiseux J₁ qbar) (M := R.marked (frames (f t).i) h₀ (f t).hi q₀)
        HahnSeries.C ((f t).act (TensorBand.span n₀) r) D ((f t).jets * D)
        ((f t).sh (TensorBand.span n₀) r) γ) := by
  intro D
  let tag (a : Σ p : HRead v, p.moving.Chart Λ) :
      Air Λ qbar (TensorBand.area (SeedEstimates.band ι₀ v.p t) (TensorBand.span n₀) r ×
        Bool × Fin D) := a.1.moving.chartTags η₀ a.2.wire n₀ r t
  refine (congrArg tag he).trans ?_
  have eq := (f t).issued_tag (paid t) σ₁ (W ∘ ψ) hs hc (θ ∘ ψ) (TensorBand.span n₀)
    r D base χ q₀ δ h γ hγ
  exact congrArg (renameGate ψ) eq

end Placed

end BlockModel
end SectionConjecture.LogBound.TraceCharts
