import SectionConjecture.LogBound.TraceCharts.SheetRay
import SectionConjecture.LogBound.TorusLevels.HProgram

/-!
# Moving leaves of the H program at a marked lift

Trmean 190–205 and 217–250, trchoice 407–425. Fix the Tate seed and the
physical ports of a window. Use the actual route at the chosen lift and
substitute the receiver increments. Before the preparation permutation,
the issued point leaf is the one read on the sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open TraceCharts TateSeeds OperandSheets

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Schanuel.Presentation
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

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

open TraceCharts.BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type}
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

/-- The seed route and its rooted markings at the reference centre of a window. -/
structure OperandSheets.MovingLeaf.Seed {S : Bottom} (M : MarkedChart S) (W : Coords S) where
  LS : Type
  [finite : Fintype LS]
  [dec : DecidableEq LS]
  ρ : M.G → Equiv.Perm LS
  D : ℕ
  m : ℕ
  r : Route S LS
  γ : r.Markings M W
  rooted : ∀ i y, (γ i).1 y ∈ (TateSeeds.fibre W).Rooted

attribute [instance] MovingLeaf.Seed.finite MovingLeaf.Seed.dec

namespace OperandSheets.MovingLeaf.Seed

variable {S : Bottom} {M : MarkedChart S} {W : Coords S} (v : MovingLeaf.Seed M W)
  {N₀ d₀ : ℕ} {Port : Type}

/-- Seed ports with their two modes and Fourier indices. -/
abbrev PortSet := v.LS × Bool × Fin v.D

/-- The stationary factor on the cusp variable. -/
def series : Air Unit qbar v.PortSet :=
  seedGate v.ρ v.D v.m v.r v.γ v.rooted

/-- Assemble the two factors in one letter before scalar preparation. -/
def attach {Z : Type} [Fintype Z] [DecidableEq Z] {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
    (s₀ : Subst W.Var Z qbar) (act : M.G → Equiv.Perm Y₀) (d m : ℕ) {l : ℕ}
    (shear : Fin (l + 1) → Equiv.Perm Y₀) (γ : Fin (l + 1) → M.F.A →+* Puiseux W.Var qbar)
    (hγ : ∀ i y, γ i y ∈ s₀.Rooted) {Vars : Type} (ψ : Z ↪ Vars) (ψ' : Unit ↪ Vars)
    (rest : Type) [Fintype rest] [DecidableEq rest]
    (eM : Pump.Hub N₀ d₀ ((Y₀ × Bool × Fin d) × v.PortSet) × rest ≃ Port)
    (perm : Equiv.Perm Port) : MovingLeaf N₀ d₀ Vars Port where
  S := S
  M := M
  J := W.Var
  J' := Z
  s := s₀
  Lm := Y₀
  ρ := act
  D := d
  m := m
  k := l
  shear := shear
  γ := γ
  hγ := hγ
  U := W
  LS := v.LS
  ρS := v.ρ
  DS := v.D
  mS := v.m
  r := v.r
  γS := v.γ
  hγS := v.rooted
  ψM := ψ
  ψS := ψ'
  Sp := rest
  eM := eM
  τ := perm

end OperandSheets.MovingLeaf.Seed

variable {R paths frames levels} {b₀ N₀ d₀ : ℕ} {Port : Type}
  (atom : R.MovingAtom paths frames levels b₀) (h₀ : 1 ≤ b₀)

local notation "lev" => BlockFrames.level (frames atom.i) b₀
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp lev

section

variable {S : Bottom} {M : MarkedChart S} {W : Coords S} (v : MovingLeaf.Seed M W)
  (rest : Type) [Fintype rest] [DecidableEq rest]
  (eM : Pump.Hub N₀ d₀ (atom.Port × v.PortSet) × rest ≃ Port)
  (perm : Equiv.Perm Port)

/-- The window template with its fixed Tate seed. Use the seed at the reference
centre of the moving atom, unchanged over all lifts of both expansions. -/
abbrev TraceCharts.BlockModel.SheetLeaf.ofSeed : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port where
  moving := atom
  XS := v.PortSet
  seed := v.series
  rest := rest
  eM := eM
  perm := perm

end

variable (v : MovingLeaf.Seed (R.marked (frames atom.i) h₀ atom.hi atom.v)
    (R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames atom.i) b₀)))
  (rest : Type) [Fintype rest] [DecidableEq rest]
  (eM : Pump.Hub N₀ d₀ (atom.Port × v.PortSet) × rest ≃ Port)
  (perm : Equiv.Perm Port)

local notation "tmpl" => SheetLeaf.ofSeed atom v rest eM perm

open LocalSplitting FullRows Specialize EndpointBase Receiver

variable [DecidableEq Λ₀] [DecidableEq J]
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)

local notation "marks" => R.sampledRoute paths frames levels u atom.i h₀ atom.hi
  atom.pr atom.g atom.shear

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable {ink : Ink ((R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames atom.i) b₀)).Var)}
  (hlit : (SheetLeaf.ofSeed atom v rest eM perm).LitAt u h₀ ink)

variable {Vars : Type} (ψ : J₁ ↪ Vars) (ψ' : Unit ↪ Vars)

local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))

/-- Use the sampled markings of this lift for the moving gate. The torsor
and frame are independent of the centre, so the seed stays fixed. -/
def OperandSheets.MovingLeaf.ofSheet : MovingLeaf N₀ d₀ Vars Port := by
  have hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
  refine v.attach s₁ atom.act atom.d atom.m atom.shear (fun j => ((marks) j).1) ?_
    ψ ψ' rest eM perm
  intro j y
  exact (hlit atom.pr atom.shear marks j).2.rooted s₁ hkeep y

/-- The same letter works for every admissible price witness at the observation. -/
theorem OperandSheets.MovingLeaf.ofSheet_leaf
    {ink' : Ink ((R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames atom.i) b₀)).Var)}
    (hlit' : (tmpl).LitAt u h₀ ink') :
    (MovingLeaf.ofSheet atom h₀ v rest eM perm u L₁ π u₁ hlit ψ ψ').leaf =
      (tmpl).point ψ ψ' ((tmpl).formal u h₀ L₁ π u₁ hlit') := rfl

end SectionConjecture.LogBound
