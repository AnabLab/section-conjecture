import SectionConjecture.LogBound.PriceChange.BeltShot
import SectionConjecture.LogBound.TraceCharts.BlockChoice
import SectionConjecture.LogBound.TraceCharts.GraphRay
import SectionConjecture.LogBound.TraceCharts.MovingAtom
import SectionConjecture.LogBound.TraceCharts.RebaseRoute

/-!
# The full gate of an issued wire

Trmark 190–218 and trmean 217–250. Fix the algebraic wire using
the original marking order. Identify its full gate at each page
with the gate of the sampled vertices on the joint graph. The
translated graph may use a different lift and comparison map.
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
local notation "levelAt" i => R.lineLevel (frames i) (levels i)
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

variable [DecidableEq J] {l b₀ : ℕ}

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
  (pr : Fin (l + 1) → J) (g : J → GL (Ix × Ix) (ZMod (2 ^ levels i)))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "M₀" => R.marked (frames i) h₀ hi (RingHom.comp (xb u) R.coverBase)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)
local notation "sheet" j => R.sampledSheet paths frames levels u i j

open Receiver
open SeedEstimates.ArchSlice (Wire issuedWire roomOrder issuedLaws)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

/-- The marked chart at the original sheet. -/
abbrev sampledWireChart := R.marked (frames i) h₀ hi ((xb u).comp R.coverBase)

variable (ink : Ink (R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)).Var)
    (hlit :
      let X' := R.spread (BlockFrames.level (frames i) b₀)
      let M' := R.sampledWireChart paths frames levels u i h₀ hi
      let U' := R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
      ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
        (γ : (X'.route j shear).Markings M' U'), Lit ink (X'.route j shear) γ)
    (e₁ : J₁ → ℕ+) (C₁ B₁ : Airy qbar) (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset J₁)
    (hsub :
      let M' := R.sampledWireChart paths frames levels u i h₀ hi
      let U' := R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
      let s' := u₁.plug (L₁.increments U' (π.comp R.coverBase))
      s'.Fits (rootOrders M' U') e₁ none ink (s'.after I₁ ink C₁ B₁ n₁ T₁))
    {ℓ : PrescribedBranch ℂ} (σ₁ : qbar →+* ℂ)
    (hd : (R.sampledWireChart paths frames levels u i h₀ hi).e = ℓ.d)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle) (jets : ℕ) {band : TensorBand}
    (act : ∀ a j, GL (Ix × Ix) (ZMod (2 ^ levels i)) →* Equiv.Perm (band.area a j))
    (sh : ∀ a j, Fin (l + 1) → Equiv.Perm (band.area a j))

local notation "choices₀" => (fun j => R.roomChoice (frames i) (levels i) j h₀ hi
  (xb u) (sheet j))
local notation "order₀" => roomOrder (M := M₀) X₀
  (qbar.subtype.comp (xb u)) qbar.subtype rfl choices₀
local notation "fit₀" => OverSpread.route_fit (M := M₀) X₀ (qbar.subtype.comp (xb u))
  qbar.subtype rfl pr (fun _ => Equiv.refl Unit)

/-- The labels of the sampled sheets are transferred to the fitted references
once per vertex. Both the price and the analytic comparison use this wire. -/
def sampledWire : Wire band ℓ σ₁ :=
  issuedWire X₀ pr fit₀ ((order₀) g) (issuedLaws M₀) ink
    (hlit pr (fun _ => Equiv.refl Unit)) u₁ (L₁.increments U₀ (π.comp R.coverBase))
    e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh

local notation "shot₀" => R.sampledWire paths frames levels u i h₀ hi pr g L₁ π u₁
  ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh

/-- In particular, the belt reads exactly the two axes of the substitution. -/
theorem sampledWire_axes : beltAxes (shot₀).axis = d₁ := rfl

variable (v : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
    (hv : R.SameReadings paths frames levels u v)
    (π' : C.P.Cover B.ring →+* A₁) (hπ : π.comp R.coverBase = π'.comp R.coverBase)

local notation "M₁" => R.marked (frames i) h₀ hi (RingHom.comp (xb v) R.coverBase)
local notation "new₁" => u₁.plug (L₁.increments U₀ (π'.comp R.coverBase))
local notation "visit₁" sh' => R.sampledRoute paths frames levels v i h₀ hi pr g sh'

include hv hπ in
set_option maxHeartbeats 400000 in
/-- Specialization at the prescribed page and degree. The new readings need
only agree on the base and the named rooms. The output retains the full gate
on the wire, including its inverse and the original intermediate shears. -/
theorem sampledWire_full (page : ℕ → ℕ) (r D : ℕ)
    (γ : Fin (l + 1) → (levelAt i).A →+* Puiseux J₁ qbar)
    (hγ : ∀ j f, γ j f = (new₁).run (((visit₁ (sh page r)) j).1 f)) :
    (shot₀).full page r D =
      gate (R := Puiseux J₁ qbar) (M := M₁) HahnSeries.C (act page r) D (jets * D)
        (sh page r) γ := by
  have hname (j : Fin (l + 1)) :
      ((shot₀).γ j).1 = ((visit₁ (sh page r)) j).1 := by
    refine Eq.trans ?_ (R.sampledRoute_eq paths frames levels hv i h₀ hi pr g (sh page r) j)
    exact ((X₀).sampled_order (M := M₀) (qbar.subtype.comp (xb u)) qbar.subtype rfl
      (fun j => ((choices₀) j).sample)).choose_spec g pr (fun _ => Equiv.refl Unit) fit₀ j
  have hm : (shot₀).marks = γ := by
    funext j
    refine RingHom.ext fun f => ?_
    let read (d : R.M.D.R →+* A₁) (χ : (levelAt i).A →+* Puiseux (U₀).Var qbar) :=
      (u₁.plug (L₁.increments U₀ d)).run (χ f)
    exact (congrArg₂ read hπ (hname j)).trans (hγ j f).symm
  change gate (R := Puiseux J₁ qbar) (M := M₀) HahnSeries.C (act page r) D (jets * D)
    (sh page r) (shot₀).marks = _
  rw [hm, hv.1]

variable (κ η₀ : ℝ) (n₀ r : ℕ)
    (v₀ : R.M.D.R →+* qbar) (q₀ : (R.lineLevel (frames i) (levels i)).A →+* ℂ)

local notation "page₀" => TensorBand.span n₀
local notation "tone₀" => TensorBand.tone κ η₀ n₀ r

/-- A complex atom on the actual page. Its data do not involve the marking,
the ordinary variables, the two choices of lift or the comparison map. -/
def beltAtom : R.MovingAtom paths frames levels b₀ where
  i := i
  hi := hi
  v := v₀
  l := l
  pr := pr
  g := g
  q₀ := q₀
  Y₀ := band.area page₀ r
  act := act page₀ r
  d := tone₀
  m := jets * tone₀
  shear := sh page₀ r


end BlockModel
end SectionConjecture.LogBound.TraceCharts
