import SectionConjecture.LogBound.LocalSplitting.Substitution
import SectionConjecture.LogBound.LocalSplitting.ReceiverLift
import SectionConjecture.LogBound.TraceCharts.SeedRoute
import SectionConjecture.LogBound.TraceCharts.SeedChoice
import SectionConjecture.LogBound.PriceChange.BeltShot

/-!
# The issued gate on one of the seed lines

Trmark 190–218 and trmean 217–250. The same full wire is used for
every change of embedding preserving its base and room restrictions.
Only the seed of this shot determines the representation and rank.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}


open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
local notation "levelAt" i => SeedLine.seedLevel (a.line i) (F i) (levels i)

variable {l b₀ : ℕ} (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
    (pr : Fin (l + 1) → J i) (g : J i → GL (F i).I (ZMod (2 ^ levels i)))

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "M₀" => SeedLine.seedMarked (a.line i) (he₀ i) h₀ hi (RingHom.comp (xb u) (a.coverBase i))
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)
local notation "sheet" j => AtOrder.point a F levels e₀ he₀ u (Sigma.mk i j)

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
abbrev sampledWireChart := (a.line i).seedMarked (he₀ i) h₀ hi
  ((AtOrder.base a F levels e₀ he₀ u).comp (a.coverBase i))

variable (ink : Ink ((a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)).Var)
    (hlit :
      let X' := (a.line i).spread ((F i).level b₀)
      let M' := a.sampledWireChart F levels e₀ he₀ u i h₀ hi
      let U' := (a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)
      ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm Z)
        (γ : (X'.route j shear).Markings M' U'), Lit ink (X'.route j shear) γ)
    (e₁ : J₁ → ℕ+) (C₁ B₁ : Airy qbar) (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset J₁)
    (hsub :
      let M' := a.sampledWireChart F levels e₀ he₀ u i h₀ hi
      let U' := (a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)
      let s' := u₁.plug (L₁.increments U' (π.comp (a.coverBase i)))
      s'.Fits (rootOrders M' U') e₁ none ink (s'.after I₁ ink C₁ B₁ n₁ T₁))
    {ℓ : PrescribedBranch ℂ} (σ₁ : qbar →+* ℂ)
    (hd : (a.sampledWireChart F levels e₀ he₀ u i h₀ hi).e = ℓ.d)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle) (jets : ℕ) {band : TensorBand}
    (act : ∀ a j, GL (F i).I (ZMod (2 ^ levels i)) →* Equiv.Perm (band.area a j))
    (sh : ∀ a j, Fin (l + 1) → Equiv.Perm (band.area a j))

local notation "choices₀" => (fun j => SeedLine.seedRoomChoice (a.line i) (he₀ i) j h₀ hi
  (xb u) (sheet j))
local notation "order₀" => roomOrder (M := M₀) X₀
  (qbar.subtype.comp (xb u)) qbar.subtype rfl choices₀
local notation "fit₀" => OverSpread.route_fit (M := M₀) X₀ (qbar.subtype.comp (xb u))
  qbar.subtype rfl pr (fun _ => Equiv.refl Unit)

/-- The labels of the sampled sheets are transferred to the fitted references
once per vertex. Both the price and the analytic comparison use this wire. -/
def sampledWire : Wire band ℓ σ₁ :=
  issuedWire X₀ pr fit₀ ((order₀) g) (issuedLaws M₀) ink
    (hlit pr (fun _ => Equiv.refl Unit)) u₁ (L₁.increments U₀ (π.comp (a.coverBase i)))
    e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh

local notation "shot₀" => a.sampledWire F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
  ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh

/-- In particular, the belt reads exactly the two axes of the substitution. -/
theorem sampledWire_axes : beltAxes (shot₀).axis = d₁ := rfl

variable (v : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (hv : a.SameReadings F levels e₀ he₀ u v)
    (π' : C.P.Cover B.ring →+* A₁) (hπ : π.comp (a.coverBase i) = π'.comp (a.coverBase i))

local notation "M₁" => SeedLine.seedMarked (a.line i) (he₀ i) h₀ hi (RingHom.comp (xb v) (a.coverBase i))
local notation "new₁" => u₁.plug (L₁.increments U₀ (π'.comp (a.coverBase i)))
local notation "visit₁" sh' => a.sampledRoute F levels e₀ he₀ v i h₀ hi pr g sh'

include hv hπ in
set_option maxHeartbeats 400000 in
/-- Compare the substitutions and the original vertex maps separately.
The latter are the series in the convergence tests before substitution. -/
theorem sampledWire_values (page : ℕ → ℕ) (r : ℕ) :
    (shot₀).s = new₁ ∧
      ∀ j : Fin (l + 1), ((shot₀).γ j).1 = ((visit₁ (sh page r)) j).1 := by
  refine ⟨?_, fun j => ?_⟩
  · exact congrArg (fun d : (a.line i).M.D.R →+* A₁ => u₁.plug (L₁.increments U₀ d)) hπ
  · refine Eq.trans ?_ (a.sampledRoute_eq F levels e₀ he₀ hv i h₀ hi pr g (sh page r) j)
    exact ((X₀).sampled_order (M := M₀) (qbar.subtype.comp (xb u)) qbar.subtype rfl
      (fun j => ((choices₀) j).sample)).choose_spec g pr (fun _ => Equiv.refl Unit) fit₀ j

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
  obtain ⟨hs, hname⟩ := a.sampledWire_values F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
    ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh v hv π' hπ page r
  have hm : (shot₀).marks = γ := by
    funext j
    refine RingHom.ext fun f => ?_
    let read (s : Subst (U₀).Var J₁ qbar) (χ : (levelAt i).A →+* Puiseux (U₀).Var qbar) :=
      s.run (χ f)
    exact (congrArg₂ read hs (hname j)).trans (hγ j f).symm
  change gate (R := Puiseux J₁ qbar) (M := M₀) HahnSeries.C (act page r) D (jets * D)
    (sh page r) (shot₀).marks = _
  rw [hm, hv.1 i]

include hv hπ in
set_option maxHeartbeats 400000 in
/-- The gate and both possible sources of convergence at a receiver walk.
The centre of the witness can be arbitrary, since the jet frame depends
only on the original finite torsor. -/
theorem sampledWire_walk (page : ℕ → ℕ) (r D : ℕ)
    (q₀ : (a.line i).M.D.R →+* qbar)
    (s₀ : Subst (U₀).Var J₁ qbar) (hs : s₀ = new₁)
    (walk : Fin (l + 1) → (levelAt i).A →+* Puiseux (U₀).Var qbar)
    (hr : ∀ j f, walk j f ∈ s₀.Rooted)
    (hw : ∀ j, ((visit₁ (sh page r)) j).1 = walk j)
    {W : Type} [NormedField W] (ω : qbar →+* W) (z₁ : J₁ → W) :
    (shot₀).full page r D =
      gate (R := Puiseux J₁ qbar) (M := (a.line i).seedMarked (he₀ i) h₀ hi q₀)
        HahnSeries.C (act page r) D (jets * D) (sh page r)
        (fun j => substMarking s₀ (walk j) (hr j)) ∧
    ∀ j f,
      (RunConv s₀ ω z₁ (walk j f) ↔ RunConv (shot₀).s ω z₁ (((shot₀).γ j).1 f)) ∧
      (RunConv s₀ ω z₁ (walk j f) ↔
        RunConv (new₁) ω z₁ (((visit₁ (sh page r)) j).1 f)) := by
  have vals := a.sampledWire_values F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
    ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh v hv π' hπ page r
  constructor
  · have eq (j : Fin (l + 1)) (f : (levelAt i).A) :
        substMarking s₀ (walk j) (hr j) f = (new₁).run (((visit₁ (sh page r)) j).1 f) :=
      congrArg₂ (fun t : Subst (U₀).Var J₁ qbar => fun γ : (levelAt i).A →+*
        Puiseux (U₀).Var qbar => t.run (γ f)) hs (hw j).symm
    exact a.sampledWire_full F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
      ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh v hv π' hπ
      page r D (fun j => substMarking s₀ (walk j) (hr j)) eq
  · intro j f
    let test := fun (t : Subst (U₀).Var J₁ qbar) (γ : (levelAt i).A →+* Puiseux (U₀).Var qbar) =>
      RunConv t ω z₁ (γ f)
    exact ⟨(congrArg₂ test (hs.trans vals.1.symm) ((vals.2 j).trans (hw j)).symm).to_iff,
      (congrArg₂ test hs (hw j).symm).to_iff⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
