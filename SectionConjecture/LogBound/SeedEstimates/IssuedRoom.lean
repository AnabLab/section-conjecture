import SectionConjecture.LogBound.SeedEstimates.IssuedWire
import SectionConjecture.LogBound.SeedEstimates.WireRoom
import SectionConjecture.LogBound.TraceCharts.RoomOrder

/-!
# The room of an issued wire

Trmark 190–218, 335–346. One room lift for each vertex gives one
permutation of the assignment set before any visits are read. Keep
the original assignment on those lifts, using the permutation only
to look up the issued wire indexed against the fitted references.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open HodgeBounds.FourierGates
open HodgeBounds.CompositeHeights (Airy)
open Transport VolumeComparison Puiseux MarkedCharts MovingGates
open TorusCharts TraceCharts SAV AV Vertical
open scoped Classical

/-- At a cusp keep the original root order. An ordinary vertex
can use its own order. -/
structure RoomChoice {S : Bottom} (M : MarkedChart S) (W : Coords S) (c : S.A) where
  clear : Clear S.C c M.q
  order : ℕ+
  pitch : Pitch S.C c M.G order
  same : c ∈ S.C.holes → order = M.e
  lift : (M.atVertex c clear order pitch).RoomLift (W.withVertex c)

def RoomChoice.sample {S : Bottom} {M : MarkedChart S} {W : Coords S} {c : S.A}
    (r : RoomChoice M W c) :
    {φ : M.F.A →+* Puiseux W.Var qbar //
      IsVertex M W c (if c ∈ S.C.holes then Polynomial.X else 0) φ} :=
  ⟨_, EndpointBase.isVertex_vertexMarking M W (h := r.clear) (p := r.pitch) r.lift r.same⟩

variable {k₀ : Type} [Field k₀] {G : AbVar k₀} {d₀ N : ℕ} {V : Universal G d₀}
  {U : ScalarOpen V.family} {K K' : Type} [Field K] [Field K']
  [Algebra (MvPolynomial (Fin d₀) U.C.R) K] [Algebra K K']
  {F : Centre U N K K'} {J Y Z : Type} {P : F.Paths J Y Z}
  {σ₀ : k₀ →+* ℂ} {O : OriginChart G} {r : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {Q : P.OnCover r z σ₀}
  (X : OverSpread S W Q) {M : MarkedChart S} {l : ℕ}
  (x : Q.P.Cover F.ring →+* ℂ) (τ : qbar →+* ℂ) (hq : τ.comp M.q = x.comp X.base)
  (t : ∀ v, RoomChoice M W (X.centre v))

def roomOrder : Equiv.Perm (J → M.G) :=
  (X.sampled_order x τ hq (fun j => (t j).sample)).choose

variable
  (pr : Fin (l + 1) → J) (hr : (X.route pr (fun _ => Equiv.refl Unit)).Fit M)
  (g : J → M.G) (laws : M.frame.Laws) (w : MovingGates.Ink W.Var)
  (lit : ∀ γ : (X.route pr (fun _ => Equiv.refl Unit)).Markings M W,
    Lit w (X.route pr (fun _ => Equiv.refl Unit)) γ)
  {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] {d : Axes A}
  {E : IntermediateField ℚ qbar} (u : Axes.Inputs d E I) (f : Axes.Increments W I)
  (e : A → ℕ+) (C B : Airy qbar) (n : ℕ) (T : Option Nat.Primes → Finset A)
  (hf : (u.plug f).Fits (rootOrders M W) e none w ((u.plug f).after I w C B n T))
  {ℓ : PrescribedBranch ℂ} (σ : qbar →+* ℂ) (hd : M.e = ℓ.d)
  (depth : A → ℝ) (hs : depth d.sigma = ℓ.S true) (hc : depth d.cusp = ℓ.S false)
  (phase : A → Circle) (jets : ℕ) {L : TensorBand}
  (ρ : ∀ a i, M.G →* Equiv.Perm (L.area a i))
  (shear : ∀ a i, Fin (l + 1) → Equiv.Perm (L.area a i))

/-- The given translation at the named vertex of this particular
wire. This same entry is reused for every occurrence. -/
def issuedRoom (i : Fin (l + 1)) :
    (issuedWire X pr hr (roomOrder X x τ hq t g) laws w lit u f e C B n T hf
      σ hd depth hs hc phase jets ρ shear).AtRoom i where
  c := X.centre (pr i)
  clear := (t (pr i)).clear
  order := (t (pr i)).order
  pitch := (t (pr i)).pitch
  lift := (t (pr i)).lift
  g := g (pr i)
  marked := (X.sampled_order x τ hq (fun j => (t j).sample)).choose_spec
    g pr (fun _ => Equiv.refl Unit) hr i

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
