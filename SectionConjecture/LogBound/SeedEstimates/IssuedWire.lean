import SectionConjecture.LogBound.MovingGates.ChartInputs
import SectionConjecture.LogBound.SeedEstimates.IssuedDepth
import SectionConjecture.LogBound.TraceCharts.SelectedMarkings
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof

/-!
# The moving wire of an issued route

Trmark 119–141, 269–304 and trchoice 6–9. Pick the sheets by vertex
on the full diagram, then substitute the ordinary inputs, keeping σ
as sampling axis and the pole as cusp axis. The representation and
shear act on the pages of the given band.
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

/-- The frame laws used by the wire hold at every issued level. -/
theorem issuedLaws {S : Bottom} (M : MarkedChart S) : M.frame.Laws := by
  have : Countable S.C.B := CompositeHeights.countable_cage S.C
  exact Jet.DiagonalFrame.of_prerequisites.laws M.frame

variable {k₀ : Type} [Field k₀] {G : AbVar k₀} {d₀ N : ℕ} {V : Universal G d₀}
  {U : ScalarOpen V.family} {K K' : Type} [Field K] [Field K']
  [Algebra (MvPolynomial (Fin d₀) U.C.R) K] [Algebra K K']
  {F : Centre U N K K'} {J Y Z : Type} {P : F.Paths J Y Z}
  {σ₀ : k₀ →+* ℂ} {O : OriginChart G} {r : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {Q : P.OnCover r z σ₀}
  (X : OverSpread S W Q) {M : MarkedChart S} {l : ℕ}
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

/-- Use the same assignment at every occurrence of a vertex. The kept
root orders are read from the fit of the actual substitution. -/
def issuedWire : Wire L ℓ σ where
  S := S
  U := W
  M := M
  r := X.route pr (fun _ => Equiv.refl Unit)
  fit := hr
  laws := laws
  γ := X.selected g pr _ hr
  A := A
  s := u.plug f
  w := w
  v := (u.plug f).after I w C B n T
  e := e
  lit := lit _
  fits := hf
  js := fun h => ((Axes.mem_moved W _).mp h).2 rfl
  axis := ⟨fun b => cond b d.sigma d.cusp, by
    rintro (_ | _) (_ | _) he
    · rfl
    · exact absurd he d.ne
    · exact absurd he d.ne.symm
    · rfl⟩
  sample := rfl
  cusp := rfl
  orders := by
    rintro (_ | _)
    · exact (hf.root_kept none hf.kept).trans hd
    · exact hf.root_kept (some 0) (fun h => ((Axes.mem_moved W _).mp h).2 rfl)
  W := depth
  scale := by
    rintro (_ | _)
    · exact hc
    · exact hs
  phase := phase
  C := jets
  ρ := ρ
  shear := shear

/-- The substituted markings are the readings of the chosen sheets in
the full algebraic family, before fixing the passive phases. -/
theorem issuedWire_marks (i : Fin (l + 1)) (y : M.F.A) :
    (issuedWire X pr hr g laws w lit u f e C B n T hf σ hd depth hs hc phase jets ρ shear).marks
      i y = (u.plug f).run ((X.selected g pr _ hr i).1 y) := rfl

/-- Reusing the cusp vertex forces equality of the endpoint
markings for every issued assignment, before any choice of phase. -/
theorem issuedWire_closed (loop : pr (Fin.last l) = pr 0) :
    let w₀ := issuedWire X pr hr g laws w lit u f e C B n T hf σ hd depth hs hc phase jets ρ shear
    (w₀.γ (Fin.last w₀.r.n)).1 = (w₀.γ 0).1 :=
  X.selected_same g hr hr loop

/-- The numerical tests on the diagram, substitutions and depths
supply the input of `Wire.uniform_issued` for this wire. -/
def issuedWire_issued {k D H c t M₀ s a : ℝ} {m n₀ C₀ : ℕ}
    (degree : (n : ℝ) ≤ k ^ 2)
    (route : w.s (Transport.Port.arch σ) ≤ D)
    (cost : B (Transport.Port.arch σ) + C (Transport.Port.arch σ) +
      geo (fun _ : I => 1) (fun _ => 1) ≤ H * (1 + Real.log k) ^ m)
    (steps : l ≤ n₀) (size : jets ≤ C₀) (sampling : t ≤ s) (time : t ≤ a)
    (sample : ℓ.S true = k ^ s) (cusp : ∃ b ∈ Set.Icc c M₀, ℓ.S false = b * k)
    (passive : ∀ j, j ≠ d.sigma → j ≠ d.cusp →
      depth j = k ^ s ∨ (∃ b ≥ c, depth j = b * k) ∨
        (∃ b ≥ c, depth j = b * k ^ a) ∨ j ∈ T none ∧ 0 < depth j) :
    (issuedWire X pr hr g laws w lit u f e C B n T hf σ hd depth hs hc phase jets ρ shear).Issued
      k D H c t M₀ m n₀ C₀ where
  I := I
  C := C
  B := B
  n := n
  T := T
  after := rfl
  degree := degree
  route := route
  cost := cost
  steps := steps
  jets := size
  s := s
  a := a
  sampling := sampling
  time := time
  sample := sample
  cusp := cusp
  kept _ h := Axes.kept W h
  passive := passive

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
