import SectionConjecture.LogBound.SeedEstimates.PeriodTour
import SectionConjecture.LogBound.SeedEstimates.WireLoops

/-!
# Sample the moving wire in its original labels

Trcal 193–311. The action and the row permutations of one wire are
amplified site by site. Compare them once, on the single register,
with the action and column shears in the transported basis. Realize
the sampled lifts on the kernel cover only after this comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Circuit HodgeBounds ShearCalibration SurfaceMetric Arena
open Transport Transport.PeriodCalibration MarkedCharts Filter
open MumfordTate.Spec VolumeComparison AnnularComparison HodgeBounds.FourierGates
open Adapter Puiseux MovingGates
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ}

/-- The main action and arithmetic row labels used on every page of the wire.
The auxiliary register is untouched by the action. -/
structure Letters (w : Wire b ℓ σ) where
  main : w.M.G →* Equiv.Perm b.X
  row : Fin (w.r.n + 1) → Token b
  action (l i g) : w.ρ l i g = pageBoth l (left b (main g)) i
  shear (l i j) : w.shear l i j = pageBoth l (row j) i

namespace Letters

variable {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t}
    {B : Pairing b.n} {F₀ : Filtration b.n} {D ε : ℝ} {L : ℕ}
    {u : Letters w} {wet : w.Wet} {θ : Spin} {s : Equiv.Perm b.X}

/-- A trip on the half-plane, with the Betti coordinates identified by
the given main permutation. Only evaluations of individual sampled
points require the ultrafilter. -/
structure Visits (u : Letters w) (wet : w.Wet) (θ : Spin) (s : Equiv.Perm b.X)
    (W : GridW a t) (B : Pairing b.n) (F₀ : Filtration b.n) (D ε : ℝ) (L : ℕ) where
  U : TopologicalSpace.Opens ℂ
  π : ℍ → U
  m : MarkedLine w.M π b
  trip : m.Trip B W F₀ D ε L
  count : w.C = m.C
  length : trip.n = w.r.n
  action (g) : u.main g = s⁻¹ * m.action g * s
  rows (j) : u.row (Fin.cast (congrArg Nat.succ length) j) =
    (left b s)⁻¹ * (trip.shear j)⁻¹ * left b s
  samples (n : ℕ) : ∀ᶠ (i : ℕ) in a.c.pod.b.U, ∀ j,
    evalMarkings σ (w.palette θ) (wet θ) (Fin.cast (congrArg Nat.succ length) j) =
      m.β ((trip.v j).sample n i)

local notation "span" => TensorBand.span

/-- The induced tour reads the given wire on all sampled pages. In
particular the jet count and evaluation are for the original markings. -/
theorem Visits.atGate (v : u.Visits wet θ s W B F₀ D ε L)
    {c : ChartCover w.M v.π b.X} (h : v.m.Realizes c) (n : ℕ) :
    ∀ᶠ (i : ℕ) in a.c.pod.b.U, (v.trip.tour h).AtGate s n i
      (w.ρ (span n) i) (w.shear (span n) i) w.C (evalMarkings σ (w.palette θ) (wet θ)) := by
  filter_upwards [v.samples n] with i hi
  refine ⟨v.length, ?_, ?_, v.count.trans h.cost.symm, ?_⟩
  · ext g : 1
    rw [u.action, v.action]
    change _ = _ * pageBoth id (c.ρ g) _ * _
    rw [h.rep]
    rfl
  · intro j
    rw [u.shear]
    exact congrArg (fun q => pageBoth (span n) q i) (v.rows j).symm
  · intro j
    exact (hi j).trans (h.eval _).symm

end Letters
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
