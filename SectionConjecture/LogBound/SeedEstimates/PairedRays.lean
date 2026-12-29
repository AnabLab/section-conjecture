import SectionConjecture.LogBound.SeedEstimates.TupleDisk
import SectionConjecture.LogBound.SeedEstimates.TupleReturn
import SectionConjecture.LogBound.SeedEstimates.RootedReturn
import SectionConjecture.LogBound.SeedEstimates.IssuedCorner

/-!
# Both corrected projections of the nominated source

Trmark 197–212 and 426–433. Keep the actual square of each arm
at both ends, so transport of the issued ticket can be compared
before restricting to the paid level. The sample moves radially
and every passive coordinate stays fixed on this part of the path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid Groups
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice HodgeState
open TraceCharts MarkedCharts LocalSplitting Specialize HallFrames RoomCap
open GeneratingLine Polynomial
open MovingGates Metric
open scoped Alphabet

local instance pairedRaysDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I]
    {O : VariationTuple} {A₀ : TensorPresentation O I} {J : Hall} {D : Cage J}
    {b : TupleIndex O → J.A} {ports : ∀ j, Pass D.W (O.U j)}
    {hc : D.cusp} {R : Type} [CommRing R] [Algebra R[X] J.A] {ev : J.A →+* R}
    {Z : Set (TupleIndex O → ℂ)} {r δ : ℝ} {χ : R →+* ℂ}
    {φ : Move} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {letters : w.Letters}
    {α : letters.Program} {wet : w.Wet} {n : ℕ}
    {levels : ∀ k : ℕ, Torsor D.W.A (GL I (ZMod (2 ^ k)))}
    (full : ∀ k, LevelTorsors.IsFrameTorsor (composite_integral A₀ ports).onAnchorZ k (levels k))
    {k cost speed ε : ℝ} {fuel : ThermalData k} {temp : Therm}
    {W₀ : GridW fuel temp} {N : ℕ}

local notation "L₀" => TensorBand.mk (FI.of I) K

local notation "E₀" => CuspLine.rooted D hc ℓ.d
local notation "π₀" => CuspLine.projection D hc ℓ.d

/-- The same corrected home works with every angle. The ray at the
far end is the rooted cap of the displayed path, including its log. -/
def Source.PairedRays {x₀ : J.A →+* ℂ} {u₀ : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ}
    {a₀ : Ray (E₀).A} {h₀ : (E₀).Runs a₀ x₀ u₀} {C : Extension (E₀)}
    (d : Source (L := L₀) (integral := composite_integral A₀ ports) C h₀ A₀
      (chosen full) n α)
    (face : w.S.A →+* J.A) (φ : Move) (base : J.A →+* ℂ) : Prop :=
  ∃ (arms : ∀ j, Arm (E₀) (O.B j) ℓ.d) (r : ℝ)
    (τ₀ : ℂ) (f₀ : O.RayLift (RingHom.id ℂ) 0 τ₀)
    (H₀ : Correction O) (p₀ : End f₀ H₀ (Puiseux.q τ₀)),
    (∀ t a, a₀.point t (CuspLine.passive D hc ℓ.d a) = x₀ a) ∧
    (∀ t, a₀.z t = rayLog τ₀ t / (ℓ.d.val : ℂ)) ∧
    d.o = p₀.origin ∧ d.leg = (fun j => (arms j).sq.openMap) ∧
    (∀ j, d.map.comp (ports j).ψ = d.leg j) ∧
    Clear f₀ H₀ r ∧ ‖Puiseux.q τ₀‖ ≤ r ∧
    AlongCap (E₀) f₀ H₀ (Puiseux.q τ₀) x₀ a₀ (fun j => (arms j).sq) ℓ.d ∧
    ∀ {x θ : Circle} {s τ : ℂ}, Source.AtAngles ℓ x θ s τ →
    ∀ f : O.RayLift φ s τ,
    ∃ (β : unitInterval → J.A →+* ℂ) (hβ : Continuous β) (clear : CuspLine.Clear D β τ)
      (H : Correction O),
      let c := CuspLine.cap D hc ℓ.d hβ clear
      β 0 = base ∧
      (∀ t : unitInterval, β t (face (w.U.u 0)) = (t : ℝ) * s) ∧
      (∀ t (i : Fin w.U.g), β t (face (w.U.u i.succ)) = σ (w.M.q (w.U.u i.succ)) +
        subPt w.s σ (w.palette (DiagramBounds.pair x θ)) (some i.succ)) ∧
      Clear f H r ∧ ‖Puiseux.q τ‖ ≤ r ∧
      AlongCap (E₀) f H (Puiseux.q τ) c.x c.ray (fun j => (arms j).sq) ℓ.d

/-- Extract both projections before the marked endpoint is chosen. -/
theorem Source.paired_rays (A : TupleDisk b ports hc ev Z r δ ℓ.d)
    {x₀ : J.A →+* ℂ} {u₀ : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ} {a₀ : Ray (E₀).A}
    (h₀ : (E₀).Runs a₀ x₀ u₀)
    {τ₀ : ℂ} {f₀ : O.RayLift (RingHom.id ℂ) 0 τ₀}
    {H₀ : Correction O} (p₀ : End f₀ H₀ (Puiseux.q τ₀))
    (clear₀ : Clear f₀ H₀ r) (hz₀ : ‖Puiseux.q τ₀‖ ≤ r)
    (cap₀ : AlongCap (E₀) f₀ H₀ (Puiseux.q τ₀) x₀ a₀ (fun j => (A.A j).sq) ℓ.d)
    {C : Extension (E₀)} (face : w.S.A →+* J.A)
    (d : Source (L := L₀) (integral := composite_integral A₀ ports) C h₀ A₀
      (chosen full) n α)
    (steady : ∀ t a, a₀.point t (CuspLine.passive D hc ℓ.d a) = x₀ a)
    (log₀ : ∀ t, a₀.z t = rayLog τ₀ t / (ℓ.d.val : ℂ))
    (origin : d.o = p₀.origin)
    (mapD : d.map = π₀) (legs : d.leg = fun j => (A.A j).sq.openMap)
    (U : CuspLine.DiskLift ev D b χ Z δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (base slope : ∀ j, (O.t j).ι → R)
    (hb : ∀ j i, b ⟨j,some i⟩ = algebraMap R[X] J.A
      (Polynomial.C (base j i) + X * Polynomial.C (slope j i)))
    (hbase : ∀ j i, χ (base j i) = φ ((O.a j).b i))
    (hslope : ∀ j i, χ (slope j i) = φ ((O.a j).slope i))
    (axis : face (w.U.u 0) = algebraMap R[X] J.A X)
    (p : Fin w.U.g → R) (v : Spin)
    (pass : ∀ i : Fin w.U.g, face (w.U.u i.succ) = algebraMap R[X] J.A (Polynomial.C (p i)))
    (mark : ∀ i : Fin w.U.g, χ (p i) = σ (w.M.q (w.U.u i.succ)) +
      subPt w.s σ (w.palette v) (some i.succ))
    (hs : Real.exp (-ℓ.S true) ≤ δ) (ht : Real.exp (-ℓ.S false) ≤ min δ r) :
    d.PairedRays full face φ (χ.comp ev) := by
  refine ⟨A.A, r, τ₀, f₀, H₀, p₀, steady, log₀, origin, legs, ?_, clear₀, hz₀, cap₀, ?_⟩
  · intro j
    rw [mapD, legs]
    exact A.maps j
  intro x θ s τ angles f
  have h := angles.radii.1.trans_le hs
  obtain ⟨ht', hr⟩ := le_min_iff.mp (angles.radii.2.trans_le ht)
  obtain ⟨clear, cap, _⟩ := A.read U f h ht' hr fixed base slope hb hbase hslope
  have coord (t : unitInterval) (a : R[X]) :
      U.along s t (algebraMap R[X] J.A a) = eval₂ χ ((t : ℝ) * s) a :=
    U.coord _ ((Transit.radial_size s t).trans h) a
  refine ⟨U.along s, U.along_continuous h, U.clear h ht', _, U.along_zero s, ?_, ?_,
    clear, hr, cap⟩
  · intro t
    rw [axis, coord, eval₂_X]
  · intro t i
    rw [pass, coord, eval₂_C, mark, passive_eq w v (DiagramBounds.pair x θ)]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
