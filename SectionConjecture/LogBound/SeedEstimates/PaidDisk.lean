import SectionConjecture.LogBound.SeedEstimates.RootedReturn
import SectionConjecture.LogBound.SeedEstimates.ReturnCost
import SectionConjecture.LogBound.SeedEstimates.DiskArms

/-!
# Charge the issued return on its own lifted disk

Trmark 155–220 and trcal 87–102, 114–189. Fix the source on the
stationary path. Read the two legs of the moved path at the mark
in the chart of the actual foot, and charge the comparison there.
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
open scoped Alphabet

local instance paidDiskDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {F : SeedFamily I}
    {a₁ a₂ : Arc F.B} {m : ℕ} {good : F.Ready m}
    {L : IntermediateField ℚ ℂ} {c v : Option F.ι ⊕ Option F.ι → L}
    {Q : Formula c v} {J : Hall} {D : Cage J} {hF : L ≤ J.E}
    {b : Option F.ι ⊕ Option F.ι → J.A} {P₀ : Projections F.B D Q b hF}
    {hc : D.cusp} {R : Type} [CommRing R] [Algebra R[X] J.A] {ev : J.A →+* R}
    {Z : Set (Option F.ι ⊕ Option F.ι → ℂ)} {r δ : ℝ} {χ : R →+* ℂ}
    {φ : Move} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of (I × I), K⟩ ℓ σ} {letters : w.Letters}
    {α : letters.Program} {wet : w.Wet} {n : ℕ}
    {integral : ((F.V.toArithmeticSystem.pull P₀.left).tensor
      (F.V.toArithmeticSystem.pull P₀.right).dual).Integral}
    {levels : ∀ k : ℕ, Torsor D.W.A (GL (I × I) (ZMod (2 ^ k)))}
    (full : ∀ k, LevelTorsors.IsFrameTorsor integral.onAnchorZ k (levels k))
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P (I × I)} {loc : T → J.A →+* ℂ} {t : T}
    {k cost speed ε : ℝ} {fuel : ThermalData k} {temp : Therm}
    {W₀ : GridW fuel temp} {N : ℕ}

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)
local notation "V₀" => TensorPresentation.tensor (SeedFamily.Ready.side good a₁)
  (TensorPresentation.dual (SeedFamily.Ready.side good a₂))
local notation "L₀" => TensorBand.mk (FI.of (I × I)) K
local notation "E₀" => CuspLine.rooted D hc ℓ.d
local notation "π₀" => CuspLine.projection D hc ℓ.d

set_option maxHeartbeats 400000 in
/-- At each pair of angles the price and return use one tip in the
chosen chart, with its assigned frame. The shift and level were fixed
when nominating the source. -/
theorem Source.paid_disk (A : DiskArms a₁ a₂ P₀ hc ev Z r δ ℓ.d)
    {x₀ : J.A →+* ℂ} {u₀ : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ} {a₀ : Ray (E₀).A}
    (h₀ : (E₀).Runs a₀ x₀ u₀) (moved : φ.comp x₀ = χ.comp ev)
    {s₀ τ₀ : ℂ} {f₀ : (O).RayLift (RingHom.id ℂ) s₀ τ₀}
    {H₀ : Correction (O)} (p₀ : End f₀ H₀ (Puiseux.q τ₀))
    (clear₀ : Clear f₀ H₀ r) (hz₀ : ‖Puiseux.q τ₀‖ ≤ r)
    (cap₀ : AlongCap (E₀) f₀ H₀ (Puiseux.q τ₀) x₀ a₀ (fun j => (A.A j).sq) ℓ.d)
    {C : Extension (E₀)} (M : w.M.RoomLift w.U) (face : w.S.A →+* J.A)
    (d : Source (L := L₀) (integral := integral) C h₀ (V₀) (chosen full) n α)
    (origin : d.o = p₀.origin) (src : d.o.mark = across a₁ a₂ P₀.left P₀.right d.y₀)
    (mapD : d.map = π₀) (legs : d.leg = fun j => (A.A j).sq.openMap)
    (run : Source.OnCap hc full h₀ M face d φ (χ.comp ev))
    (U : CuspLine.DiskLift ev D b χ Z δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (base slope : ∀ j, ((O).t j).ι → R)
    (hb : ∀ j i, b (side a₁ a₂ j (some i)) = algebraMap R[X] J.A
      (Polynomial.C (base j i) + X * Polynomial.C (slope j i)))
    (hbase : ∀ j i, χ (base j i) = φ (((O).a j).b i))
    (hslope : ∀ j i, χ (slope j i) = φ (((O).a j).slope i))
    {x θ : Circle} {s τ : ℂ} (angles : Source.AtAngles ℓ x θ s τ)
    (f : (O).RayLift φ s τ) (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ)
    (hz : ‖Puiseux.q τ‖ ≤ r)
    (coords : ∀ i, U.along s 1 (face (w.U.u i)) =
      σ (w.M.q (w.U.u i)) + subPt w.s σ (w.palette (DiagramBounds.pair x θ)) (some i))
    (inside : ∀ v, Inside (w := w) M (displacement w (eval₂RingHom
      ((U.along s v).comp face) ((U.path hc ℓ.d hs hτ).ray.point v (E₀).t))))
    (conv : ∀ f, RunConv w.s σ (w.palette (DiagramBounds.pair x θ)) (M.marking f))
    (chart : Placement D P loc) (last : U.along s 1 = loc t) (G : ArchChart B)
    (pair : ∀ y, G.B y = (V₀).B)
    (flag : ∀ y, G.F y = (V₀).F (across a₁ a₂ P₀.left P₀.right (chart.mark y)))
    (grid : PairingBounds (L₀) (V₀).B W₀ speed ε N)
    (hk : 0 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (hc₁ : 1 ≤ cost) (rate : speed ≤ cost) (hr : Real.exp (-k / 4) ≤ r)
    (radius : ‖Puiseux.q τ‖ = Real.exp (-cost * k)) :
    ∃ p : Smooth (I × I), p.Regular ∧ p.B = (V₀).B ∧
      dist (recenter ((V₀).value f) W₀ K) (recenter p W₀ K) ≤ 4 * Real.exp (-k / 4) ∧
      ∀ F₁ : letters.Frames wet α x B t,
        F₁.fr = (fun y => ((chosen full).frame n (chart.mark y)).toRingHom.comp d.read) →
        letters.Return wet d.shift F₁ G θ p := by
  let := (E₀).connected
  let a := U.path hc ℓ.d hs hτ
  obtain ⟨clear, cap, ends⟩ := A.read U f hs hτ hz fixed base slope hb hbase hslope
  obtain ⟨y, foot, _, eq⟩ := placement_at_cap hc ℓ.d (U.along_continuous hs)
    (U.clear hs hτ) chart last
  obtain ⟨p, dst⟩ := ends (chart.mark y) eq
  obtain ⟨witness, eval⟩ := run x θ angles (U.along s) (U.along_continuous hs)
    (U.clear hs hτ) (U.along_zero s) coords inside conv
  have point : a.u.comp d.map = (D.W.loc (chart.mark y)).toRingHom := by
    rw [mapD]; exact eq
  have left : d.map.comp P₀.left.ψ = d.leg (.inl ()) := by
    rw [mapD, legs]; exact A.left
  have right : d.map.comp P₀.right.ψ = d.leg (.inr ()) := by
    rw [mapD, legs]; exact A.right
  have moved' : φ.comp x₀ = a.x := moved.trans (U.path_start hc ℓ.d hs hτ).symm
  obtain ⟨reg, paid, ret⟩ := d.paid_return (good := good) (a₁ := a₁) (a₂ := a₂)
    (K := K) (wet := wet) a.runs moved' p₀ p (fun j => (A.A j).sq) (chart.mark y)
    point origin src dst (congrFun legs) left right clear₀ hz₀ clear hz cap₀ cap
    angles G y witness eval foot (pair y) ((flag y).trans (congrArg (V₀).F dst.symm))
    grid hk small hc₁ rate hr radius
  exact ⟨_, reg, rfl, paid, fun F₁ ref => ret F₁ (congrFun ref y)⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
