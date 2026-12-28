import SectionConjecture.LogBound.SeedEstimates.CompositeSystem
import SectionConjecture.LogBound.SeedEstimates.WalkReturn
import SectionConjecture.LogBound.SeedEstimates.PaidPage

/-!
# Returning in the arithmetic frame of a tuple

Trmark 155–220, 249–267 and trcal 87–102, 114–189. Each pass projects
the same walk to its assigned arm. The resulting tensor presentation
has one integral transport, one full level and one comparison cost.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid Groups
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice HodgeState
open scoped Alphabet

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]
    {Z : Hall} {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {x₀ x : R →+* ℂ} {u₀ u : W →+* ℂ} {q₀ q : Ray E.A}
    {φ : Move} {s₀ τ₀ s τ : ℂ} {r₀ r : ℝ}
    {f₀ : O.RayLift (RingHom.id ℂ) s₀ τ₀} {f : O.RayLift φ s τ}
    {H₀ H : Correction O}

/-- The point under each projected mark is read from the corresponding
leg of the rooted line. -/
theorem tuple_loc (a : ∀ k, Pass Z (O.U k)) (map : Z.A →+* W) (y : Z.Mark)
    (j : u.comp map = (Z.loc y).toRingHom) (leg : ∀ k, (O.U k).A →+* W)
    (maps : ∀ k, map.comp (a k).ψ = leg k) :
    ∀ k, u.comp (leg k) = O.loc (projected O a y) k := by
  intro k
  rw [← maps]
  change (u.comp map).comp (a k).ψ = ((O.U k).loc ((a k).lift y)).toRingHom
  rw [j, (a k).loc_lift]
  rfl

/-- Choose the actual endpoint marks of all passes simultaneously. -/
theorem AlongCap.at_projected {z : ℂ} {sq : ∀ k, UnitSquare E (O.B k).edge}
    {order : ℕ+} (h : E.Runs q x u) (clear : Clear f H r) (hz : ‖z‖ ≤ r)
    (cap : AlongCap E f H z x q sq order) (a : ∀ k, Pass Z (O.U k))
    (map : Z.A →+* W) (y : Z.Mark) (j : u.comp map = (Z.loc y).toRingHom)
    (maps : ∀ k, map.comp (a k).ψ = (sq k).openMap) :
    ∃ p : End f H z, p.mark = projected O a y :=
  ⟨cap.at_mark h clear hz _ (tuple_loc a map y j (fun k => (sq k).openMap) maps), rfl⟩

/-- Project one walk with both endpoint markings prescribed. -/
theorem tuple_walks (map : Z.A →+* W) (s t : Z.Mark)
    (i : u₀.comp map = (Z.loc s).toRingHom) (j : u.comp map = (Z.loc t).toRingHom)
    (V : TensorPresentation O I) (a : ∀ k, Pass Z (O.U k)) (x y : O.Mark)
    (hx : x = projected O a s) (hy : y = projected O a t)
    (leg : ∀ k, (O.U k).A →+* W) (maps : ∀ k, map.comp (a k).ψ = leg k)
    (start : ∀ k, u₀.comp (leg k) = O.loc x k)
    (finish : ∀ k, u.comp (leg k) = O.loc y k) (r : Tangent.Route u₀ u) :
    (composite_integral V a).trZ s t (send map i j r) =
      V.tr (x := x) (y := y) (fun k => send (leg k) (start k) (finish k) r) := by
  subst x y
  refine (composite_proj V a s t (send map i j r)).trans ?_
  apply congrArg V.tr
  funext k
  exact send_lift map s t i j (a k) (leg k) (maps k) (start k) (finish k) r

local instance tupleReturnDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {h₀ : E.Runs q₀ x₀ u₀} (h : E.Runs q x u) (base : φ.comp x₀ = x)
    {V : TensorPresentation O I} {a : ∀ k, Pass Z (O.U k)} {K : Region}
    {tower : ArithmeticSystem.TorsorFrame (composite_integral V a)}
    (p₀ : End f₀ H₀ (Puiseux.q τ₀)) (p : End f H (Puiseux.q τ))
    {C : Extension E} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {letters : w.Letters}
    {α : letters.Program} {n : ℕ}
    (d : Source (L := ⟨FI.of I, K⟩) (integral := composite_integral V a) C h₀ V tower n α)
    (sq : ∀ k, UnitSquare E (O.B k).edge)
    (y : Z.Mark) (j : u.comp d.map = (Z.loc y).toRingHom)
    (origin : d.o = p₀.origin)
    (src : d.o.mark = projected O a d.y₀) (dst : p.mark = projected O a y)
    (legs : ∀ k, d.leg k = (sq k).openMap)
    (maps : ∀ k, d.map.comp (a k).ψ = d.leg k)
    (clear₀ : Clear f₀ H₀ r₀) (hz₀ : ‖Puiseux.q τ₀‖ ≤ r₀)
    (clear : Clear f H r) (hz : ‖Puiseux.q τ‖ ≤ r)
    (cap₀ : AlongCap E f₀ H₀ (Puiseux.q τ₀) x₀ q₀ sq ℓ.d)
    (cap : AlongCap E f H (Puiseux.q τ) x q sq ℓ.d)

include origin src dst legs maps clear₀ hz₀ clear hz cap₀ cap in
/-- The projected arithmetic transport and the corrected rays agree on
every leg of the same rooted cap. -/
theorem Source.tuple_projects :
    ∃ finish : ∀ k, u.comp (d.leg k) = O.loc p.mark k, d.Projects p y h base j finish := by
  have finish (k) : u.comp (d.leg k) = O.loc p.mark k := by
    rw [legs]
    exact cap.finish p h k
  refine ⟨finish, tuple_walks d.map d.y₀ y d.i j V a d.o.mark p.mark src dst d.leg maps
    d.start finish, ?_⟩
  intro k
  have aux (o : Origin O) (ho : o = p₀.origin) (start : u₀.comp (d.leg k) = O.loc o.mark k) :
      send (d.leg k) start (finish k) (E.up h₀ h (via φ base)) =
        (O.B k).edge.up (o.runs k) (p.runs k) (via φ (f k).via) := by
    subst o
    refine (send_congr (legs k) _ _ (cap₀.finish p₀ h₀ k) (cap.finish p h k) _).trans ?_
    exact AlongCap.send p h clear hz p₀ h₀ clear₀ hz₀ cap₀ cap base k
  exact aux d.o origin (d.start k)

local notation "L₀" => TensorBand.mk (FI.of I) K

variable [ConnectedSpace (PrimeSpectrum E.A)] {k c speed δ : ℝ}
    {fuel : ThermalData k} {temp : Therm}
    {W₀ : GridW fuel temp} {N : ℕ}
    {wet : w.Wet} {z θ : Circle} (angles : Source.AtAngles ℓ z θ s τ)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P I} {t : T} (D : ArchChart B) (mark : P.Y)

include origin src dst legs maps clear₀ hz₀ clear hz cap₀ cap j base angles in
/-- The comparison cost and the issued return use the same marked tip
and the same full frame, with the shift fixed before either angle. -/
theorem Source.tuple_return (moved : Sol u C.K) (ev : d.Evaluates h z θ moved φ)
    (loc : P.base mark = t) (pair : D.B mark = V.B) (flag : D.F mark = V.F p.mark)
    (grid : PairingBounds (L₀) V.B W₀ speed δ N)
    (hk : 0 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (hc : 1 ≤ c) (rate : speed ≤ c) (hr : Real.exp (-k / 4) ≤ r)
    (radius : ‖Puiseux.q τ‖ = Real.exp (-c * k)) :
    (p.paid (L := (L₀)) V).Regular ∧
    dist (recenter (V.value f) W₀ K) (recenter (p.paid (L := (L₀)) V) W₀ K) ≤
      4 * Real.exp (-k / 4) ∧
    ∀ F₁ : letters.Frames wet α z B t,
      F₁.fr mark = (tower.frame n y).toRingHom.comp d.read →
      letters.Return wet d.shift F₁ D θ (p.paid (L := (L₀)) V) := by
  obtain ⟨finish, proj⟩ := d.tuple_projects (V := V) (a := a) (K := K)
    h base p₀ p sq y j origin src dst legs maps clear₀ hz₀ clear hz cap₀ cap
  refine ⟨⟨V.positive p.mark, V.tr p.route, rfl⟩, ?_, ?_⟩
  · exact End.recenter_cost (L := (L₀)) (f := f) V grid clear hk small hc rate hr radius p
  · intro F₁ frame
    exact d.returns (wet := wet) z θ angles p h base y j finish moved proj ev
      F₁ D mark loc frame pair flag

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
