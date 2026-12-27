import SectionConjecture.LogBound.SeedEstimates.CorrectedArm
import SectionConjecture.LogBound.SeedEstimates.ProjectedWalks

/-!
# The issued return from a single pair of projected walks

Trmark 155–174, 187–220 and 249–267. Project both endpoint markings
of the same walk. Use the common rooted cap at the source and at
the phase-dependent destination, before reducing to the band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid Groups
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open scoped Alphabet

section Marks
variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {x : R →+* ℂ} {u : W →+* ℂ} {a : Ray E.A}
    {O : VariationTuple} {φ : Move} {s τ : ℂ}
    {f : O.RayLift φ s τ} {H : Correction O} {z : ℂ} {r : ℝ}
    {sq : ∀ j, UnitSquare E (O.B j).edge} {order : ℕ+}

/-- Pick the actual mark at the end of the given cap. Clearance
supplies the ray, so no choice of a lift at the tip is needed. -/
def AlongCap.at_mark (h : E.Runs a x u) (clear : Clear f H r) (hz : ‖z‖ ≤ r)
    (cap : AlongCap E f H z x a sq order) (y : O.Mark)
    (tip : ∀ j, u.comp (sq j).openMap = O.loc y j) : End f H z where
  mark := y
  ray := clear.ray hz
  point_X := clear.ray_X hz
  root _ _ := rfl
  runs j := clear.runs hz j (y j) (by
    funext i
    have eq : ((u.comp (sq j).openMap).comp (O.B j).edge.loc) ((O.B j).X i) =
        point f H z j 1 i := by
      rw [RingHom.comp_assoc, (sq j).onOpen, ← RingHom.comp_assoc, ← h.finish]
      exact cap.coords j 1 i
    rw [tip, RingHom.comp_apply, show (O.B j).edge.loc ((O.B j).X i) =
      (O.B j).open.X i from (O.B j).loc_X i] at eq
    exact eq)

end Marks

local instance : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {x₀ x : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    {φ : Move} {s₀ τ₀ s τ : ℂ} {r₀ r : ℝ}
    {h₀ : E.Runs a₀ x₀ u₀} (h : E.Runs a x u) (base : φ.comp x₀ = x)
    {I : Type} [Fintype I] [DecidableEq I] {F : SeedFamily I}
    {a₁ a₂ : Arc F.B} {b : ℕ} {good : F.Ready b} {Z : Hall} {l m : Pass Z F.B.U}
    {K : Region}

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)

variable {integral : ((F.V.toArithmeticSystem.pull l).tensor
      (F.V.toArithmeticSystem.pull m).dual).Integral}
    {tower : ArithmeticSystem.TorsorFrame integral}
    {f₀ : ((F.limb a₁).join (F.limb a₂)).RayLift (RingHom.id ℂ) s₀ τ₀}
    {f : ((F.limb a₁).join (F.limb a₂)).RayLift φ s τ}
    {H₀ H : Correction ((F.limb a₁).join (F.limb a₂))}
    (p₀ : End f₀ H₀ (Puiseux.q τ₀)) (p : End f H (Puiseux.q τ))
    {C : Extension E} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire ⟨FI.of (I × I), K⟩ ℓ σ} {letters : w.Letters}
    {α : letters.Program} {n : ℕ}
    (d : Source (L := ⟨FI.of (I × I), K⟩) (integral := integral) C h₀
      ((good.side a₁).tensor (good.side a₂).dual) tower n α)
    (sq : ∀ j, UnitSquare E (((F.limb a₁).join (F.limb a₂)).B j).edge)
    (y : Z.Mark) (j : u.comp d.map = (Z.loc y).toRingHom)
    (origin : d.o = p₀.origin)
    (src : d.o.mark = across a₁ a₂ l m d.y₀) (dst : p.mark = across a₁ a₂ l m y)
    (legs : ∀ k, d.leg k = (sq k).openMap)
    (left : d.map.comp l.ψ = d.leg (.inl ())) (right : d.map.comp m.ψ = d.leg (.inr ()))
    (clear₀ : Clear f₀ H₀ r₀) (hz₀ : ‖Puiseux.q τ₀‖ ≤ r₀)
    (clear : Clear f H r) (hz : ‖Puiseux.q τ‖ ≤ r)
    (cap₀ : AlongCap E f₀ H₀ (Puiseux.q τ₀) x₀ a₀ sq ℓ.d)
    (cap : AlongCap E f H (Puiseux.q τ) x a sq ℓ.d)

omit [Current] in
/-- The two maps on coordinates determine the point under the
chosen lift. The marking is taken from the two passes themselves. -/
theorem across_loc (map : Z.A →+* W) (j : u.comp map = (Z.loc y).toRingHom)
    (left : map.comp l.ψ = (sq (.inl ())).openMap)
    (right : map.comp m.ψ = (sq (.inr ())).openMap) :
    ∀ k, u.comp (sq k).openMap = (O).loc (across a₁ a₂ l m y) k := by
  rintro (k|k) <;> cases k
  · rw [← left]
    change (u.comp map).comp l.ψ = (F.B.U.loc (l.lift y)).toRingHom
    rw [j, l.loc_lift]
    rfl
  · rw [← right]
    change (u.comp map).comp m.ψ = (F.B.U.loc (m.lift y)).toRingHom
    rw [j, m.loc_lift]
    rfl

include origin src dst legs left right clear₀ hz₀ clear hz cap₀ cap in
/-- Both projections in the frame comparison, at the actual marks
of the two pullbacks and with the same input path. -/
theorem Source.projects_of_walks :
    ∃ finish : ∀ k, u.comp (d.leg k) = (O).loc p.mark k, d.Projects p y h base j finish := by
  have finish (k) : u.comp (d.leg k) = (O).loc p.mark k := by
    rw [legs]
    exact cap.finish p h k
  refine ⟨finish, projected_walks d.map d.y₀ y d.i j good a₁ a₂ l m integral
    d.o.mark p.mark src dst d.leg left right d.start finish, ?_⟩
  intro k
  have aux (o : Origin (O)) (ho : o = p₀.origin) (start : u₀.comp (d.leg k) = (O).loc o.mark k) :
      send (d.leg k) start (finish k) (E.up h₀ h (via φ base)) =
        ((O).B k).edge.up (o.runs k) (p.runs k) (via φ (f k).via) := by
    subst o
    refine (send_congr (legs k) _ _ (cap₀.finish p₀ h₀ k) (cap.finish p h k) _).trans ?_
    exact AlongCap.send p h clear hz p₀ h₀ clear₀ hz₀ cap₀ cap base k
  exact aux d.o origin (d.start k)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
