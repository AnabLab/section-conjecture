import SectionConjecture.LogBound.Variation.Estimate
import SectionConjecture.LogBound.RetainedTests.Fields
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntegerWire
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs

/-!
# The actual field on a common digit band

[A, Theorem G.12 and Lemma H.9], Appendix A and erratum
A-1, step 1. Apply the integral wire identity of the pinned
HodgeBounds/IntegerWire to the contragredient representation.
-/

namespace SectionConjecture.LogBound.Variation

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec Schanuel Schanuel.MovingFlags Schanuel.CAT LimitStates
open SurfaceMetric MumfordTate.Spec MumfordTate.H.VHS
open Filter Topology
open scoped UpperHalfPlane

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {P : PairGauge}
  {K : LogScale B.U} {N : ℕ} {W : Square B t} {T : Filter α}

open RetainedTests.Hole Matrix Schanuel.Circuit TopologicalSpace
open scoped Alphabet
local instance : PeriodBounds.StateSpace.IntegerLaw := PeriodBounds.StateSpace.IntegerLaw.holds
local instance : PeriodBounds.StateSpace.ContragredientLaw :=
  PeriodBounds.StateSpace.ContragredientLaw.holds

/-- A pure variation on an affine hyperbolic surface. The
monodromy acts on the actual integral lattice, with no
extra generation hypothesis. -/
structure Pure (N d : ℕ) where
  U : Opens ℂ
  p : ℍ → U
  fleet : Fleet .hyp p
  g : ConformalMetric U
  fits : Fits .hyp p g
  I : Type
  [dec : DecidableEq I]
  [finite : Fintype I]
  rank : Fintype.card I ≤ d
  ρ : deck p →* GL I ℤ
  Q : Pairing I
  F : ℂ → Filtration I
  family : PeriodFamily (fun γ => (ρ γ).val) Q F
  weight : ℤ
  grid : ∀ z : ℍ, ∀ i, Occurs (F z) i → Grid.In N (i, weight - i)

attribute [local instance] Pure.dec Pure.finite
variable {d : ℕ} (s : Pure N d) (J : Region)

/-- A finite cover trivializing this specific band action. -/
structure Cover (s : Pure N d) (J : Region) where
  r : SurfaceMetric.Roof s.p
  τ : deck r.b → Equiv.Perm (s.I × Bool → Word J)
  agree : ∀ γ, τ (r.ψ γ) = DigitWindows.ccontra (Word J) (s.ρ γ)

/-- Such a cover exists before selecting either vertex. -/
theorem cover : Nonempty (Cover s J) := by
  let _ : Hull := Hull.holds
  let _ : Billing := Billing.holds
  obtain ⟨r, τ, he⟩ := Billing.roof (Hull.model_reg s.fleet.toModel) s.fleet.hol
    s.fleet.cap ((DigitWindows.ccontra (Word J)).comp s.ρ)
  exact ⟨⟨r, τ, he⟩⟩

variable {s J} (r : Cover s J)

/-- On the cover, monodromy on the band is still additive.
This is the condition needed for recentering in H.9. -/
theorem Cover.additive (γ : deck r.r.b) (x y : s.I × Bool → Word J) :
    r.τ γ (x + y) = r.τ γ x + r.τ γ y := by
  obtain ⟨γ, rfl⟩ := r.r.ψ_surj γ
  rw [r.agree]
  exact map_add (DigitWindows.ccontraAdd (Word J) (s.ρ γ)) x y

variable (s) (W : Square B t) (i : α)

/-- The state field from the pure Hodge line in this grid. -/
def Pure.state (z : ℍ) :=
  Vec.field s.Q (Vec.line W i s.weight) s.F z

variable {W i} {L e : ℝ}

/-- Apply G.12 to this specific variation, before choosing
a common band, cover or pair of vertices. -/
theorem Pure.estimate (h : FieldBudget N W d i L e) :
    Vec.Bill s.g (fun γ => (s.ρ γ).val) (s.state W i) L e :=
  (h s.I s.rank _ _ _ s.fleet s.fits _ _ _ s.family s.weight s.grid).1

variable [(B.arena i).FlagInterpolation] [(B.arena i).Fold] [(B.arena i).Spry]
  {s : Pure N d} {J : Region} (r : Cover s J)

/-- The actual restricted field gives an equivariant edge
for the two-hole estimate, using exactly the given cover. -/
def Cover.edge (h : FieldBudget N W d i L e) (x y : ℍ) : RetainedTests.Hole.Edge where
  U := s.U
  p := s.p
  fleet := s.fleet
  A := B.arena i
  X := s.I × Bool → Word J
  ρ := (DigitWindows.ccontra (Word J)).comp s.ρ
  f z := (s.state W i z).restrict (J.all _)
  equivariant γ z := by
    rw [(s.estimate h).equivariant]
    exact PeriodBounds.StateSpace.restrict_wire_int _ (s.ρ γ) J
  x := x
  y := y
  cover := r.r
  τ := r.τ
  agree := r.agree
  area := s.g.area.real Set.univ

/-- Only area and separation remain on the chosen chart.
Both analytic estimates are those for this very band. -/
theorem Cover.bounds (h : FieldBudget N W d i L e)
    {a C k ε : ℝ} {x y : ℍ} (hd : Straits s.U (s.p x) (s.p y) C k)
    (ha : s.g.area.real Set.univ ≤ a)
    (hL : L ≤ Real.exp (C * k)) (he : e ≤ ε * (Real.log k / k)) :
    (r.edge h x y).Bounds C k a ε := by
  have hJ := (s.estimate h).finite J
  exact ⟨hd, hJ.1.weaken (Real.toNNReal_mono hL), ha,
    hJ.2.trans (mul_le_mul_of_nonneg_right he (MeasureTheory.measureReal_nonneg))⟩

/-- Transport both endpoint states using one common gauge.
The cover action in the recorded values is the original
action on labels. -/
def Cover.recentered (h : FieldBudget N W d i L e) (x y : ℍ)
    (G : Glow (B.arena i)) (hc : G.ShiftCharges) (t₀ T : ℝ)
    (hx : Arena.Caps 0 T ((B.arena i).shift ((s.state W i x).restrict (J.all _)) t₀))
    (hy : Arena.Caps 0 T ((B.arena i).shift ((s.state W i y).restrict (J.all _)) t₀)) :
    Values (r.edge h x y) :=
  (r.edge h x y).recentered G hc r.additive t₀ T hx hy

end
end SectionConjecture.LogBound.Variation
