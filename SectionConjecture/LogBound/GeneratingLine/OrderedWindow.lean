import SectionConjecture.LogBound.SeedEstimates.AnchorDisks
import SectionConjecture.LogBound.GeneratingLine.OrderedAffine

/-!
# The common disk of the actual ordered pair

Trmark 155–174 and 187–220. The reference point of the ordered
chart and its horizontal coordinates supply one window before the
root order or frame level is known. The two original maps are
evaluated in this same chart at each displacement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedPair

open MarkedCharts Polynomial RootedSweep
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Metric

variable {n : Type} [Fintype n] [DecidableEq n] {F : SeedFamily n}
    (a₁ a₂ : Arc F.B) {L : IntermediateField ℚ ℂ}
    {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c v : Option F.ι ⊕ Option F.ι → L} {b : Option F.ι ⊕ Option F.ι → R}
    {s : Set E} {t : Set R} {P : Formula c v}
    (d : OrderedPair (p := p) (q := q) F.B σ hz w b s t P)

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)
local notation "x₀" => d.base.point.comp d.M.A.incl
local notation "Idx" => Option F.ι ⊕ Option F.ι

/-- Lift all affine coefficients before asking for a root or a chart
point. At each admissible evaluation the same two arrays give the
moved horizontal maps. -/
theorem sections (a m : ∀ j, ((O).t j).ι → E)
    (ha : ∀ j i, a j i ∈ s) (hm : ∀ j i, m j i ∈ s)
    (line : ∀ j i, b (side a₁ a₂ j (some i)) = p (C (a j i) + X * C (m j i)))
    (base : ∀ j i, z (a j i) = ((O).a j).b i)
    (slope : ∀ j i, z (m j i) = ((O).a j).slope i) :
    ∃ a' m' : ∀ j, ((O).t j).ι → d.M.A.R,
      (∀ j i, d.u (side a₁ a₂ j (some i)) =
        algebraMap d.M.A.R[X] d.M.D.R (C (a' j i) + X * C (m' j i))) ∧
      ∀ (φ : ℂ →+* ℂ) (χ : d.M.A.R →+* ℂ), φ.comp (x₀) = χ →
        (∀ j i, χ (a' j i) = φ (((O).a j).b i)) ∧
        (∀ j i, χ (m' j i) = φ (((O).a j).slope i)) := by
  obtain ⟨a', m', eq, ha', hm'⟩ :=
    d.affine_sections (fun j i => side a₁ a₂ j (some i)) a m ha hm line
  refine ⟨a', m', eq, ?_⟩
  rintro φ _ rfl
  exact ⟨fun j i => (d.read_affine (ha' j i) φ).trans (congrArg φ (base j i)),
    fun j i => (d.read_affine (hm' j i) φ).trans (congrArg φ (slope j i))⟩

include a₁ a₂ in
/-- The radii are fixed on the template before choosing either of the
two actual marked rays or the order of the root. -/
theorem window_all (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    letI : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
    ∃ (K : Set (Idx → ℂ)) (x : (Fin g → ℂ) → d.M.A.R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ x 0 = x₀ ∧
      (∀ a, ContinuousOn (fun z => x z a) (closedBall 0 ε)) ∧
      (∀ u ∈ closedBall 0 ε,
        (∀ i, x u (d.M.A.chart (MvPolynomial.X i)) = z (f (MvPolynomial.X i)) + u i) ∧
        ((x u).comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) = algebraMap d.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := d.hall) d.M.D.ev d.M.line d.u (x u) K δ)) ∧
      ∀ l₁ l₂ : Arc F.B, ∀ e,
        Nonempty (DiskArms (J := d.hall) l₁ l₂ d.legs d.zero d.M.D.ev K r δ e) := by
  let : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
  let : Algebra.Etale d.M.A.R[X] d.hall.A := d.M.D.etale
  obtain ⟨K, x, ε, δ, r, he, hδ, hr, ref, cont, read, arms⟩ :=
    anchor_disks_all (J := d.hall) (R := d.M.A.R) a₁ a₂ d.legs d.zero d.M.D.ev d.M.D.zero (x₀) rfl
      d.M.A.chart d.M.A.etale d.first d.second vl vr sl sr
  refine ⟨K, x, ε, δ, r, he, hδ, hr, ref, cont, fun u hu => ?_, arms⟩
  obtain ⟨coords, fixed, lift⟩ := read u hu
  refine ⟨fun i => ?_, fixed, lift⟩
  rw [coords, RingHom.comp_apply, d.M.A.coord]
  exact congrArg (· + u i) (RingHom.congr_fun d.base.lies (f (MvPolynomial.X i)))

/-- The ball is in the original étale coordinates. Its centre is
the prescribed arithmetic point of the chosen component. -/
theorem window (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    letI : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
    ∃ (K : Set (Idx → ℂ)) (x : (Fin g → ℂ) → d.M.A.R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ x 0 = x₀ ∧
      (∀ a, ContinuousOn (fun z => x z a) (closedBall 0 ε)) ∧
      (∀ u ∈ closedBall 0 ε,
        (∀ i, x u (d.M.A.chart (MvPolynomial.X i)) = z (f (MvPolynomial.X i)) + u i) ∧
        ((x u).comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) = algebraMap d.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := d.hall) d.M.D.ev d.M.line d.u (x u) K δ)) ∧
      ∀ e, Nonempty (DiskArms (J := d.hall) a₁ a₂ d.legs d.zero d.M.D.ev K r δ e) := by
  let : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
  obtain ⟨K, x, ε, δ, r, pos, hδ, hr, ref, cont, lifts, all⟩ :=
    window_all a₁ a₂ d vl vr sl sr
  exact ⟨K, x, ε, δ, r, pos, hδ, hr, ref, cont, lifts, all a₁ a₂⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedPair
