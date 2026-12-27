import SectionConjecture.LogBound.CurveAnchor.SeparatedFibre
import SectionConjecture.LogBound.CurveAnchor.VerticalLine

/-!
# The two Legendre maps over a unit on a smooth base

The time coordinate is w. The maps are cw and cyw / (1 + (y-1)w).
Invert their denominators and the factors excluding ±1 before removing
the zero section. This keeps the formulae valid along every marked ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreTest

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients LegendreFamily Transport
open LegendreBlock

variable {S : Hall}

/-- Equations and unit conditions on the bank of the Kummer test. -/
def Maps (y : S.Aˣ) (c : S.E) (b : CurveInduction S)
    (f₁ f₂ : Pass b.star.U.H (line S.E).H) : Prop :=
  let w := b.t
  let u := b.x.ψ y
  let d := 1 + (u - 1) * w
  let v := algebraMap S.E b.Y.A c * w
  let h := b.star.loc.ψ
  IsUnit d ∧ IsUnit (v^2-1) ∧ IsUnit ((v*u)^2-d^2) ∧
    f₁.ψ ((line S.E).X ()) = h v ∧
    f₂.ψ ((line S.E).X ()) * h d = h (v*u)

def cut {R : Type} [CommRing R] (c u w : R) :=
  let d := 1 + (u-1)*w
  let v := c*w
  d * (v^2-1) * ((v*u)^2-d^2)

theorem map_cut {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (c u w : R) :
    f (cut c u w) = cut (f c) (f u) (f w) := by simp [cut]

theorem cut_iff {E : IntermediateField ℚ ℂ} {c : E} {u w : ℂ} (hu : u ≠ 0) :
    cut (c : ℂ) u w ≠ 0 ↔ splice (fun _ => u) w ∈ (chart c).good := by
  simp [cut, good_chart, splice, hu, sub_ne_zero, mul_right_comm, and_assoc]

variable {c : S.E} (y : S.Aˣ) (b : CurveInduction S)

/-- The coordinates defining the map from the punctured open. -/
def coords (y : S.Aˣ) (b : CurveInduction S) : Option Unit → b.star.U.A :=
  splice (fun _ => b.star.loc.ψ (b.x.ψ y)) (b.star.loc.ψ b.t)

theorem coordinates (hc : IsUnit (cut (algebraMap S.E b.Y.A c) (b.x.ψ y) b.t)) :
    ∃ p : Pass b.star.U.H (chart c).U, ∀ i, p.ψ ((chart c).open.X i) = coords y b i := by
  let P := (chart c).open
  have ok (s : b.star.U.Pt) : s ∘ coords y b ∈ P.good := by
    let r := (b.star.loc.pt s).toRingHom
    have hu := ((y.isUnit.map b.x.ψ).map r).ne_zero
    have h := (hc.map r).ne_zero
    rw [map_cut, show r (algebraMap S.E b.Y.A c) = (c : ℂ) from (b.star.loc.pt s).commutes c] at h
    refine ((chart c).good_open _).mpr ⟨?_, (b.star.inlet.unit.map s.toRingHom).ne_zero⟩
    have he : s ∘ coords y b = splice (fun _ => r (b.x.ψ y)) (r b.t) := by
      funext i
      cases i <;> rfl
    rw [he]
    exact (cut_iff hu).mp h
  let f := P.liftHom b.star.U.H le_rfl (coords y b) ((P.defined_iff ..).mpr ok)
  obtain ⟨p,hp⟩ := f.exists_pass
  refine ⟨p, fun i => ?_⟩
  rw [hp]
  exact P.liftHom_X ..

theorem maps_of_coordinates (a : Pair c) (p : Pass b.star.U.H (chart c).U)
    (hp : ∀ i, p.ψ ((chart c).open.X i) = coords y b i)
    (hc : IsUnit (cut (algebraMap S.E b.Y.A c) (b.x.ψ y) b.t)) :
    Maps y c b (a.x₁.comp p) (a.x₂.comp p) := by
  have he (i) : p.ψ ((chart c).loc.ψ ((chart c).X i)) = coords y b i := by
    rw [(chart c).loc_X]
    exact hp i
  simp only [cut, IsUnit.mul_iff] at hc
  refine ⟨hc.1.1, hc.1.2, hc.2, ?_, ?_⟩
  · rw [Pass.comp_toHom, a.first, Hom.comp_ψ, RingHom.comp_apply, Chart.map_X]
    simp only [Chart.parameter, Chart.top, Chart.multiplier, Chart.denom, Bool.false_eq_true,
      ite_false, sub_self, zero_mul, add_zero, Ring.inverse_one, mul_one, map_mul,
      he, coords, splice]
    rw [Hom.comm, Hom.comm, Hom.comm]
    rfl
  · rw [Pass.comp_toHom, a.second, Hom.comp_ψ, RingHom.comp_apply, Chart.map_X]
    have e : p.ψ ((chart c).loc.ψ (Chart.denom c true)) =
        b.star.loc.ψ (1+(b.x.ψ y-1)*b.t) := by
      simp [Chart.denom, Chart.multiplier, he, coords, splice]
    rw [← e, ← map_mul, ← map_mul, Chart.parameter, mul_assoc,
      Ring.inverse_mul_cancel _ (Chart.denom_unit c true), mul_one, Chart.top]
    simp only [Chart.multiplier, ite_true, map_mul, he, coords, splice]
    rw [Hom.comm, Hom.comm, Hom.comm, mul_right_comm]
    rfl

/-- The cut on the full parameter line. -/
def avoid (y : S.Aˣ) (c : S.E) : (plane S).A :=
  cut (algebraMap S.E (plane S).A c) ((axis S).baseHom.ψ y) (axis S).w

lemma avoid_zero (c : S.E) : IsUnit ((axis S).originHom.ψ (avoid y c)) := by
  rw [avoid, map_cut, Cage.originHom_w]
  simp [axis, cut]

lemma avoid_at (c : S.E) (s : (plane S).Pt) :
    s (avoid y c) =
      cut (c : ℂ) ((axis S).baseHom.pt s y) (s (axis S).w) := by
  let t : Sol (algebraMap S.E ℂ) (axis S).B := s
  change t.toRingHom (avoid y c) = _
  rw [avoid, map_cut, show t.toRingHom (algebraMap S.E (plane S).A c) = _ from t.commutes c]
  rfl

lemma avoid_chart (j : Hom b.Y.H (plane S).H) (hx : b.x = (axis S).baseHom.comp j)
    (ht : b.t = j.ψ (axis S).w) (hu : IsUnit (j.ψ (avoid y c))) :
    IsUnit (cut (algebraMap S.E b.Y.A c) (b.x.ψ y) b.t) := by
  rw [avoid, map_cut, j.comm] at hu
  rw [hx, ht]
  exact hu

/-- Construct the curve with both passes and a rich weight-zero Hom.
Only a single point with separated values is needed. -/
theorem on_chart {ι : Type} [Finite ι] {θ : ι → S.A} (hθ : Charted S.E θ)
    (a : Pair c) (s : S.Pt)
    (disj : Disjoint (punctures (c : ℂ)⁻¹ (s y)) (punctures (c : ℂ)⁻¹ 1)) :
    ∃ (B : CurveInduction S) (f₁ f₂ : Pass B.star.U.H (line S.E).H),
      Maps y c B f₁ f₂ ∧
      FlagGeneration.CurveDetection.Rich (hom a.model.L f₁ f₂).toArithmeticSystem := by
  have hy : s y ≠ 0 := (y.isUnit.map s.toRingHom).ne_zero
  obtain ⟨B,j,hx,ht,hu,hl⟩ := vertical hθ (avoid y c) (avoid_zero y c)
  have ok := avoid_chart y B j hx ht hu
  obtain ⟨p,hp⟩ := coordinates y B ok
  let T := ↥(Pair.domain c (s y))ᶜ
  let w : T → ℂ := fun r => (c : ℂ)⁻¹ / r.val
  have good (r : T) :
      splice (fun _ => s y) (w r) ∈ (chart c).good ∧ w r ≠ 0 :=
    ((chart c).good_open _).mp (Pair.legal a.nz hy r.property)
  have wc : Continuous w := continuous_const.div continuous_subtype_val fun r =>
    by simpa only [inverseCoord_one] using (outside.mp
      (show r.val ∉ punctures (c : ℂ)⁻¹ 1 from fun h => r.property (.inr h))).1
  let v : T → (plane S).Pt := fun r => (axis S).pt s (w r) (by simp [axis])
  have vc : Continuous v := (axis S).continuous_pt (x := fun _ => s) continuous_const wc
  have vx (r : T) : (axis S).baseHom.pt (v r) = s := (axis S).ptBase ..
  have vw (r : T) : v r (axis S).w = w r := (axis S).ptW ..
  obtain ⟨l,hl⟩ := hl T ⟨v,vc⟩ (fun r => by
    change v r (avoid y c) ≠ 0
    rw [avoid_at, vx, vw]
    exact (cut_iff hy).mpr (good r).1) (fun r => (vw r).symm ▸ (good r).2)
  refine ⟨B,_,_,maps_of_coordinates y B a p hp ok,rich_of_fibre a p hy disj l ?_⟩
  intro r
  apply (chart c).open.injective_coord
  change _ = (chart c).open.coord ((chart c).open.point _ (Pair.legal a.nz hy r.property))
  rw [Plain.coord_point]
  funext i
  change l r (p.ψ ((chart c).open.X i)) = _
  rw [hp]
  cases i with
  | none =>
    change B.star.loc.pt (l r) B.t = w r
    refine (congrArg (fun z => B.star.loc.pt (l r) z) ht).trans ?_
    exact (congrArg (fun x : (plane S).Pt => x (axis S).w) (hl r)).trans (vw r)
  | some i =>
    change B.x.pt (B.star.loc.pt (l r)) y = s y
    rw [hx]
    exact congrArg (fun x : S.Pt => x y) ((congrArg (axis S).baseHom.pt (hl r)).trans (vx r))

/-- A nontrivial unit supplies a separated fibre and thus all the
algebraic data of the Kummer anchor on a charted base. -/
theorem algebraic_data {ι : Type} [Finite ι] {θ : ι → S.A} (hθ : Charted S.E θ)
    (hy : y ≠ 1) :
    ∃ (c : S.E) (B : CurveInduction S) (f₁ f₂ : Pass B.star.U.H (line S.E).H)
      (m : Model S.E), c ≠ 0 ∧ c ^ 2 ≠ 1 ∧ Maps y c B f₁ f₂ ∧
      (hom m.L f₁ f₂).Good ∧ (hom m.L f₁ f₂).w = 0 ∧
      FlagGeneration.CurveDetection.Rich (hom m.L f₁ f₂).toArithmeticSystem := by
  obtain ⟨s,hs⟩ : ∃ s : S.Pt, s y ≠ 1 := by
    by_contra! h
    apply hy
    exact Units.ext (ext_hall S fun s => (h s).trans (map_one _).symm)
  obtain ⟨c,hc,reg,disj⟩ := choose_scale S.E (y.isUnit.map s.toRingHom).ne_zero hs
  obtain ⟨a⟩ := pair_exists hc
  obtain ⟨B,f₁,f₂,maps,rich⟩ := on_chart y hθ a s disj
  exact ⟨c,B,f₁,f₂,a.model,hc,reg,maps,hom_good _ _ _ a.model.ok,hom_weight ..,rich⟩

end SectionConjecture.LogBound.LegendreTest
