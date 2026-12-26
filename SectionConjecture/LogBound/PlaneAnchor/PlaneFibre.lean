import SectionConjecture.LogBound.PlaneAnchor.PlaneMap

/-!
# The cartesian square of punctured plane charts on complex points

Changing the base changes only the coefficients. Time and the free coordinates
lift unchanged, so even a family of points lifts continuously without making
local choices of sheets.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi MvPolynomial

/-- Continuity on the original ring implies continuity on its localization,
since each element has a fixed denominator that is nonzero at every point. -/
lemma continuous_of_away {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (s : R) [IsLocalization.Away s A] {T : Type*} [TopologicalSpace T]
    (v : T → A →+* ℂ) (h : ∀ r, Continuous fun t => v t (algebraMap R A r)) (a : A) :
    Continuous fun t => v t a := by
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj s a
  have hn (t : T) : v t (algebraMap R A s) ^ n ≠ 0 :=
    pow_ne_zero _ (((IsLocalization.Away.algebraMap_isUnit (S := A) s).map (v t)).ne_zero)
  have he (t : T) : v t a = v t (algebraMap R A r) / v t (algebraMap R A s) ^ n := by
    rw [eq_div_iff (hn t), ← map_pow, ← map_mul, hr]
  simp only [he]
  exact (h r).div ((h s).pow n) hn

variable {E K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] [FiniteDimensional ℚ K]
    {ι τ : Type} {S : AffineChart E} {B : AffineChart K} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F) (f : Hom B.H S.H)
    (P' : PlaneChart B (f.ψ ∘ z) (MvPolynomial.map f.ψ F))

/-- Projection to the base on the punctured chart. -/
def PlaneChart.base : Hom P.star.U.H S.H := P.x.comp P.star.loc

/-- Evaluation of the product coordinates at a point of the open. -/
def PlaneChart.coords (x : P.star.U.H.Pt) : MvPolynomial (Option τ) S.A →+* ℂ :=
  x.toRingHom.comp (P.star.loc.ψ.comp P.p.toRingHom)

lemma PlaneChart.coords_C (x : P.star.U.H.Pt) (a : S.A) :
    P.coords x (C a) = P.base.pt x a := by
  change x (P.star.loc.ψ (P.p (C a))) = x (P.star.loc.ψ (P.x.ψ a))
  rw [P.coeff]

lemma PlaneChart.coords_inj : Function.Injective P.coords := by
  intro x y h
  apply P.star.inj
  let := P.p.toRingHom.toAlgebra
  have := P.away
  suffices (P.star.loc.pt x).toRingHom = (P.star.loc.pt y).toRingHom from
    Sol.ext (RingHom.congr_fun this)
  apply IsLocalization.ringHom_ext (Submonoid.powers F)
  exact h

lemma PlaneChart.coords_continuous {T : Type*} [TopologicalSpace T] (y : T → P.star.U.H.Pt)
    (h : ∀ p, Continuous fun t => P.coords (y t) p) : Continuous y := by
  let := P.star.loc.ψ.toAlgebra
  have := P.star.inlet.away
  apply (Sol.continuous_iff y).mpr
  refine continuous_of_away (P.p (X none)) (fun t => (y t).toRingHom) ?_
  let := P.p.toRingHom.toAlgebra
  have := P.away
  exact continuous_of_away F (fun t => (P.star.loc.pt (y t)).toRingHom) h

private lemma exists_coords (g : MvPolynomial (Option τ) S.A →+* ℂ)
    (hc : ∀ r : E, g (C (algebraMap E S.A r)) = algebraMap E ℂ r)
    (hF : IsUnit (g F)) (ht : IsUnit (g (X none))) :
    ∃ x, P.coords x = g := by
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let q : P.Y.A →+* ℂ := IsLocalization.Away.lift F hF
  have hq (p) : q (P.p p) = g p := IsLocalization.Away.lift_eq F hF p
  have comm (r : E) : q (algebraMap E P.Y.A r) = algebraMap E ℂ r := by
    rw [← P.p.commutes, hq, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact hc r
  let y : P.Y.H.Pt := ⟨q, comm⟩
  have hy : y ∈ Set.range P.star.loc.pt := by
    rw [P.star.range_pt]
    change q (P.p (X none)) ≠ 0
    rw [hq]
    exact ht.ne_zero
  obtain ⟨k, hk⟩ := hy
  exact ⟨k, RingHom.ext fun p => (congrArg (fun a : P.Y.H.Pt => a (P.p p)) hk).trans (hq p)⟩

lemma planeStarMap_coords (x : P'.star.U.H.Pt) (p : MvPolynomial (Option τ) S.A) :
    P.coords ((planeStarMap P f P').pt x) p = P'.coords x (MvPolynomial.map f.ψ p) :=
  congrArg x (planeStarMap_p P f P' p)

lemma planeStarMap_base (x : P'.star.U.H.Pt) :
    P.base.pt ((planeStarMap P f P').pt x) = f.pt (P'.base.pt x) := by
  refine Sol.ext fun a => ?_
  rw [← PlaneChart.coords_C, planeStarMap_coords, map_C, PlaneChart.coords_C]
  rfl

lemma planeStarMap_ext {x y : P'.star.U.H.Pt}
    (h : (planeStarMap P f P').pt x = (planeStarMap P f P').pt y)
    (hb : P'.base.pt x = P'.base.pt y) : x = y := by
  apply P'.coords_inj
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [PlaneChart.coords_C, PlaneChart.coords_C, hb]
  · have e := congrArg (fun w => P.coords w (X i)) h
    simpa only [planeStarMap_coords, map_X] using e

/-- Compatible continuous points of the two sides have a continuous common lift. -/
theorem plane_fibre {T : Type*} [TopologicalSpace T] (u : T → B.H.Pt)
    (x : T → P.star.U.H.Pt) (hu : Continuous u) (hx : Continuous x)
    (hb : ∀ t, f.pt (u t) = P.base.pt (x t)) :
    ∃ y : T → P'.star.U.H.Pt, Continuous y ∧
      (∀ t, P'.base.pt (y t) = u t) ∧ ∀ t, (planeStarMap P f P').pt (y t) = x t := by
  let g (t : T) : MvPolynomial (Option τ) B.A →+* ℂ :=
    eval₂Hom (u t).toRingHom (fun i => P.coords (x t) (X i))
  have gc (t) (a : B.A) : g t (C a) = u t a := eval₂_C ..
  have gx (t) (i : Option τ) : g t (X i) = P.coords (x t) (X i) := eval₂_X ..
  have gp (t) : (g t).comp (MvPolynomial.map f.ψ) = P.coords (x t) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, map_C, gc, PlaneChart.coords_C, ← hb]
      rfl
    · rw [RingHom.comp_apply, map_X, gx]
  have lift (t) : ∃ y, P'.coords y = g t := by
    refine exists_coords P' _ (fun r => (gc t _).trans ((u t).commutes' r)) ?_ ?_
    · rw [← RingHom.comp_apply, gp]
      let := P.p.toRingHom.toAlgebra
      have := P.away
      exact (IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) F).map
        (P.star.loc.pt (x t)).toRingHom
    · rw [gx]
      let := P.star.loc.ψ.toAlgebra
      have := P.star.inlet.away
      exact (IsLocalization.Away.algebraMap_isUnit (S := P.star.U.A) (P.p (X none))).map
        (x t).toRingHom
  choose y hy using lift
  refine ⟨y, P'.coords_continuous _ fun p => ?_, fun t => Sol.ext fun a => ?_,
    fun t => P.coords_inj (RingHom.ext fun p => ?_)⟩
  · simp only [hy]
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [gc]
      exact (Sol.continuous_apply a).comp hu
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, gx]
      exact hp.mul ((Sol.continuous_apply (P.star.loc.ψ (P.p (X i)))).comp hx)
  · rw [← PlaneChart.coords_C, hy, gc]
  · rw [planeStarMap_coords, hy]
    exact RingHom.congr_fun (gp t) p

end SectionConjecture.LogBound.PlaneAnchor
