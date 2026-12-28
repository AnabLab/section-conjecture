import SectionConjecture.LogBound.PlaneAnchor.SpecializedIntegral
import SectionConjecture.LogBound.PlaneAnchor.PlaneKernel
import SectionConjecture.LogBound.PlaneAnchor.AdjointLifts
import SectionConjecture.LogBound.PlaneAnchor.AdjointFibre
import SectionConjecture.LogBound.PlaneAnchor.PlanePatchPoints

/-!
# The actual adjoint frame on a marked plane fibre

We first work with the lifted columns and an arbitrary cartesian fibre.
This gives the lower bound for a marking of any size before choosing
the projective indexing or a system of loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial PlaneAnchor PlaneAnchor.Adjoint
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam

variable {A B : Type} [CommRing A] [CommRing B] {d : ℕ} {F : MvPolynomial (Fin 3) A}

def specializeSplits (φ : A →+* B) (N : Splits F d) : Splits (MvPolynomial.map φ F) d :=
  fun i => (N i).specialize φ

theorem map_frameColumn (φ : A →+* B) (N : Splits F d) (i : FrameLabels d) :
    MvPolynomial.map φ (frameColumn N i) = frameColumn (specializeSplits φ N) i := by
  cases i with
  | inl e =>
    simp only [frameColumn, Sum.elim_inl, map_monomial, map_one]
  | inr e =>
    simp only [frameColumn, Sum.elim_inr, map_dehom, map_neg]
    rfl

theorem pull_planeEval (φ : A →+* B) {V : SchFT A} {Y : SchFT B}
    (t : SFT.Cart (Sp.map φ) Y V) (x y : Γ(V.X, ⊤)) (P : MvPolynomial (Fin 2) A) :
    t.hom.appTop.hom (planeEval V x y P) =
      planeEval Y (t.hom.appTop.hom x) (t.hom.appTop.hom y) (MvPolynomial.map φ P) := by
  have hφ : t.hom.appTop.hom.comp (Sp.adj V.π) = (Sp.adj Y.π).comp φ := by
    ext r
    change t.hom.appTop (Sp.adj V.π r) = Sp.adj Y.π (φ r)
    rw [← Sp.adj_comp, t.pb.w, Sp.adj_comp_map]
  unfold planeEval
  rw [eval₂Hom_map_hom, map_eval₂Hom, hφ]
  apply eval₂Hom_congr rfl _ rfl
  funext i
  fin_cases i <;> rfl

end SectionConjecture.LogBound.PlaneTest

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial PlaneTest Adjoint
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam

variable {H : Hall} [IsNoetherianRing H.A] {d : ℕ} (c : Terms d → H.A)

theorem eval_y_partial :
    patchEval c 1 (pderiv 0 (form c)) =
      planeEval (patch c 1) (ratio c 1 2) (ratio c 1 0) (pderiv 1 (dehom (form c))) := by
  unfold dehom
  rw [affine_partial (form c) ![X 1, 1, X 0] 0 1 (by intro k; fin_cases k <;> simp [pderiv_X])]
  exact (eval_dehom c _).symm

theorem eval_x_partial :
    patchEval c 1 (pderiv 2 (form c)) =
      planeEval (patch c 1) (ratio c 1 2) (ratio c 1 0) (pderiv 0 (dehom (form c))) := by
  unfold dehom
  rw [affine_partial (form c) ![X 1, 1, X 0] 2 0 (by intro k; fin_cases k <;> simp [pderiv_X])]
  exact (eval_dehom c _).symm

variable (N : Splits (form c) d) (hd : 3 ≤ d) (g : Generator c 1 2) (L : Lifted c N g)
    [Smooth (model c).sft.π] (dim : ∀ x, (model c).sft.π.rdim x = 1)
    (s : H.Mark) (good : goodInfinity (MvPolynomial.map (H.eval s) (form c)) d)

include hd dim good L in
theorem Lifted.representatives {Y : SchFT ℂ} (t : SFT.Cart (Sp.map (H.eval s)) Y (patch c 1)) :
    ∃ w : FrameLabels d → ((NΓ ℂ).obj (op Y)).E 1,
      (∀ k, (Cell.single Y).fromN 1 ((Cell.Along.singleCart t).pullN 1
        (Cell.pullN 1 (Cell.singleMap (incl c 1)) (L.z k))) =
        Y.formsD 1 (((NΓ ℂ).obj (op Y)).cl (w k))) ∧
      LinearIndependent ℂ (fun k => ((NΓ ℂ).obj (op Y)).cl (w k)) := by
  have : IsAffine (patch c 1).X := patch_affine c 1
  have : Smooth (patch c 1).π := smooth_open c _
  have : Smooth Y.π := MorphismProperty.of_isPullback t.pb inferInstance
  have dimV := dimension_open c dim (chartOpen c 1)
  have dimY : ∀ y, Y.π.rdim y = 1 := fun y => (Scheme.Hom.rdim_baseChange t.pb y).trans (dimV _)
  let x := ratio c 1 2
  let y := ratio c 1 0
  let τ := t.hom.appTop.hom
  let φ := H.eval s
  have pres := patch_presentation c
  obtain ⟨aff, gen⟩ := plane_generators φ t x y pres.1
  have ker := plane_kernel φ t x y (dehom (form c)) pres.1 pres.2
  rw [map_dehom] at ker
  obtain ⟨u, hx, hy, rep⟩ := adjoint_pull dimV t x y _ _ g.w g.first g.second
  have cp := g.cop.map t.hom.appTop.hom
  rw [eval_y_partial, pull_planeEval, ← pderiv_map, map_dehom] at hx
  rw [map_neg, eval_x_partial, pull_planeEval, ← pderiv_map, map_dehom] at hy
  rw [eval_y_partial, map_neg, eval_x_partial, pull_planeEval, pull_planeEval,
    ← pderiv_map, ← pderiv_map, map_dehom] at cp
  refine ⟨_, ?_, adjoint_independent (specializeSplits φ N) hd ((homogeneous c).map φ)
    good Y dimY (τ x) (τ y) gen ker cp u hx hy⟩
  intro k
  rw [L.hz, rep]
  unfold affineScalar
  rw [pull_planeEval, map_frameColumn]

include hd dim good L in
theorem Lifted.card_le_cart [Comparison] {n : Type} [Fintype n] [DecidableEq n]
    (m : Marking H n (Cell.single (model c).sft) 1)
    {Y : SchFT ℂ} (t : SFT.Cart (Sp.map (H.eval s)) Y (patch c 1)) :
    Fintype.card (FrameLabels d) ≤ Fintype.card n := by
  have : IsAffine (patch c 1).X := patch_affine c 1
  have : IsAffine Y.X := IsAffine.of_isPullback t.pb
  have : Smooth (patch c 1).π := smooth_open c _
  have : Smooth Y.π := MorphismProperty.of_isPullback t.pb inferInstance
  obtain ⟨w, rep, hi⟩ := Lifted.representatives c N hd g L dim s good t
  exact AffineReadings.card_le (Cell.singleMap (incl c 1)) m s Y
    (Cell.Along.singleCart t) L.z w rep hi

include hd dim good L in
theorem Lifted.card_le [Comparison] {n : Type} [Fintype n] [DecidableEq n]
    (m : Marking H n (Cell.single (model c).sft) 1) :
    Fintype.card (FrameLabels d) ≤ Fintype.card n := by
  exact Lifted.card_le_cart c N hd g L dim s good m ((patch c 1).cart (Sp.map (H.eval s)))

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
