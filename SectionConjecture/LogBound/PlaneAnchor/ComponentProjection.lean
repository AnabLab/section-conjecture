import SectionConjecture.LogBound.PlaneAnchor.CentralPaths
import SectionConjecture.LogBound.PlaneAnchor.IncidenceRows
import SectionConjecture.LogBound.PlaneAnchor.ComponentBasis
import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds MarkedSystems

/-- Reading on the loops of a component basis is injective on rational cohomology. It is
onto the coordinate vectors by `A.read`, and the rank makes it injective. -/
private theorem component_reading [Cell.HBFinite] {T : Scheme.{0}} (X : SFT T) (s : T.pt ℂ)
    {B : Type} [Fintype B] [DecidableEq B] {S : Set (X.pt s)} (A : Smoothing.ComponentBasis B S)
    (rank : finrank ℚ ((single X).HB s ℚ 1) = Fintype.card B) :
    ∃ u : (single X).HB s ℚ 1 →ₗ[ℚ] (B → ℚ), Function.Injective u ∧
      ∀ c i, u c i = loopValue (A.q i) (singleB s ℚ 1 X c) := by
  let ev (i : B) : (single X).HB s ℚ 1 →ₗ[ℚ] ℚ :=
    { toFun := fun c => loopValue (A.q i) (singleB s ℚ 1 X c)
      map_add' := fun c d => by rw [map_add, map_add]
      map_smul' := fun r c => by rw [map_smul, loopValue_smul]; rfl }
  let u := LinearMap.pi ev
  let e (j : B) := (singleB s ℚ 1 X).symm (extendH ℤ ℚ _ 1 (A.α j))
  have he (j i : B) : u (e j) i = if i = j then 1 else 0 := by
    change loopValue (A.q i) (singleB s ℚ 1 X ((singleB s ℚ 1 X).symm _)) = _
    rw [LinearEquiv.apply_symm_apply, extendH_apply, loopValue_post, ← A.read,
      Matrix.one_apply]
    split_ifs <;> simp
  have surj : Function.Surjective u := fun v => ⟨∑ j, v j • e j, by
    ext i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, he, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]⟩
  refine ⟨u, ?_, fun _ _ => rfl⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (rank.trans (Module.finrank_fintype_fun_eq_card ℚ).symm)).mpr surj

/-- A loop that is the image of `q` reads a class as `q` reads its pullback. -/
private theorem loopValue_singleMap {T : Scheme.{0}} {X Y : SFT T} (f : X ⟶ Y) (s : T.pt ℂ)
    {x : X.pt s} (q : Path x x) {z : Y.pt s} (γ : Path z z)
    (proj : ∀ t, γ t = f.an s (q t)) (b : (single Y).HB s ℚ 1) :
    loopValue γ (singleB s ℚ 1 Y b) =
      loopValue q (singleB s ℚ 1 X (pullB s ℚ 1 (singleMap f) b)) := by
  rw [singleB_pullB, pullH_apply, loopValue_pull]
  exact congrFun (congrArg DFunLike.coe (loopValue_congr proj)) _

/-- C2.16 of #2721, trperiod, Lemma `lem:gen`. Read the original component
of the reduced cone on the actual oriented smooth loops. Their images in
the plane curve detect the restriction even when the joining row is present. -/
theorem component_projection [Cell.HBFinite] {H : Hall} (I : IncidenceSpread H)
    (s : H.Mark) {B : Type} [Fintype B] [DecidableEq B]
    {S : Set (I.C.pt (H.seat (H.loc s)))} (A : Smoothing.ComponentBasis B S)
    (rank : finrank ℚ ((single I.C).HB (H.seat (H.loc s)) ℚ 1) = Fintype.card B)
    {z : B → I.Z.pt (H.seat (H.loc s))} (γ : ∀ i, Path (z i) (z i))
    (proj : ∀ i t, γ i t = (I.c ≫ I.π).an (H.seat (H.loc s)) (A.q i t)) :
    ∃ u : (single I.C).HB (H.seat (H.loc s)) ℚ 1 →ₗ[ℚ] (B → ℚ), Function.Injective u ∧
      ∀ (a : (Cell.cone I.cone).HB (H.seat (H.loc s)) ℚ 1)
        (b : (single I.Z).HB (H.seat (H.loc s)) ℚ 1), I.SameClass s a b →
        ∀ i, loopValue (γ i) (singleB (H.seat (H.loc s)) ℚ 1 I.Z b) =
          u (pullB (H.seat (H.loc s)) ℚ 1 (inCone I.cone) a) i := by
  obtain ⟨u, hu, read⟩ := component_reading I.C (H.seat (H.loc s)) A rank
  refine ⟨u, hu, fun a b hab i => ?_⟩
  obtain ⟨h, k, sq, hab⟩ := hab
  -- Pull the comparison back to the normalization component of the full cone.
  have e₁ : (Cell.plus.inl (single I.C) (single I.J) ≫ inCone I.map) ≫
      coneMap I.map I.cone _ I.contract sq = inCone I.cone := by
    rw [Category.assoc, inCone_coneMap, ← Category.assoc,
      show Cell.plus.inl (single I.C) (single I.J) ≫ I.contract = 𝟙 _ from
        Cell.plus.inl_desc _ _, Category.id_comp]
  have e₂ : (Cell.plus.inl (single I.C) (single I.J) ≫ inCone I.map) ≫
      (coneMap I.map _ _ _ h ≫ coneDesc _ (singleMap I.π) k) = singleMap (I.c ≫ I.π) := by
    rw [Category.assoc, inCone_coneMap_assoc, inCone_desc, Cell.plus.inl_desc_assoc,
      singleMap_comp]
  have hres := congrArg (pullB (H.seat (H.loc s)) ℚ 1
    (Cell.plus.inl (single I.C) (single I.J) ≫ inCone I.map)) hab
  rw [ContractAttachment.pullB_comp _ ℚ e₁ 1 a, ContractAttachment.pullB_comp _ ℚ e₂ 1 b] at hres
  rw [read, hres]
  exact loopValue_singleMap (I.c ≫ I.π) _ (A.q i) (γ i) (proj i) b

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
