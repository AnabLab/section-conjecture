import SectionConjecture.Phase2.AllHigh.AxColumns
import SectionConjecture.Phase2.AllHigh.AxGeometry
import SectionConjecture.Phase2.AllHigh.AxTangentBound
import SectionConjecture.Phase2.AllHigh.AxRank

/-! # The tangent inequality before degeneration in §3, `lem:ax-product` -/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory
namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection Module

private theorem mapsTo_disk_closure {P A : AbVar ℂ} {f : P.Point ℂ →+ A.Point ℂ}
    (hf : Represented f) {Z : Set A.sch.left} (hZ : IsClosed Z) {w : A.Point ℂ}
    {r : ℝ} {a : ℂ → P.Point ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, image (f (a z)) ∈ (shift w).left '' Z) :
    Set.MapsTo hf.choose.left (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r))
      ((shift w).left '' Z) := by
  apply closure_minimal _ ((isClosedMap_left (shift w) Z hZ).preimage hf.choose.left.continuous)
  rintro _ ⟨z, hz, rfl⟩
  have he : hf.choose.left (image (a z)) = image (f (a z)) := by
    unfold image
    rw [hf.choose_spec]
    rfl
  change hf.choose.left (image (a z)) ∈ (shift w).left '' Z
  rw [he]
  exact h z hz

private theorem mapsTo_comp_represented {A B P : AbVar ℂ}
    {f : P.Point ℂ →+ A.Point ℂ} {b : B.Point ℂ →+ P.Point ℂ}
    (hf : Represented f) (hb : Represented b)
    {V : Set B.sch.left} {W : Set P.sch.left} {Z : Set A.sch.left}
    (hV : Set.MapsTo hb.choose.left V W) (hW : Set.MapsTo hf.choose.left W Z) :
    Set.MapsTo (hf.comp hb).choose.left V Z := by
  have he : (hf.comp hb).choose = hb.choose ≫ hf.choose :=
    represented_unique (hf.comp hb).choose_spec fun x => by
      rw [AddMonoidHom.comp_apply, hf.choose_spec, hb.choose_spec, Category.assoc]
  rw [he]
  exact hW.comp hV

private theorem map_comp_pi_le {s : ℕ} {V W U : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] (D : Submodule ℂ V) (T : Fin s → Submodule ℂ U)
    (b : V →ₗ[ℂ] W) (p : Fin s → W →ₗ[ℂ] U) (q : W →ₗ[ℂ] (Fin s → U))
    (hq : q = LinearMap.pi p) (h : ∀ i, D.map ((p i).comp b) ≤ T i) :
    D.map (q.comp b) ≤ Submodule.pi Set.univ T := by
  subst q
  rintro _ ⟨x, hx, rfl⟩ i _
  exact h i ⟨x, hx, rfl⟩

private theorem map_tangent_le_pi {s : ℕ} {P A : AbVar ℂ} (Z : Fin s → Set A.sch.left)
    (w : Fin s → A.Point ℂ) (B : AV.Subvariety P)
    (p : Fin s → P.Point ℂ →+ A.Point ℂ) (hp : ∀ i, Represented (p i))
    (hb : Represented (B.embed (K := ℂ)))
    {V : Set B.variety.sch.left} {W : Set P.sch.left}
    (hm : Set.MapsTo hb.choose.left V W)
    (ha : ∀ i, Set.MapsTo (hp i).choose.left W ((shift (w i)).left '' Z i)) :
    (tangentSpaceAt V 0).map ((projectionLie hp).comp (lieMap hb)) ≤
      Submodule.pi Set.univ (fun i => tangentSpaceAt (Z i) (w i)) := by
  refine map_comp_pi_le _ _ _ (fun i => lieMap (hp i)) _ (projectionLie_def hp) ?_
  intro i
  rw [← lieMap_comp hb (hp i) ((hp i).comp hb), ← tangentSpaceAt_shift_zero (Z i) (w i)]
  rintro _ ⟨x, hx, rfl⟩
  exact lieMap_mem_tangentSpaceAt_zero ((hp i).comp hb)
    (mapsTo_comp_represented (hp i) hb hm (ha i)) x hx

private theorem direction_of_defect {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {P A : AbVar ℂ} (Z : Fin s → Set A.sch.left) (g : (Fin s → LieC A) →ₗ[ℂ] E)
    (w : Fin s → A.Point ℂ) (B : AV.Subvariety P)
    (p : Fin s → P.Point ℂ →+ A.Point ℂ) (hp : ∀ i, Represented (p i))
    (j : Fin s → A.Point ℂ →+ P.Point ℂ) (hj : ∀ i, Represented (j i))
    (hsum : ∀ x : P.Point ℂ, ∑ i, j i (p i x) = x)
    (hb : Represented (B.embed (K := ℂ)))
    {V : Set B.variety.sch.left} {W : Set P.sch.left}
    (hV : IsClosed V) (hVi : IsIrreducible V) (h0 : image (0 : B.variety.Point ℂ) ∈ V)
    (hm : Set.MapsTo hb.choose.left V W)
    (ha : ∀ i, Set.MapsTo (hp i).choose.left W ((shift (w i)).left '' Z i))
    (hAx : finrank ℂ (LieC B.variety) < dimN V +
      finrank ℂ ((LinearMap.ker (g.comp (projectionLie hp))).comap (lieMap hb))) :
    ∃ X : Fin s → Fin s → endRing A,
      let S := columnSpace (differentialAction A) X
      finrank ℂ (S.map g) < finrank ℂ (S ⊓ Submodule.pi Set.univ
        (fun l => tangentSpaceAt (Z l) (w l)) : Submodule ℂ (Fin s → LieC A)) := by
  let L := (projectionLie hp).comp (lieMap hb)
  obtain ⟨hL, X, hX⟩ := exists_columnSpace_of_split_projections B p hp j hj hsum hb
  have hk : finrank ℂ (LieC B.variety) < dimN V + finrank ℂ (LinearMap.ker (g.comp L)) := by
    dsimp only [L]
    rw [← LinearMap.comp_assoc, LinearMap.ker_comp]
    exact hAx
  refine ⟨X, ?_⟩
  dsimp only
  rw [hX]
  exact ax_rank_lt_intersection L hL g (tangentSpaceAt V 0) _
    (map_tangent_le_pi Z w B p hp hb hm ha) (dimN V) (dimN_le_finrank_tangentSpaceAt hV hVi h0) hk

/-- Apply the disk bound on its smallest abelian subvariety, then use the tangent of
the Zariski closure at the origin. No smoothness of that closure is needed. -/
theorem exists_column_direction_of_disk {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : AbVar ℂ} (Z : Fin s → Set A.sch.left) (hZ : ∀ l, IsClosed (Z l))
    (g : (Fin s → LieC A) →ₗ[ℂ] E) (w : Fin s → A.Point ℂ)
    {r : ℝ} {a : ℂ → (ambientPower A s).Point ℂ} {v : ℂ → LieC (ambientPower A s)}
    (hd : IsLogDisk r a v)
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) r, g (powerDifferential A s (v z)) = 0)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ i, image (powerProjection A ℂ i (a z)) ∈
      (shift (w i)).left '' Z i) :
    ∃ X : Fin s → Fin s → endRing A,
      let S := columnSpace (differentialAction A) X
      finrank ℂ (S.map g) < finrank ℂ (S ⊓ Submodule.pi Set.univ
        (fun l => tangentSpaceAt (Z l) (w l)) : Submodule ℂ (Fin s → LieC A)) := by
  let U := LinearMap.ker (g.comp (powerDifferential A s))
  obtain ⟨B, V, hV, hVi, h0, hm, hAx⟩ := exists_ax_disk_closure hd U hg
  exact direction_of_defect Z g w B (powerProjection A ℂ) (represented_powerProjection A)
    (powerInclusion A ℂ) (represented_powerInclusion A) (sum_powerInclusion_projection A)
    (represented_embedding B) hV hVi h0 hm
    (fun i => mapsTo_disk_closure (represented_powerProjection A i) (hZ i) (w := w i)
      (a := a) (r := r) (fun z hz => ha z hz i)) hAx

end SectionConjecture.Phase2.AllHigh
