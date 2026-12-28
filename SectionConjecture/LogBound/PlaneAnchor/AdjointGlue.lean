import OAI.NumberTheory.Transcendence.Geo.Deligne.Zariski
import OAI.NumberTheory.Transcendence.Geo.Log.Open
import OAI.NumberTheory.Transcendence.Geo.TopSite.Local
import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-!
# Descent of regular forms on two open charts

For the low adjoints one needs a global form on the complete curve.
We first glue the two assignments of stalk values. Regularity is local
and can be tested after either open immersion, since its maps on stalks
are bijective.
-/

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.PlaneTest

noncomputable section

section Local

variable {X V U W : Type} [TopologicalSpace X] [TopologicalSpace V]
  [TopologicalSpace U] [TopologicalSpace W]
  {A : CxSh.{0,0} (TopSite X)} {B : CxSh.{0,0} (TopSite V)}
  {C : CxSh.{0,0} (TopSite U)} {D : CxSh.{0,0} (TopSite W)} {n : ℤ}

private theorem regularAt_image (f : Geom (TopSite V) (TopSite X))
    (hf : IsOpenMap (f : V → X)) (s : ∀ x, (A.stalk x).E n)
    (v : V) (h : (f.pullSheets (A.sheets n)).RegAt v (fun p => s (f p))) :
    (A.sheets n).RegAt (f v) s := by
  obtain ⟨g, rfl⟩ := TopSite.map_bijective.2 f
  exact Sheets.regAt_of_pull g v (hf.nhds_le v) h

private theorem regularAt_section (i : A.Arrow B) (hi : IsOpenMap (i.base : V → X))
    (inj : ∀ v, Function.Injective ((i.app v).f n))
    (s : ∀ x, (A.stalk x).E n) (t : B.globalCx.E n)
    (hs : ∀ v, (i.app v).f n (s (i.base v)) = (B.gEval v).f n t) (v : V) :
    (A.sheets n).RegAt (i.base v) s := by
  apply regularAt_image i.base hi s
  apply (i.map n).reflect_regAt (Filter.Eventually.of_forall inj)
  exact ((CxSh.global_gEval t).regAt v).congr
    (Filter.Eventually.of_forall fun p => (hs p).symm)

private theorem glue_sections (i : A.Arrow B) (k : A.Arrow C) (a : B.Arrow D) (b : C.Arrow D)
    (comm : a.comp i = b.comp k) (cover : ∀ x, x ∈ Set.range i.base ∨ x ∈ Set.range k.base)
    (pb : ∀ v u, i.base v = k.base u → ∃ w, a.base w = v ∧ b.base w = u)
    (oi : IsOpenMap (i.base : V → X)) (ok : IsOpenMap (k.base : U → X))
    (mi : Function.Injective i.base) (mk : Function.Injective k.base)
    (bi : ∀ v, Function.Bijective ((i.app v).f n))
    (bk : ∀ u, Function.Bijective ((k.app u).f n))
    (ib : ∀ w, Function.Injective ((b.app w).f n))
    (t : B.globalCx.E n) (r : C.globalCx.E n) (e : a.global.f n t = b.global.f n r) :
    ∃ s : A.globalCx.E n, i.global.f n s = t ∧ k.global.f n s = r := by
  classical
  have one (x : X) : ∃ s : ∀ p, (A.stalk p).E n,
      (∀ v, i.base v = x → (i.app v).f n (s (i.base v)) = (B.gEval v).f n t) ∧
      (∀ u, k.base u = x → (k.app u).f n (s (k.base u)) = (C.gEval u).f n r) := by
    by_cases hx : x ∈ Set.range i.base
    · obtain ⟨v, rfl⟩ := hx
      obtain ⟨z, hz⟩ := (bi v).2 ((B.gEval v).f n t)
      let s : ∀ p, (A.stalk p).E n := Function.update (fun _ => 0) (i.base v) z
      have hs : (i.app v).f n (s (i.base v)) = (B.gEval v).f n t := by
        simpa only [s, Function.update_self] using hz
      refine ⟨s, fun v' hv => ?_, fun u hu => ?_⟩
      · obtain rfl := mi hv
        exact hs
      · obtain ⟨w, rfl, rfl⟩ := pb v u hu.symm
        apply ib w
        have eq := congrArg (fun f : A.Arrow D => (f.app w).f n (s (f.base w))) comm
        exact eq.symm.trans ((congrArg ((a.app w).f n) hs).trans (congrArg ((D.gEval w).f n) e))
    · obtain ⟨u, rfl⟩ := (cover x).resolve_left hx
      obtain ⟨z, hz⟩ := (bk u).2 ((C.gEval u).f n r)
      refine ⟨Function.update (fun _ => 0) (k.base u) z,
        fun v hv => (hx ⟨v, hv⟩).elim, fun u' hu => ?_⟩
      obtain rfl := mk hu
      simpa only [Function.update_self] using hz
  choose z hz using one
  let s := fun p => z p p
  have hi := fun v => (hz (i.base v)).1 v rfl
  have hk := fun u => (hz (k.base u)).2 u rfl
  have reg : (A.sheets n).Global s := by
    apply Sheets.global_of_regAt
    intro x
    rcases cover x with ⟨v, rfl⟩ | ⟨u, rfl⟩
    · exact regularAt_section i oi (fun v => (bi v).1) s t hi v
    · exact regularAt_section k ok (fun u => (bk u).1) s r hk u
  exact ⟨Sheets.mkGlobal _ s reg, CxSh.section_ext fun v _ => hi v,
    CxSh.section_ext fun u _ => hk u⟩

end Local

open Geo

/-- Glue a pair of regular relative forms that agree on the overlap. -/
theorem glue_regular {K : Type} [CommRing K] {X V U W : SchFT K}
    {j : V ⟶ X} {k : U ⟶ X} {a : W ⟶ V} {b : W ⟶ U}
    (e : IsOpenExcision j.hom k.hom) (h : IsPullback a.hom b.hom j.hom k.hom)
    {n : ℤ} (v : ((NΓ K).obj (op V)).E n) (u : ((NΓ K).obj (op U)).E n)
    (eq : ((NΓ K).map a.op).f n v = ((NΓ K).map b.op).f n u) :
    ∃ z : ((NΓ K).obj (op X)).E n, ((NΓ K).map j.op).f n z = v ∧
      ((NΓ K).map k.op).f n z = u := by
  have := e.left
  have := e.right
  have : IsOpenImmersion b.hom := MorphismProperty.of_isPullback h e.left
  let Ω := DiffSpace.deRham.coeffs (naiveSpaces K)
  have comm : (Ω.map a).comp (Ω.map j) = (Ω.map b).comp (Ω.map k) := by
    rw [← Coeffs.map_comp, ← Coeffs.map_comp, (SFT.isPullback_of_hom h).w]
  have cover (x : X.X) : x ∈ Set.range j.hom ∨ x ∈ Set.range k.hom := by
    refine or_iff_not_imp_left.mpr fun hx => ?_
    have no : X.X.ptRes x ∉ Set.range j.hom.pt := by
      rwa [Scheme.pt.mem_range_pt_iff, Scheme.pt.support_ptRes]
    obtain ⟨y, hy, -⟩ := e.lifts _ no
    exact ⟨y.support, by rw [← Scheme.pt.support_pt, hy, Scheme.pt.support_ptRes]⟩
  exact glue_sections (X := X.X) (U := U.X) (V := V.X) (W := W.X)
    (Ω.map j) (Ω.map k) (Ω.map a) (Ω.map b) comm cover
    (Scheme.exists_preimage_of_isPullback h) j.hom.isOpenEmbedding.isOpenMap
    k.hom.isOpenEmbedding.isOpenMap j.hom.isOpenEmbedding.injective k.hom.isOpenEmbedding.injective
    (fun v => naive_bijective_stalk_open j v n) (fun u => naive_bijective_stalk_open k u n)
    (fun w => (naive_bijective_stalk_open b w n).1) v u eq

end
end SectionConjecture.LogBound.PlaneTest
