import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Norm
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool

/-!
# Direct images of short exact sequences

We use the long exact cohomology sequence on affine opens of the base to give a
criterion for right exactness. For a sheaf supported on a section we also compute
the composite direct image and its determinant.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function

namespace OAI.NumberTheory.Transcendence.ModSh

private lemma isAddGerm_sections {T : Site} {R : RingSh T} (M : ModSh R) (y : T.pt) :
    Site.IsAddGerm (fun _ _ i => (M.res i).toAddMonoidHom)
      (fun U x => (M.germ U y x).toAddMonoidHom) where
  comm _ _ _ := rfl
  surj := M.sheets.exists_sec
  zero := by
    intro U x s h
    have e : s y x = (0 : M.Sec U) y x := h
    obtain ⟨V, z, j, hj, hz⟩ := Sheets.local_res_eq x s (0 : M.Sec U) e
    have hz' : M.res j s = M.res j 0 := hz
    exact ⟨V, z, j, hj, hz'.trans (map_zero _)⟩

private lemma isAddGerm_sections_maps {T : Site} {R : RingSh T} {M N : ModSh R}
    (i : M.Hom N) (y : T.pt) :
    (isAddGerm_sections M y).Maps (isAddGerm_sections N y)
      (fun U => (i.sec U).toAddMonoidHom) (i y).toAddMonoidHom where
  naturality _ _ := by ext; rfl
  eval _ _ _ := rfl

/-- Direct image preserves a short exact sequence whose left term is acyclic over the
inverse image of each affine open. This gives the exactness used in the determinant
variation of Milne, *Jacobian Varieties*, Remark 6.10(b). -/
theorem ShortExact.fwd_of_acyclic {X S : Scheme.{0}} [IsLocallyNoetherian S]
    {M N P : X.Mod}
    {i : M.Hom N} {p : N.Hom P} (h : ShortExact i p) (f : X ⟶ S)
    (hacyc : ∀ {R : Type} [CommRing R] [IsNoetherianRing R]
      {Z : Scheme.{0}} {j : Z ⟶ X}
      {g : Z ⟶ Spec (.of R)} {u : Spec (.of R) ⟶ S} [IsOpenImmersion u],
        IsPullback j g f u → (M.pb j).Acyclic) :
    ShortExact (i.fwd f) (p.fwd f) := by
  have onSections (U : S.Opens) (hU : IsAffineOpen U) :
      Injective ((i.fwd f).sec U) ∧ Exact ((i.fwd f).sec U) ((p.fwd f).sec U) ∧
        Surjective ((p.fwd f).sec U) := by
    let V := f ⁻¹ᵁ U
    have : IsNoetherianRing ↑Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    let j := pullback.fst f hU.fromSpec
    have hj : Set.range j = (V : Set X) := by
      change Set.range (pullback.fst f hU.fromSpec) = f ⁻¹' (U : Set S)
      rw [Scheme.Pullback.range_fst, hU.range_fromSpec]
    have hV : M.AcyclicOn ((TopSite X).yon V) :=
      ((M.unit j).acyclicOn_iff_open j.isOpenEmbedding hj
        (fun x => (M.isBC_unit j x).bijective (j.bijective_mapOs x))).mpr
        (hacyc (R := Γ(S, U)) (IsPullback.of_hasPullback f hU.fromSpec))
    have hi : Injective (i.sec V) :=
      (i.homRegOn V).injective_sec_of (fun x _ => h.inj x)
    have he : Exact (i.sec V) (p.sec V) :=
      (i.homRegOn V).exact_sec_of_injective (p.homRegOn V)
        (fun x _ => h.inj x) (fun x _ => h.exact x)
    let a := (M.counit f).app U
    let b := (N.counit f).app U
    let c := (P.counit f).app U
    have ha : Bijective a := (M.isPush_counit f).bijective_app U
    have hb : Bijective b := (N.isPush_counit f).bijective_app U
    have hc : Bijective c := (P.isPush_counit f).bijective_app U
    have ei (s : (M.fwd f).Sec U) : b ((i.fwd f).sec U s) = i.sec V (a s) := by
      ext x hx
      exact i.counit_fwd f x (s (f x) hx)
    have ep (s : (N.fwd f).Sec U) : c ((p.fwd f).sec U s) = p.sec V (b s) := by
      ext x hx
      exact p.counit_fwd f x (s (f x) hx)
    refine ⟨?_, ?_, ?_⟩
    · intro s t e
      exact ha.injective (hi (by rw [← ei, ← ei, e]))
    · exact (ExactTest.across .exact
        (f := ((i.fwd f).sec U).toAddMonoidHom) (g := ((p.fwd f).sec U).toAddMonoidHom)
        (f' := (i.sec V).toAddMonoidHom) (g' := (p.sec V).toAddMonoidHom)
        a.toAddMonoidHom b.toAddMonoidHom c.toAddMonoidHom ha hb hc ei ep).mpr he
    · intro t
      obtain ⟨s, hs⟩ := h.surjective_sec V hV (c t)
      obtain ⟨s', rfl⟩ := hb.surjective s
      exact ⟨s', hc.injective ((ep s').trans hs)⟩
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · exact (isAddGerm_sections_maps (i.fwd f) y).injective
      ((TopSite.oftenChart_affine y).mono fun U hU => (onSections U hU).1)
  · exact (isAddGerm_sections_maps (i.fwd f) y).test (isAddGerm_sections_maps (p.fwd f) y)
      .exact ((TopSite.oftenChart_affine y).mono fun U hU => (onSections U hU).2.1)
  · exact (isAddGerm_sections_maps (p.fwd f) y).surjective
      ((TopSite.oftenChart_affine y).mono fun U hU => (onSections U hU).2.2)

/-- Composing direct image along a section with direct image along its retraction
recovers the original sheaf of modules. -/
noncomputable def fwd_section_equiv {X S : Scheme.{0}} (f : X ⟶ S) (s : S ⟶ X)
    (hs : s ≫ f = 𝟙 S) (M : S.Mod) :
    ((M.fwd s).fwd f).Equiv M :=
  (M.fwdComp s f).trans ((M.fwdCongr hs).trans M.fwdId.symm)

/-- The determinant of the composite pushforward of a line along a section and its
retraction is the Picard class of that line. This identifies the section term in the
determinant variation of Milne, *Jacobian Varieties*, Remark 6.10(b). -/
theorem detPic_fwd_section {X S : Scheme.{0}} (f : X ⟶ S) (s : S ⟶ X)
    (hs : s ≫ f = 𝟙 S) (L : S.Line) :
    ((L.toMod.fwd s).fwd f).detPic = S.pic L := by
  exact (L.vbOfRank.detPic_equiv (fwd_section_equiv f s hs L.toMod).symm).symm.trans
    (L.vbOfRank.detPic_eq L.toMod.exteriorOne)

end OAI.NumberTheory.Transcendence.ModSh
