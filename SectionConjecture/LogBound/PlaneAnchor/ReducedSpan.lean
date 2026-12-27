import SectionConjecture.LogBound.PlaneAnchor.GraphUnit
import SectionConjecture.LogBound.PlaneAnchor.RestrictCone
import SectionConjecture.LogBound.PlaneAnchor.PinchPieces
import SectionConjecture.LogBound.PlaneAnchor.ContractAttachment
import SectionConjecture.LogBound.AbelianPanel.Reading
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Global
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs

/-!
# The reduced incidence panel and both maps to the pointed curve

C2.16a–19 of #2721. Use the ordered reduced cone of
`labelled_incidence` and the framed two-section cell of the abelian variety.
The normalization and the pointed restriction go to the same relative panel.
The graph column and the abelian boundary column have opposite signs there.
The central inclusion into the Hom coinvariant panel is a separate input.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.AbelianPanel

/-- Pull both columns to the middle panel before comparing coordinates.
The same cone calculation works in the two cohomology theories. -/
private theorem signed_boundary {D : Type*} [Category* D] (M : Dᵒᵖ ⥤ Cx.{0})
    {N U V : Cell D} {g : N.plus U ⟶ V} {f : U ⟶ V}
    (row : plus.inr N U ≫ g = f)
    (t : (U.coh M).H 0) :
    (pull M (coneMap f g (plus.inr N U) (𝟙 V) (row.trans (Category.comp_id _).symm))).H 1
        (coneδ M g (zero_add 1) ((pull M (-plus.snd N U)).H 0 t)) =
      -coneδ M f (zero_add 1) t := by
  have hv := DFunLike.congr_fun ((coneLES_naturality M f g _ _
    (row.trans (Category.comp_id _).symm)).comm_δ (zero_add 1))
      ((pull M (-plus.snd N U)).H 0 t)
  have hs : (pull M (plus.inr N U)).H 0 ((pull M (-plus.snd N U)).H 0 t) = -t := by
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← pull_comp, Preadditive.comp_neg,
      plus.inr_snd, pull_neg, Cx.neg_H, pull_id, Cx.id_H, AddMonoidHom.neg_apply,
      AddMonoidHom.id_apply]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hs, map_neg] at hv
  exact hv.symm

private theorem negative_column {R : Type} [CommRing R] {M : Type}
    [AddCommGroup M] [Module R M] {l I : Type} [Fintype l]
    (B : Basis l R M) {v : Unit → M} {w : Unit ⊕ I → M}
    {V : Matrix l Unit R} {W : Matrix l (Unit ⊕ I) R}
    (hv : Expresses V v B) (hw : Expresses W w B) (eq : v () = -w (.inl ())) :
    V.col () = -(W.col (.inl ())) := by
  apply B.equivFun.symm.injective
  rw [map_neg, Basis.equivFun_symm_apply, Basis.equivFun_symm_apply]
  exact (hv.eq ()).symm.trans (eq.trans (congrArg Neg.neg (hw.eq (.inl ()))))

section Fibre

variable {S : Scheme.{0}} (x : S.pt ℂ)

private theorem vanishing (A B : Cell (SFT S))
    (ha : Subsingleton (A.HB x ℚ 1)) (hb : Subsingleton (B.HB x ℚ 1)) :
    Subsingleton ((A.plus B).HB x ℚ 1) :=
  ⟨fun _ _ => ContractAttachment.plus_ext x ℚ (ha.elim _ _) (hb.elim _ _)⟩

private theorem labels_zero (O A : SFT S)
    [DiscreteTopology (O.pt x)] [DiscreteTopology (A.pt x)] :
    Subsingleton (((single O).plus (single A)).plus (single (SFT.base S)) |>.HB x ℚ 1) := by
  have : Nonempty ((SFT.base S).pt x) := ⟨SFT.basePt x⟩
  have : Subsingleton (Betti.cohom ℚ ((SFT.base S).pt x) 1) :=
    Betti.cohom_subsingleton_contractible (by decide)
  have := Smoothing.discrete_one (O.pt x)
  have := Smoothing.discrete_one (A.pt x)
  exact vanishing x _ _
    (vanishing x _ _ (singleB x ℚ 1 O).injective.subsingleton
      (singleB x ℚ 1 A).injective.subsingleton)
    (singleB x ℚ 1 (SFT.base S)).injective.subsingleton

private theorem constant_surjective {C B : SFT S} [PathConnectedSpace (C.pt x)]
    (j : C ⟶ B) : Function.Surjective (pullB x ℚ 0 (singleMap j)) := by
  intro z
  obtain ⟨a, ha⟩ := (Betti.constEquiv (C.pt x) ℚ ℚ).surjective (singleB x ℚ 0 C z)
  refine ⟨(singleB x ℚ 0 B).symm (Betti.constClass (B.pt x) a), (singleB x ℚ 0 C).injective ?_⟩
  rw [singleB_pullB, LinearEquiv.apply_symm_apply, Betti.pullH_constClass]
  exact ha

private theorem absolute_injective {C B : SFT S} (j : C ⟶ B)
    (inj : Function.Injective (Betti.pullH ℚ (j.an x) 1)) :
    Function.Injective (pullB x ℚ 1 (singleMap j)) := by
  intro u v h
  apply (singleB x ℚ 1 B).injective
  apply inj
  rw [← singleB_pullB, ← singleB_pullB, h]

end Fibre

section Compatibility

variable {R : Type} [CommRing R] {O A C : SchFT R} [Smooth O.π] [IsProjective O.π]
    [Smooth A.π] [IsProjective A.π] [Smooth C.π] [IsProjective C.π]

local notation "L" => Cell.plus (Cell.plus (single O) (single A)) (single (SFT.base (Sp R)))

private theorem compatible_labels (g : L ⟶ single C) : Compatible L ∧ Compatible (cone g) := by
  have sm : ∀ i, Smooth ((L).X i).π := by
    rintro ((i | i) | i)
    · exact inferInstanceAs (Smooth O.π)
    · exact inferInstanceAs (Smooth A.π)
    · exact inferInstanceAs (Smooth (𝟙 (Sp R)))
  have pr : ∀ i, IsProjective ((L).X i).π := by
    rintro ((i | i) | i)
    · exact inferInstanceAs (IsProjective O.π)
    · exact inferInstanceAs (IsProjective A.π)
    · exact inferInstanceAs (IsProjective (𝟙 (Sp R)))
  refine ⟨GradedPolarizationLaws.compact _ sm pr, GradedPolarizationLaws.compact _ ?_ ?_⟩
  · rintro (i | i)
    · exact sm i
    · exact inferInstanceAs (Smooth C.π)
  · rintro (i | i)
    · exact pr i
    · exact inferInstanceAs (IsProjective C.π)

end Compatibility

variable {H : Hall}
variable {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : G.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)}
    {O A C : SchFT H.A} {i c l : Type}
    [Fintype i] [DecidableEq i] [Fintype c] [DecidableEq c]
    [Fintype l] [DecidableEq l]

local notation "T" => SFT.base (Sp H.A)
local notation "K₀" => Cell.plus (single O) (single A)
local notation "K" => Cell.plus K₀ (single T)
local notation "x₀" => H.seat (H.loc H.zero)

section Arrows

variable {g : Cell.plus (Cell.plus (single O) (single A)) (single (SFT.base (Sp H.A))) ⟶ single C}
    {P Q : SFT.base (Sp H.A) ⟶ C}
    (row : plus.inr (Cell.plus (single O) (single A)) (single (SFT.base (Sp H.A))) ≫ g =
      difference P Q)
    {j : C ⟶ overHall G}
    (p₀ : P ≫ j = sectionOf G 0) (p₁ : Q ≫ j = sectionOf G q)
    {m : Marking H c (cone g) 1} {k : Marking H l (pointsCell P Q) 1}
    {C₀ : Panel 2 H c} {R : Panel 2 H l}
    {D : Basis c H.A ((cone g).HN 1)} {B : Basis l H.A ((pointsCell P Q).HN 1)}

private abbrev selectRow : pointsCell P Q ⟶ cone g :=
  coneMap (difference P Q) g (plus.inr K₀ (single T)) (𝟙 _)
    (row.trans (Category.comp_id _).symm)

set_option maxHeartbeats 400000 in
private theorem incidence_maps
    [Smooth O.π] [IsProjective O.π] [Smooth A.π] [IsProjective A.π]
    [Smooth C.π] [IsProjective C.π]
    [DiscreteTopology (O.pt x₀)] [DiscreteTopology (A.pt x₀)]
    [PathConnectedSpace (C.pt x₀)]
    (b₀ : Basis i ℚ ((K).HB x₀ ℚ 0)) (D₀ : Basis i H.A ((K).HN 0))
    (hm : m.DefinesPeriodFrame D C₀) (hR : k.DefinesPeriodFrame B R) :
    ∃ (u : (Panel.tate 2 H 0).Map C₀) (v : C₀.Map R),
      u.Mono ∧ v.Epi ∧ Expresses u.dR (graphN g) D ∧
      Expresses v.dR (pullN 1 (selectRow row) ∘ D) B ∧
      (∀ t : H.Mark, let x := H.seat (H.loc t)
        Expresses u.β (fun _ : Unit => graphB g x (unitB x ℚ 1)) (m.b t)) ∧
      (∀ t, Expresses v.β (pullB (H.seat (H.loc t)) ℚ 1 (selectRow row) ∘ m.b t) (k.b t)) := by
  have := MarkedGeneratorLaws.holds
  obtain ⟨hk, hg⟩ := compatible_labels g
  have hc : Compatible (single C) := Compatible.single (SnPair.compact C)
  have hr := compatible_pointsCell (H := H) (B := C) P Q
  obtain ⟨k₀, V, -, hv, -⟩ := exists_panel 2 (H := H) hk 0 b₀ D₀
  let points : Bool → (T ⟶ C) := fun t => if t then Q else P
  have last : plus.inr K₀ (single T) ≫ g = singleMap (points true) - singleMap (points false) := by
    rw [row, difference, singleZ_sub, singleZ_of, singleZ_of]
    rfl
  obtain ⟨u, mu, ud, ub⟩ :=
    graph_unit (H := H) (C := C) g points last H.zero
      (PathConnectedSpace.somePath _ _) hk hc hg hv hm
  have sur : Function.Surjective (pullB x₀ ℚ 0 (plus.inr K₀ (single T))) := by
    intro y
    exact ⟨pullB x₀ ℚ 0 (plus.snd K₀ _) y,
      (ContractAttachment.pullB_comp x₀ ℚ (plus.inr_snd K₀ _) 0 y).trans
        (ContractAttachment.pullB_id x₀ ℚ 0 y)⟩
  obtain ⟨v, ev, vd, vb⟩ :=
    normalize_epi (H := H) (m := m) (k := k) (difference P Q) g (plus.inr K₀ _) (𝟙 _)
      (row.trans (Category.comp_id _).symm) hr hg hm hR H.zero sur
      (fun y => ⟨y, ContractAttachment.pullB_id x₀ ℚ 1 y⟩) (labels_zero x₀ O A)
  exact ⟨u, v, mu, ev, ud, vd, ub, vb⟩

set_option maxHeartbeats 400000 in
private theorem abelian_map [Smooth C.π] [IsProjective C.π] [PathConnectedSpace (C.pt x₀)]
    (F : Framed q a d) (ab : G.AbVar)
    (inj : Function.Injective (Betti.pullH ℚ (j.an x₀) 1))
    (hR : k.DefinesPeriodFrame B R) :
    ∃ w : F.P.Map R, w.Mono ∧
      Expresses w.dR (pullN 1 (onSections p₀ p₁) ∘ F.c) B ∧
      ∀ t, Expresses w.β (pullB (H.seat (H.loc t)) ℚ 1 (onSections p₀ p₁) ∘ F.m.b t)
        (k.b t) := by
  have := MarkedGeneratorLaws.holds
  have hr := compatible_pointsCell (H := H) (B := C) P Q
  have mono : Function.Injective (pullB x₀ ℚ 0 (𝟙 (single T))) := by
    intro x y h
    rwa [ContractAttachment.pullB_id, ContractAttachment.pullB_id] at h
  obtain ⟨w, wd, wb⟩ := MarkedGeneratorLaws.panel_map (X := relative q) (Y := pointsCell P Q)
    (m := F.m) (k := k) (d := F.c) (d' := B)
    (compatible_eCell G ab q) hr F.frame hR (onSections p₀ p₁)
  refine ⟨w, ?_, wd, wb⟩
  change Function.Injective w.β.mulVec
  exact (mulVec_injective_iff_of_expresses (wb H.zero)).mpr
    (pullS_coneMap_injective (SFT.anFunctor x₀) ℚ (difference_square p₀ p₁) (zero_add 1)
      mono (constant_surjective x₀ j) (absolute_injective x₀ j inj))

omit [DecidableEq c] [DecidableEq l] in
private theorem betti_sign (F : Framed q a d)
    {U : Matrix c Unit ℚ} {V : Matrix l c ℚ} {W : Matrix l (Unit ⊕ ι) ℚ}
    {b : Basis c ℚ ((cone g).HB x₀ ℚ 1)} {z : Basis l ℚ ((pointsCell P Q).HB x₀ ℚ 1)}
    (ub : Expresses U (fun _ : Unit => graphB g x₀ (unitB x₀ ℚ 1)) b)
    (vb : Expresses V (pullB x₀ ℚ 1 (selectRow row) ∘ b) z)
    (wb : Expresses W (pullB x₀ ℚ 1 (onSections p₀ p₁) ∘ F.m.b H.zero) z) :
    (V * U).col () = -(W.col (.inl ())) := by
  refine negative_column z ((ub.map (pullB x₀ ℚ 1 (selectRow row))).trans vb) wb ?_
  change pullB x₀ ℚ 1 (selectRow row) (graphB g x₀ (unitB x₀ ℚ 1)) =
    -pullB x₀ ℚ 1 (onSections p₀ p₁) (F.m.b H.zero (.inl ()))
  rw [F.firstB, boundaryB, pullB_boundary]
  exact signed_boundary (Betti.via (SFT.anFunctor x₀) ℚ) row (unitB x₀ ℚ 1)

/-- Compare the two columns before instantiating the cohomology theory
with the de Rham complex of the Hall. -/
private theorem signed_point (L : Type) [CommRing L]
    (M : (SchFT H.A)ᵒᵖ ⥤ Cx.{0}) [Cx.ScalarF L M] (t : ((single T).coh M).H 0) :
    let δ : ((K).coh M).H 0 →ₗ[L] ((cone g).coh M).H 1 :=
      { __ := coneδ M g (zero_add 1)
        map_smul' := coneδ_smul M L g (zero_add 1) }
    (pull M (selectRow row)).HLinear (pull_linear M L _) 1
      (δ ((pull M (-plus.snd K₀ _)).HLinear (pull_linear M L _) 0 t)) =
      -delta P Q L M t :=
  signed_boundary M row t

private theorem normalized_graphN (t : (single T).HN 0) :
    pullN 1 (selectRow row) (graphDelta g (pullN 0 (-plus.snd K₀ _) t)) =
      -boundary P Q t :=
  signed_point row H.A (Geo.N H.A) t

set_option maxHeartbeats 400000 in
omit [DecidableEq c] [DecidableEq l] in
private theorem deRham_sign (F : Framed q a d)
    {U : Matrix c Unit H.A} {V : Matrix l c H.A} {W : Matrix l (Unit ⊕ ι) H.A}
    (ud : Expresses U (graphN g) D)
    (vd : Expresses V (pullN 1 (selectRow row) ∘ D) B)
    (wd : Expresses W (pullN 1 (onSections p₀ p₁) ∘ F.c) B) :
    (V * U).col () = -(W.col (.inl ())) := by
  refine negative_column B ((ud.map (pullN 1 (selectRow row))).trans vd) wd ?_
  change pullN 1 (selectRow row) (graphN g ()) = -pullN 1 (onSections p₀ p₁) (F.c (.inl ()))
  rw [F.firstN, pull_boundary]
  exact normalized_graphN row
    ((Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0
      (fieldUnit H ()))

end Arrows

set_option maxHeartbeats 400000 in
/-- O labels self-nodes and A labels attachments other than Q and P.
Use the Q row of `labelled_incidence` and the two sections of the spread
of the pointed curve. All three Betti bases are at the same mark. -/
theorem reduced_span (F : Framed q a d) (ab : G.AbVar)
    [Smooth O.π] [IsProjective O.π] [Smooth A.π] [IsProjective A.π]
    [Smooth C.π] [IsProjective C.π]
    [DiscreteTopology (O.pt x₀)] [DiscreteTopology (A.pt x₀)]
    [PathConnectedSpace (C.pt x₀)]
    (g : K ⟶ single C)
    (P Q : T ⟶ C)
    (row : plus.inr K₀ (single T) ≫ g = difference P Q)
    (j : C ⟶ overHall G)
    (p₀ : P ≫ j = sectionOf G 0) (p₁ : Q ≫ j = sectionOf G q)
    (inj : Function.Injective (Betti.pullH ℚ (j.an x₀) 1))
    (b₀ : Basis i ℚ ((K).HB x₀ ℚ 0)) (D₀ : Basis i H.A ((K).HN 0))
    (b : Basis c ℚ ((cone g).HB x₀ ℚ 1)) (D : Basis c H.A ((cone g).HN 1))
    (z : Basis l ℚ ((pointsCell P Q).HB x₀ ℚ 1)) (B : Basis l H.A ((pointsCell P Q).HN 1)) :
  let sel : pointsCell P Q ⟶ cone g := coneMap (difference P Q) g (plus.inr K₀ (single T)) (𝟙 _)
    (row.trans (Category.comp_id _).symm)
  let res := onSections p₀ p₁
  ∃ (m : Marking H c (cone g) 1) (k : Marking H l (pointsCell P Q) 1)
    (C₀ : Panel 2 H c) (R : Panel 2 H l)
    (u : (Panel.tate 2 H 0).Map C₀) (v : C₀.Map R) (w : F.P.Map R),
    m.b H.zero = b ∧ m.DefinesPeriodFrame D C₀ ∧ C₀.Sound ∧
    k.b H.zero = z ∧ k.DefinesPeriodFrame B R ∧ R.Sound ∧
    u.Mono ∧ v.Epi ∧ w.Mono ∧
    Expresses u.dR (graphN g) D ∧
    Expresses v.dR (pullN 1 sel ∘ D) B ∧
    Expresses w.dR (pullN 1 res ∘ F.c) B ∧
    (∀ t : H.Mark, let x := H.seat (H.loc t)
      Expresses u.β (fun _ : Unit => graphB g x (unitB x ℚ 1)) (m.b t) ∧
      Expresses v.β (pullB x ℚ 1 sel ∘ m.b t) (k.b t) ∧
      Expresses w.β (pullB x ℚ 1 res ∘ F.m.b t) (k.b t)) ∧
    (v.comp u).β.col () = -(w.β.col (.inl ())) ∧
    (v.comp u).dR.col () = -(w.dR.col (.inl ())) ∧
    ∀ {y : Type} [DecidableEq y] [Fintype y] (Y : Panel 2 H y)
      (inc : C₀.Map Y), inc.Mono →
      ∃ (span : SpanMaps C₀ Y R F.P) (unit : (Panel.tate 2 H 0).Map Y),
        span.includeC = inc ∧ span.normalize = v ∧ span.restrictA = w ∧
        unit = inc.comp u ∧ unit.Mono ∧
        unit.β = inc.β * u.β ∧ unit.dR = inc.dR * u.dR := by
  dsimp only
  obtain ⟨-, hg⟩ := compatible_labels g
  have hr := compatible_pointsCell (H := H) (B := C) P Q
  obtain ⟨m, C₀, mb, hm, sc⟩ := exists_panel 2 (H := H) hg 1 b D
  obtain ⟨k, R, kb, hR, sr⟩ := exists_panel 2 (H := H) hr 1 z B
  obtain ⟨u, v, mu, ev, ud, vd, ub, vb⟩ :=
    incidence_maps (m := m) (k := k) (D := D) (B := B) row b₀ D₀ hm hR
  obtain ⟨w, mw, wd, wb⟩ := abelian_map (k := k) (B := B) p₀ p₁ F ab inj hR
  refine ⟨m, k, C₀, R, u, v, w, mb, hm, sc, kb, hR, sr, mu, ev, mw, ud, vd, wd,
    fun t => ⟨ub t, vb t, wb t⟩, ?_, ?_, ?_⟩
  · exact betti_sign (b := m.b H.zero) (z := k.b H.zero) row p₀ p₁ F
      (ub H.zero) (vb H.zero) (wb H.zero)
  · exact deRham_sign (D := D) (B := B) row p₀ p₁ F ud vd wd
  · intro y _ _ Y inc hi
    exact ⟨⟨inc, hi, v, ev, w, mw⟩, inc.comp u, rfl, rfl, rfl, rfl,
      Panel.Map.mono_comp hi mu, rfl, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative
