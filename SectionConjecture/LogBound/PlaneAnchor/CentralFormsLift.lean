import SectionConjecture.LogBound.PlaneAnchor.CentralInfinity
import SectionConjecture.LogBound.PlaneAnchor.SignedRestriction
import SectionConjecture.LogBound.PlaneAnchor.AdjointGlue
import SectionConjecture.LogBound.PlaneAnchor.ProperDimension
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

/-!
# Lifting differentials with signed boundary values

For a general class one may correct a lift by a connecting class. For
a regular differential use its actual extension with zero cochain at
every label. The latter construction is needed for the Hodge condition.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial PlaneEquation PlaneTest Opposite
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems Geo LogFam LogSch
open IncidenceSpread Matrix

private theorem glue_column {H : Hall} {X V U W : SchFT H.A}
    {j : V ⟶ X} {k : U ⟶ X} {a : W ⟶ V} {b : W ⟶ U}
    (e : IsOpenExcision j.hom k.hom) (h : IsPullback a.hom b.hom j.hom k.hom)
    {v : (rd (Sp.adj V.π)).cdga.Piece 1} {u : (rd (Sp.adj U.π)).cdga.Piece 1}
    {f : Γ(W.X, ⊤)}
    (eq : Column.restrictForm a v - Column.restrictForm b u = (rd (Sp.adj W.π)).dx₁ f)
    (hf : f = 0) :
    ∃ ω : ((NΓ H.A).obj (op X)).E 1, ((NΓ H.A).map j.op).f 1 ω = (toNΓ V).f 1 v := by
  subst f
  have agree := sub_eq_zero.mp (eq.trans (map_zero (rd (Sp.adj W.π)).dx₁))
  have h' : ((NΓ H.A).map a.op).f 1 ((toNΓ V).f 1 v) =
      ((NΓ H.A).map b.op).f 1 ((toNΓ U).f 1 u) := by
    rw [map_toNΓ, map_toNΓ]
    exact congrArg ((toNΓ W).f 1) agree
  obtain ⟨ω, hw, -⟩ := glue_regular (j := j) (k := k) (a := a) (b := b) e h _ _ h'
  exact ⟨ω, hw⟩

namespace PlaneSpread.Source

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}
  (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
  [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)
  (M : r.I.Marked) (U : AffinePart (r.face e)) (P Q : MvPolynomial (Fin 2) J.A)

/-- The labelled schemes are étale. Their complex fibres are finite
by r.links and they are smooth. Equivalently, the specified sections
cover all points, and the relative dimension is locally constant.
The dimension of the curve is one on U. The smooth proper dimension
loci are open and closed and each nonempty locus surjects onto the
connected base. The connected fibre at zero and the section P on U
then give dimension one throughout. -/
theorem label_geometry (part : AffinePart (r.face e)) :
    Etale r.I.O.π ∧ Etale r.I.A.π ∧ ∀ x, r.I.C.π.rdim x = 1 := by
  have := IsProjective.isProper r.I.O.π
  have := IsProjective.isProper r.I.A.π
  have := IsProjective.isProper r.I.C.π
  have := part.opn
  let t := J.seat (J.loc J.zero)
  refine ⟨etale_of_discrete r.I.O t, etale_of_discrete r.I.A t,
    rdim_eq_of_fibre r.I.C t fun y => ?_⟩
  let p := part.P.an t (SFT.basePt t)
  have hp : (part.j.an t p).val.support = part.j.hom p.val.support := Scheme.pt.support_pt _ _
  rw [rdim_eq_of_connected r.I.C y (part.j.an t p), hp, ← zero_add (r.I.C.π.rdim _),
    ← Scheme.Hom.rdim_of_etale part.j.hom p.val.support, ← Scheme.Hom.rdim_comp, part.j.over]
  exact part.dim _

/-- The affine differential with zero cochain represents a relative
class. Use NΓ_subsingleton_high on the three étale source summands
and the smooth affine curve. Under cohConeIso the cochain is
fiber.mk with second component zero. Restricting along inCone thus
recovers precisely the indicated ring class, as in
AbelianPanel.restrict_relativeClass. Apply incidence_lift with
the very same signed source and U.sq to correct the boundary. -/
theorem lift_signed [Etale r.I.O.π] [Etale r.I.A.π]
    (b : (single r.I.C).HN 1)
    (hb : pullN 1 (singleMap U.j) b = Column.ringClass U.V (U.differential P Q)) :
    ∃ z, U.Represents P Q z := by
  exact U.represent_of_extension P Q b hb

/-- The period of a class in the prescribed frame belongs to F¹. -/
def First (z : (Cell.cone r.I.cone).HN 1) : Prop :=
  ∀ s, (M.C₀.P s).val *ᵥ (J.eval s ∘ M.D.equivFun z) ∈ (M.C₀.fiber s).F 1

/-- A coproduct of two étale schemes is étale. -/
private theorem etale_coprod {K : Type} [CommRing K] (X Y : SchFT K) [Etale X.π] [Etale Y.π] :
    Etale (X ⨿ Y).π := by
  have : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  exact (SFT.sigma_local_iff (P := @Etale) (Limits.pairFunction X Y)).mpr
    (by rintro (_ | _) <;> assumption)

/-- A signed map out of three étale label schemes factors through an étale
scheme: take two copies of their coproduct and the difference of the two
inclusions. -/
private theorem signed_factor {K : Type} [CommRing K] {O A T V : SchFT K}
    [Etale O.π] [Etale A.π] [Etale T.π]
    (p q : O ⟶ V) (b c : A ⟶ V) (x y : T ⟶ V) :
    ∃ (D : SchFT K) (_ : Etale D.π) (g : D ⟶ V)
      (i : ((single O).plus (single A)).plus (single T) ⟶ single D),
      i ≫ singleMap g = plus.desc (plus.desc (singleMap p - singleMap q)
        (singleMap b - singleMap c)) (singleMap x - singleMap y) := by
  have : Etale (O ⨿ A).π := etale_coprod O A
  have : Etale ((O ⨿ A) ⨿ T).π := etale_coprod _ T
  let ιO : O ⟶ (O ⨿ A) ⨿ T := Limits.coprod.inl ≫ Limits.coprod.inl
  let ιA : A ⟶ (O ⨿ A) ⨿ T := Limits.coprod.inr ≫ Limits.coprod.inl
  let ιT : T ⟶ (O ⨿ A) ⨿ T := Limits.coprod.inr
  let lab : ((single O).plus (single A)).plus (single T) ⟶ single ((O ⨿ A) ⨿ T) :=
    plus.desc (plus.desc (singleMap ιO) (singleMap ιA)) (singleMap ιT)
  have h (k : (O ⨿ A) ⨿ T ⟶ V) : lab ≫ singleMap k =
      plus.desc (plus.desc (singleMap (ιO ≫ k)) (singleMap (ιA ≫ k))) (singleMap (ιT ≫ k)) := by
    apply plus.hom_ext'
    · apply plus.hom_ext' <;> simp [lab]
    · simp [lab]
  refine ⟨((O ⨿ A) ⨿ T) ⨿ ((O ⨿ A) ⨿ T), etale_coprod _ _,
    Limits.coprod.desc (Limits.coprod.desc (Limits.coprod.desc p b) x)
      (Limits.coprod.desc (Limits.coprod.desc q c) y),
    lab ≫ (singleMap Limits.coprod.inl - singleMap Limits.coprod.inr), ?_⟩
  rw [Category.assoc, Preadditive.sub_comp, ← singleMap_comp, ← singleMap_comp,
    Limits.coprod.inl_desc, Limits.coprod.inr_desc, Preadditive.comp_sub, h, h]
  apply plus.hom_ext'
  · apply plus.hom_ext' <;> simp [ιO, ιA]
  · simp [ιT]

/-- The relative class with zero boundary component is natural for maps of
cones. -/
private theorem pull_coneMap_relativeClass {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx.{0})
    {A B A' B' : Cell C} (f : A ⟶ B) (g : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (w : a ≫ g = f ≫ b) [Subsingleton ((A'.coh F).E 1)]
    {x : (B'.coh F).E 1} (hx : (B'.coh F).Cycle x) :
    (pull F (coneMap f g a b w)).H 1 (AbelianPanel.relativeClass F g x) =
      AbelianPanel.relativeClass F f ((pull F b).f 1 x) := by
  apply (Cx.iso_qiso (cohConeIso F f) 1).1
  rw [AbelianPanel.relativeClass, AbelianPanel.relativeClass,
    Cx.square_H_apply (cohConeIso_naturality F f g a b w), Cx.iso_inv_hom_H_apply,
    Cx.iso_inv_hom_H_apply, Cx.Hom.H_cl _ (AbelianPanel.relativeClass_cycle F g hx)]
  apply congrArg
  apply Cx.fiber.ext
  · rfl
  · rw [Cx.fiber.snd_map, Cx.fiber.snd_mk, Cx.fiber.snd_mk, map_zero]

/-- Restriction of a form, in the coordinates of a single cell. -/
private theorem pull_single_inv {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx.{0}) {X Y : C}
    (f : X ⟶ Y) (x : (F.obj (op Y)).E 1) :
    (pull F (singleMap f)).f 1 ((cohSingleIso F Y).inv.f 1 x) =
      (cohSingleIso F X).inv.f 1 ((F.map f.op).f 1 x) := by
  apply (Cx.iso_bijective (cohSingleIso F X) 1).1
  rw [Cx.iso_inv_hom_apply, Cx.square_f_apply (cohSingleIso_naturality F f),
    Cx.iso_inv_hom_apply]

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar in
open AbelianPanel GeometricFamilies in
/-- If the attaching map factors through an étale scheme, the zero-boundary lift
of a closed form on a projective curve has period vector in `F¹` on each marked
fibre. Base change to the fibre, apply `projective_relativeClass_mem_FD` there and
transport by the period frame. -/
private theorem fibre_first [Geo.Comparison] {L : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {C D : SchFT L.A} {Z : Cell (SchFT L.A)} [IsProjective C.π] [Etale D.π]
    [Subsingleton ((Z.coh (NΓ L.A)).E 1)]
    {f : Z ⟶ single C} {g : D ⟶ C} {i : Z ⟶ single D} (he : i ≫ singleMap g = f)
    {m : Marking L n (cone f) 1} {b : Module.Basis n L.A ((cone f).HN 1)}
    {C₀ : Panel 2 L n} (h : m.DefinesPeriodFrame b C₀)
    {ω : ((NΓ L.A).obj (op C)).E 1} (hω : ((NΓ L.A).obj (op C)).Cycle ω) (s : L.Mark) :
    (C₀.P s).val *ᵥ (L.eval s ∘ b.equivFun
      (intoN _ (relativeClass (NΓ L.A) f ((cohSingleIso (NΓ L.A) C).inv.f 1 ω)))) ∈
      (C₀.fiber s).F 1 := by
  have : IsProjective (C.baseChange (Sp.map (L.eval s))).π :=
    MorphismProperty.of_isPullback (C.cart _).pb inferInstance
  have : Etale (D.baseChange (Sp.map (L.eval s))).π :=
    MorphismProperty.of_isPullback (D.cart _).pb inferInstance
  have hD := Along.isCart_singleCart (D.cart (Sp.map (L.eval s)))
  have cm : (Z.bc _).Comm (Along.singleCart (C.cart _))
      (hD.vertLift ((Z.bc _).rcomp i) ≫ singleMap (g.baseChange _)) f := by
    have := (hD.comm_vertLift_rcomp (Z.bc _) i).comp
      (Along.comm_singleCart (SFT.comm_baseChange g (Sp.map (L.eval s))))
    rwa [he] at this
  have hF := (isCart_bc Z (Sp.map (L.eval s))).cone (Along.isCart_singleCart (C.cart _)) cm
  have hFD := projective_relativeClass_mem_FD (RingHom.id ℂ)
    (f := hD.vertLift ((Z.bc _).rcomp i) ≫ singleMap (g.baseChange _))
    (Category.comp_id _).symm
    (hω.map (Along.pullObj (NΓbase (L.eval s)) _ (C.cart (Sp.map (L.eval s))).over))
  rw [← pullN_relative_single _ _ cm hω] at hFD
  have hp := FitsPeriod.expresses (s := L.eval s) (h.period s)
  have hx : betti (pt := Sp.pt (L.eval s)) (m.b s) ((C₀.P s).val *ᵥ (L.eval s ∘ b.equivFun
      (intoN _ (relativeClass (NΓ L.A) f ((cohSingleIso (NΓ L.A) C).inv.f 1 ω))))) =
      (cone f).periodN (L.eval s) 1
        (intoN _ (relativeClass (NΓ L.A) f ((cohSingleIso (NΓ L.A) C).inv.f 1 ω))) := by
    refine (hp.mulVec _).symm.trans ?_
    simpa only [map_sum, LinearMap.map_smulₛₗ, Function.comp_apply,
      Module.Basis.equivFun_apply] using congrArg ((cone f).periodN (L.eval s) 1)
        (b.sum_repr (intoN _ (relativeClass (NΓ L.A) f ((cohSingleIso (NΓ L.A) C).inv.f 1 ω))))
  have hm : FitsMHS (Sp.pt (L.eval s)) (m.b s) (C₀.fiber s) := h.mhs s
  rw [(hm (RingHom.id ℂ) _ (hol_pt_comp (RingHom.id_comp (L.eval s))) hF).2 1,
    Submodule.mem_comap, LinearMap.comp_apply, hx, Along.pullB_periodN_complex]
  exact period_mem_F _ _ _ hFD

/-- The three summands of the signed source are étale, so its first
de Rham cochains vanish. -/
private theorem source_degree_one {K : Type} [CommRing K] (O A : SchFT K)
    [Etale O.π] [Etale A.π] :
    Subsingleton ((((single O).plus (single A)).plus
      (single (SFT.base (Sp K)))).coh (NΓ K) |>.E 1) := by
  have : Etale (SFT.base (Sp K)).π := by change Etale (𝟙 _); infer_instance
  refine ⟨fun x y => (cohEEquiv _ (NΓ K) 1).injective ?_⟩
  funext i
  rcases i with ((i | i) | i)
  · exact (NΓ_subsingleton_high O (i := 1) (fun _ => by simp [O.π.rdim_of_etale])).allEq _ _
  · exact (NΓ_subsingleton_high A (i := 1) (fun _ => by simp [A.π.rdim_of_etale])).allEq _ _
  · exact (NΓ_subsingleton_high (SFT.base (Sp K)) (i := 1)
      (fun _ => by simp [(SFT.base (Sp K)).π.rdim_of_etale])).allEq _ _

/-- Use the global form itself with boundary cochain zero. Pull
this representative to the affine chart and to each marked fibre.
On a fibre take the coproduct of the two copies of each label
scheme (self-nodes, attachments and the point). The map from this
étale scheme uses both endpoints, and the signed differences of the
two inclusions give the square of projective_relativeClass_mem_FD
in AbelianPanel/FormTransport. Finally use M.frame on the same class.
An arbitrary lift through incidence_lift would lose the Hodge step. -/
theorem lift_regular [Geo.Comparison] [Etale r.I.O.π] [Etale r.I.A.π]
    (dim : ∀ x, r.I.C.π.rdim x = 1)
    (ω : ((NΓ J.A).obj (op r.I.C)).E 1)
    (res : ((NΓ J.A).map U.j.op).f 1 ω = (toNΓ U.V).f 1 (U.differential P Q)) :
    ∃ z, U.Represents P Q z ∧ First r M z := by
  have : Etale (SFT.base (Sp J.A)).π := by change Etale (𝟙 _); infer_instance
  have := source_degree_one r.I.O r.I.A
  have := U.smooth
  have hω : ((NΓ J.A).obj (op r.I.C)).Cycle ω :=
    (NΓ_subsingleton_high r.I.C (i := 1 + 1) (fun x => by rw [dim]; decide)).allEq _ _
  obtain ⟨D, _, g, i, hgi⟩ := signed_factor (U.r true) (U.r false) U.b
    (r.I.k ≫ r.I.t ≫ U.P) U.Q U.P
  have hcone : i ≫ singleMap (g ≫ U.j) = r.I.cone := by
    rw [singleMap_comp, ← Category.assoc, hgi, ← U.signed, ← U.sq, Category.id_comp]
  have hα : ((single U.V).coh (NΓ J.A)).Cycle
      ((cohSingleIso (NΓ J.A) U.V).inv.f 1 ((toNΓ U.V).f 1 (U.differential P Q))) := by
    apply Cx.Cycle.map
    exact (NΓ_subsingleton_high U.V (i := 1 + 1) (fun x => by rw [U.dim]; decide)).allEq _ _
  have hc := AbelianPanel.relativeClass_cycle (NΓ J.A) U.g hα
  have h1 := pull_coneMap_relativeClass (NΓ J.A) U.g r.I.cone (𝟙 _) (singleMap U.j) U.sq
    (hω.map (cohSingleIso (NΓ J.A) r.I.C).inv)
  have h2 := (pull_single_inv (NΓ J.A) U.j ω).trans
    (congrArg ((cohSingleIso (NΓ J.A) U.V).inv.f 1) res)
  have h3 := Cx.Hom.H_cl (cohConeIso (NΓ J.A) U.g).inv hc
  refine ⟨AbelianPanel.intoN _ (AbelianPanel.relativeClass (NΓ J.A) r.I.cone
    ((cohSingleIso (NΓ J.A) r.I.C).inv.f 1 ω)), ⟨hc.map (cohConeIso (NΓ J.A) U.g).inv, ?_⟩,
    fibre_first hcone M.frame hω⟩
  refine (AbelianPanel.intoN_restrict _ _).trans ?_
  refine (congrArg (AbelianPanel.intoN _) (h1.trans
    ((congrArg (AbelianPanel.relativeClass (NΓ J.A) U.g) h2).trans h3))).trans ?_
  rfl

set_option maxHeartbeats 400000 in
/-- Lift all columns, using the same de Rham basis and the same
incidence cochains. Glue a low column before taking its class. -/
theorem realize_forms [Geo.Comparison] {κ : Type} [Fintype κ] (Z : Numerators (r.face e) κ) :
    ∃ T : Matrix M.c κ J.A, Realizes M U Z T := by
  obtain ⟨hO, hA, dim⟩ := label_geometry r e U
  obtain ⟨D⟩ := infinity_chart r e U
  obtain ⟨v, f, eq, low⟩ := infinity_forms r e U Z D
  have := U.smooth
  have := TopSite.LocalSlice.assemblyStep.{0,0}
  obtain ⟨b, hb, -⟩ := lift_columns (j := U.j) (k := D.j) (a := D.a) (b := D.b)
    D.exc D.pb U.dim D.dim D.dimW (fun k => U.differential (Z.P k) (Z.Q k)) v f eq
  have lift (k : κ) : ∃ z, U.Represents (Z.P k) (Z.Q k) z ∧ (k ∈ Z.low → First r M z) := by
    by_cases hk : k ∈ Z.low
    · obtain ⟨ω, hw⟩ := glue_column (j := U.j) (k := D.j) (a := D.a) (b := D.b)
        D.exc D.pb (eq k) (low k hk)
      obtain ⟨z, hz, hz'⟩ := lift_regular r e M U (Z.P k) (Z.Q k) dim ω hw
      exact ⟨z, hz, fun _ => hz'⟩
    · obtain ⟨z, hz⟩ := lift_signed r e U (Z.P k) (Z.Q k) (b k) (hb k)
      exact ⟨z, hz, fun h => (hk h).elim⟩
  choose z hz first using lift
  refine ⟨Matrix.of fun i k => M.D.equivFun (z k) i, ?_, ?_⟩
  · intro k
    change U.Represents _ _ (M.D.equivFun.symm (M.D.equivFun (z k)))
    rw [M.D.equivFun.symm_apply_apply]
    exact hz k
  · exact fun s k hk => first k hk s

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative
