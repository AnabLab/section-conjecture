import SectionConjecture.LogBound.PlaneAnchor.JoiningPeriod
import SectionConjecture.LogBound.PlaneAnchor.GraphContraction
import SectionConjecture.LogBound.PlaneAnchor.CentralInputs
import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NForms
import OAI.NumberTheory.Transcendence.Deep.Leading.Wedge
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore

/-!
# The corrected representative for `joining_period`

I.7b of piece I of input 1 (`Prefix`, #2920; description on #3672). `contraction_period` descends
a de Rham cocycle `(α, y)` of the uncontracted incidence cone, with a primitive `F` on the
joining line, to a cocycle `r` on the cone of the contracted map `g`. Here its class is pulled
along the selection `sel : pointsCell P Q ⟶ cone g` of `reduced_span`. It is then pulled to the
two marks `x` on the smooth pole-free open `X` of the complex fibre of the curve, along the
`Along` built from `v : X ⟶ C` over `s`. There it is the pair class of `(ω, b)`:

* `ω` is the actual restriction to `X` of the `C`-component of `α`;
* `b` is a function on the two marked points, one at `Q` and zero at `P` times the `Q`-row value
  of the descended cochain, `y_Q − y_P + F(j_Q) − F(j_P)`.

These are the hypotheses `cycle`, `rep` and `hb` of `joining_period`.

The function `b` is glued from an idempotent on the marking scheme (`exists_markForm`), through
`∐ Spec K ≅ Spec (ι → K)` (`sigmaSpec`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Cx PeriodBounds MarkedSystems GeometricFamilies
open OAI.NumberTheory.Transcendence.Effective
open SectionConjecture.LogBound.AbelianPanel

section MarkForm

variable {K : Type} [Field K] {ι : Type} [Finite ι] [DecidableEq ι]

/-- A global function on the marking scheme which is one at the mark `i₀` and zero at the
other marks. -/
theorem exists_markFunction (i₀ : ι) :
    ∃ e : Γ((SFT.markObj (Sp K) ι).X, ⊤), ∀ i,
      (SFT.markIn (Sp K) i).hom.appTop e = if i = i₀ then 1 else 0 := by
  let R : ι → CommRingCat := fun _ => CommRingCat.of K
  let a : (i : ι) → R i := fun j => if j = i₀ then 1 else 0
  refine ⟨((SFT.markIso (Sp K) ι).inv ≫ sigmaSpec R).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of ((i : ι) → R i))).inv a), fun i => ?_⟩
  have hψ : (SFT.markIn (Sp K) i).hom ≫ (SFT.markIso (Sp K) ι).inv ≫ sigmaSpec R =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j => R j) i)) := by
    rw [← SFT.markIso_in, Category.assoc, Iso.hom_inv_id_assoc, ι_sigmaSpec]
  have h1 := congrArg (fun φ => φ.appTop ((Scheme.ΓSpecIso (CommRingCat.of ((i : ι) → R i))).inv a))
    hψ
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1 ⊢
  rw [h1]
  have h2 := congrArg (fun φ => φ a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Pi.evalRingHom (fun j => R j) i)))
  refine h2.symm.trans ?_
  change (Scheme.ΓSpecIso (CommRingCat.of K)).inv (a i) = _
  split_ifs with h <;> simp [a, h]

/-- A function on the marking scheme with the value `c` at the mark `i₀` and zero at the other
marks. -/
theorem exists_markForm (c : ((NΓ K).obj (op (SFT.base (Sp K)))).E 0) (i₀ : ι) :
    ∃ b : ((NΓ K).obj (op (SFT.markObj (Sp K) ι))).E 0, ∀ i,
      ((NΓ K).map (SFT.markIn (Sp K) i).op).f 0 b = if i = i₀ then c else 0 := by
  obtain ⟨e, he⟩ := exists_markFunction (K := K) i₀
  let X := SFT.markObj (Sp K) ι
  refine ⟨SFT.algWedge (zero_add 0) (((NΓ K).map X.toBase.op).f 0 c)
    (NForms.mk X (DWords.base e) (DWords.deg_base e)), fun i => ?_⟩
  have hc : ((NΓ K).map (SFT.markIn (Sp K) i).op).f 0 (((NΓ K).map X.toBase.op).f 0 c) = c := by
    have h : SFT.markIn (Sp K) i ≫ X.toBase = 𝟙 _ := Subsingleton.elim _ _
    calc ((NΓ K).map (SFT.markIn (Sp K) i).op).f 0 (((NΓ K).map X.toBase.op).f 0 c)
        = ((NΓ K).map X.toBase.op ≫ (NΓ K).map (SFT.markIn (Sp K) i).op).f 0 c := by
          rw [Cx.comp_f, AddMonoidHom.comp_apply]
      _ = c := by
          rw [← CategoryTheory.Functor.map_comp, ← op_comp, h, op_id,
            CategoryTheory.Functor.map_id, Cx.id_f, AddMonoidHom.id_apply]
  rw [SFT.map_algWedge, hc, NForms.map_mk]
  apply NForms.raw_injective _ 0
  funext p
  change algFormGerm (SFT.algWedge (zero_add 0) c (NForms.mk _
      (DWords.base ((SFT.markIn (Sp K) i).hom.appTop e)) (DWords.deg_base _))) p =
    NForms.raw _ 0 (if i = i₀ then c else 0) p
  rw [algFormGerm_wedge, NForms.germ_mk, NForms.eval, DWords.eval_base, he]
  split_ifs
  · simp only [map_one, mul_one]
    rfl
  · simp only [map_zero, mul_zero]
    rfl

end MarkForm

section Ends

variable {K : Type} [Field K]

/-- The difference of the two marker inclusions on a function of the two marks. -/
theorem pull_ends_single (b : ((NΓ K).obj (op (SFT.markObj (Sp K) (Option Unit)))).E 0) :
    (pull (NΓ K) (TwoMarks.ends (Sp K))).f 0
        ((cohSingleIso (NΓ K) (SFT.markObj (Sp K) (Option Unit))).inv.f 0 b) =
      (cohSingleIso (NΓ K) (SFT.base (Sp K))).inv.f 0
        (((NΓ K).map (SFT.markIn (Sp K) (some ())).op).f 0 b -
          ((NΓ K).map (SFT.markIn (Sp K) none).op).f 0 b) := by
  have nat (m : SFT.base (Sp K) ⟶ SFT.markObj (Sp K) (Option Unit)) :
      (pull (NΓ K) (singleMap m)).f 0
          ((cohSingleIso (NΓ K) (SFT.markObj (Sp K) (Option Unit))).inv.f 0 b) =
        (cohSingleIso (NΓ K) (SFT.base (Sp K))).inv.f 0 (((NΓ K).map m.op).f 0 b) := by
    apply (iso_bijective (cohSingleIso (NΓ K) (SFT.base (Sp K))) 0).1
    rw [iso_inv_hom_apply]
    have := congrArg (fun φ => Cx.Hom.f φ 0
      ((cohSingleIso (NΓ K) (SFT.markObj (Sp K) (Option Unit))).inv.f 0 b))
      (cohSingleIso_naturality (NΓ K) m)
    simp only [Cx.comp_f, AddMonoidHom.comp_apply, iso_inv_hom_apply] at this
    exact this
  simp only [TwoMarks.ends, TwoMarks.diff, singleZ_sub, singleZ_of, pull_sub, Cx.sub_f,
    AddMonoidHom.sub_apply, nat, map_sub]

end Ends

/-- The complex value at `s` of a function on the base, read on the complex fibre. -/
def baseRead {A : Type} [CommRing A] (s : A →+* ℂ)
    (a : ((single (SFT.base (Sp A))).coh (NΓ A)).E 0) : ℂ :=
  (asForm (RingHom.id ℂ) ((cohSingleIso (NΓ ℂ) (SFT.base (Sp ℂ))).hom.f 0
    (((Along.singleCart (SFT.Cart.base (Sp.map s))).pull (NΓbase s)).f 0 a))).value
    (SFT.basePt (Sp.pt (RingHom.id ℂ)))

lemma baseRead_add {A : Type} [CommRing A] (s : A →+* ℂ)
    (a a' : ((single (SFT.base (Sp A))).coh (NΓ A)).E 0) :
    baseRead s (a + a') = baseRead s a + baseRead s a' := by
  simp only [baseRead, map_add, Analytic.Form.value_add]

lemma baseRead_sub {A : Type} [CommRing A] (s : A →+* ℂ)
    (a a' : ((single (SFT.base (Sp A))).coh (NΓ A)).E 0) :
    baseRead s (a - a') = baseRead s a - baseRead s a' := by
  simp only [baseRead, map_sub, Analytic.Form.value_sub]

section Glue

variable {H : Hall} {K₀ : Cell (SchFT H.A)} {C J : SchFT H.A}
local notation "T" => single (SFT.base (Sp H.A))
local notation "K" => K₀.plus T

/-- The `Q` row of the contracted map is `Q − P` (from `graph_contraction`). -/
theorem contracted_row (P Q : SFT.base (Sp H.A) ⟶ C) (jP jQ : SFT.base (Sp H.A) ⟶ J)
    (f : (K).plus T ⟶ (single C).plus (single J))
    (p : plus.inr K T ≫ f = plus.lift (singleMap P) (-singleMap jP))
    (q : plus.inr K₀ T ≫ plus.inl K T ≫ f = plus.lift (singleMap Q) (-singleMap jQ)) :
    plus.inr K₀ T ≫ (plus.inl K T ≫ f ≫
      plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap P)) = difference P Q := by
  obtain ⟨-, h, -⟩ := graph_contraction P Q jP jQ f p q
  rw [h]
  simp only [difference, singleZ_sub, singleZ_of]

set_option maxHeartbeats 400000 in
/-- **I.7b.** The descended cocycle of `contraction_period`, pulled along `sel` and then to the
two marks on the complex open `X`, is the pair class of the actual restriction `ω` of the
`C`-component and of a function `b` on the two marks. The difference of the values of `b` is
`y_Q − y_P + F(j_Q) − F(j_P)`, read at `s`. These are `cycle`, `rep` and `hb` of
`joining_period`, with `U := cone g`, `V := pointsCell P Q` and `f := sel`. -/
theorem joining_glue (P Q : SFT.base (Sp H.A) ⟶ C) (jP jQ : SFT.base (Sp H.A) ⟶ J)
    (f : (K).plus T ⟶ (single C).plus (single J))
    (p : plus.inr K T ≫ f = plus.lift (singleMap P) (-singleMap jP))
    (q : plus.inr K₀ T ≫ plus.inl K T ≫ f = plus.lift (singleMap Q) (-singleMap jQ))
    (α : (((single C).plus (single J)).coh (NΓ H.A)).E 1)
    (y : (((K).plus T).coh (NΓ H.A)).E 0)
    (hx : (Cx.fiber (pull (NΓ H.A) f)).Cycle (Cx.fiber.mk α y))
    (F : ((single J).coh (NΓ H.A)).E 0)
    (hF : ((single J).coh (NΓ H.A)).d (zero_add 1) F =
      (pull (NΓ H.A) (plus.inr (single C) (single J))).f 1 α)
    (s : H.A →+* ℂ) {X : SchFT ℂ} (x : Option Unit → (SFT.base (Sp ℂ) ⟶ X))
    (v : X.X ⟶ C.X) (hv : v ≫ C.π = X.π ≫ Sp.map s)
    (e : (Along.singleCart (SFT.Cart.base (Sp.map s))).Comm (Along.single _ v hv)
      (TwoMarks.diff x) (difference P Q)) :
    let bc := plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap P)
    let g := plus.inl K T ≫ f ≫ bc
    let yP := (pull (NΓ H.A) (plus.inr K T)).f 0 y
    let G := F - (pull (NΓ H.A) (singleMap J.toBase)).f 0
      (yP + (pull (NΓ H.A) (singleMap jP)).f 0 F)
    let z := (pull (NΓ H.A) (plus.inl K T)).f 0 y -
      (pull (NΓ H.A) (plus.inl K T ≫ f ≫ plus.snd (single C) (single J))).f 0 G
    let r := (eCone (NΓ H.A) g 1).symm
      (Cx.fiber.mk ((pull (NΓ H.A) (plus.inl (single C) (single J))).f 1 α) z)
    let sel : cone (difference P Q) ⟶ cone g := coneMap (difference P Q) g (plus.inr K₀ T) (𝟙 _)
      ((contracted_row P Q jP jQ f p q).trans (Category.comp_id _).symm)
    let u : Along (TwoMarks.cell x) (cone (difference P Q)) (Sp.map s) :=
      Along.cone (TwoMarks.diff x) (difference P Q) _ _ e
    let ω : X.AlgForms.E 1 := (Along.pullObj (NΓbase s) v hv).f 1 ((cohSingleIso (NΓ H.A) C).hom.f 1
      ((pull (NΓ H.A) (plus.inl (single C) (single J))).f 1 α))
    ∃ b : (SFT.markObj (Sp ℂ) (Option Unit)).AlgForms.E (1 - 1),
      PairFormCycle (i := 1) (SFT.markMap x) ω b ∧
      (TwoMarks.cell x).fromN 1
          (u.pullN 1 (pullN 1 sel (intoN (cone g) (((cone g).coh (NΓ H.A)).cl r)))) =
        pullD 1 (TwoMarks.toMarks x) (pairForm (SFT.markMap x) 1 ω b) ∧
      (asForm (RingHom.id ℂ) b).value
            (SFT.markPt (Sp.pt (RingHom.id ℂ)) (Option Unit) (some ())) -
          (asForm (RingHom.id ℂ) b).value
            (SFT.markPt (Sp.pt (RingHom.id ℂ)) (Option Unit) none) =
        baseRead s ((pull (NΓ H.A) (plus.inr K₀ T ≫ plus.inl K T)).f 0 y) - baseRead s yP +
          baseRead s ((pull (NΓ H.A) (singleMap jQ)).f 0 F) -
          baseRead s ((pull (NΓ H.A) (singleMap jP)).f 0 F) := by
  intro bc g yP G z r sel u ω
  have sec (k : SFT.base (Sp H.A) ⟶ J) : singleMap k ≫ singleMap J.toBase = 𝟙 T := by
    rw [← singleMap_comp, Subsingleton.elim (k ≫ J.toBase) (𝟙 _), singleMap_id]
  obtain ⟨-, hr, -, hval⟩ := contraction_period (NΓ H.A) f (singleMap P) (singleMap jP)
    (singleMap J.toBase) (sec jP) p α y hx F hF
  have hz : (pull (NΓ H.A) (plus.inr K₀ T)).f 0 z =
      (pull (NΓ H.A) (plus.inr K₀ T ≫ plus.inl K T)).f 0 y - yP +
        (pull (NΓ H.A) (singleMap jQ)).f 0 F - (pull (NΓ H.A) (singleMap jP)).f 0 F :=
    hval (plus.inr K₀ T) (singleMap Q) (singleMap jQ) (sec jQ) q
  let αC := (pull (NΓ H.A) (plus.inl (single C) (single J))).f 1 α
  let c := (cohSingleIso (NΓ ℂ) (SFT.base (Sp ℂ))).hom.f 0
    (((Along.singleCart (SFT.Cart.base (Sp.map s))).pull (NΓbase s)).f 0
      ((pull (NΓ H.A) (plus.inr K₀ T)).f 0 z))
  obtain ⟨b, hb⟩ := exists_markForm c (some ())
  have hcycle := (Cx.fiber.cycle_mk (f := pull (NΓ H.A) f) (i := 1) α y).mp hx
  have hω : ((NΓ ℂ).obj (op X)).Cycle ω := ((hcycle.1.map _).map _).map _
  have hsub : Subsingleton (((NΓ ℂ).obj (op (SFT.markObj (Sp ℂ) (Option Unit)))).E 1) :=
    NΓ_subsingleton_high _ (i := 1) (fun _ => by
      simp [(SFT.markObj (Sp ℂ) (Option Unit)).π.rdim_of_etale])
  have cyc : PairFormCycle (i := 1) (SFT.markMap x) ω b := ⟨hω, Subsingleton.elim _ _⟩
  refine ⟨b, cyc, ?_, ?_⟩
  · have key : (u.pull (NΓbase s)).H 1
          ((pull (NΓ H.A) sel).H 1 (((cone g).coh (NΓ H.A)).cl r)) =
        (cohConeIso (NΓ ℂ) (TwoMarks.diff x)).inv.H 1
          ((Cx.fiber (pull (NΓ ℂ) (TwoMarks.diff x))).cl (Cx.fiber.mk
            ((cohSingleIso (NΓ ℂ) X).inv.f 1 ω)
            ((pull (NΓ ℂ) (TwoMarks.ends (Sp ℂ))).f (1 - 1)
              ((cohSingleIso (NΓ ℂ) (SFT.markObj (Sp ℂ) (Option Unit))).inv.f (1 - 1) b)))) := by
      rw [Cx.Hom.H_cl _ hr, Cx.Hom.H_cl _ (hr.map _)]
      apply (iso_qiso (cohConeIso (NΓ ℂ) (TwoMarks.diff x)) 1).1
      rw [iso_inv_hom_H_apply, Cx.Hom.H_cl _ ((hr.map _).map _)]
      congr 1
      have hr' : (cohConeIso (NΓ H.A) g).hom.f 1 r = Cx.fiber.mk αC z :=
        AddEquiv.apply_symm_apply (eCone (NΓ H.A) g 1) _
      rw [Cx.square_f_apply (Along.pull_cone (NΓbase s) e),
        Cx.square_f_apply (cohConeIso_naturality (NΓ H.A) _ _ _ _ _), hr']
      apply Cx.fiber.ext
      · simp only [Cx.fiber.fst_map, Cx.fiber.fst_mk, pull_id, Cx.id_f, AddMonoidHom.id_apply]
        calc ((Along.single _ v hv).pull (NΓbase s)).f 1 αC
            = ((Along.single _ v hv).pull (NΓbase s)).f 1
                ((cohSingleIso (NΓ H.A) C).inv.f 1 ((cohSingleIso (NΓ H.A) C).hom.f 1 αC)) := by
              rw [iso_hom_inv_apply]
          _ = _ := pull_single_cochain v hv _
      · simp only [Cx.fiber.snd_map, Cx.fiber.snd_mk]
        change ((Along.singleCart (SFT.Cart.base (Sp.map s))).pull (NΓbase s)).f 0
            ((pull (NΓ H.A) (plus.inr K₀ T)).f 0 z) =
          (pull (NΓ ℂ) (TwoMarks.ends (Sp ℂ))).f 0
            ((cohSingleIso (NΓ ℂ) (SFT.markObj (Sp ℂ) (Option Unit))).inv.f 0 b)
        rw [pull_ends_single, hb, hb]
        simp only [reduceCtorEq, ↓reduceIte, sub_zero]
        exact (iso_hom_inv_apply _ _).symm
    rw [intoN_restrict, intoN_pull, key, TwoMarks.toMarks,
      pullD_pairForm (TwoMarks.square x) cyc]
  · have hval (i : Option Unit) :
        (asForm (RingHom.id ℂ) b).value (SFT.markPt (Sp.pt (RingHom.id ℂ)) (Option Unit) i) =
          (asForm (RingHom.id ℂ) (((NΓ ℂ).map (SFT.markIn (Sp ℂ) i).op).f 0 b)).value
            (SFT.basePt (Sp.pt (RingHom.id ℂ))) := by
      rw [← pull_asForm]
      erw [Analytic.Form.value_pull _ (by trivial)]
      rfl
    rw [hval, hval, hb, hb]
    simp only [reduceCtorEq, ↓reduceIte, map_zero, Analytic.Form.value_zero,
      sub_zero]
    change baseRead s ((pull (NΓ H.A) (plus.inr K₀ T)).f 0 z) = _
    rw [hz, baseRead_sub, baseRead_add, baseRead_sub]


end Glue

end SectionConjecture.LogBound.PlaneAnchor.Relative
