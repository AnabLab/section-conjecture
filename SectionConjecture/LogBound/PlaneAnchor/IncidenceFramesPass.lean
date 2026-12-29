import SectionConjecture.LogBound.PlaneAnchor.IncidenceFromPlane
import SectionConjecture.LogBound.PlaneAnchor.CentralInputs

/-!
# The incidence spread of a plane configuration with its frames

Part of #2920 (piece I of input 1, `Prefix`; C2.16 of #2721). `PlaneSpread.incidence_pass` gives
the labelled incidence spread of a plane configuration over every Hall `J` inverting one function,
and `incidence_frames` (I.5) gives Betti and de Rham bases of its three cells after inverting one
more function on the Hall where the spread lives. `incidence_frames_pass` combines the two: the
incidence spread together with its frames, over every `J` inverting one function. It is the
input `frames` of the assembly of piece I.

* `IncidenceSpread.HasFrames`: the three cells (the incidence source in degree zero, the reduced
  cone and the pointed cone in degree one) have bases of the same rank at the base mark;
* `PlaneSpread.IncidenceLinks`: the conclusions of `PlaneSpread.incidence_pass`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.AbelianPanel

/-- The three cells of the labelled incidence spread `I` have Betti and de Rham bases of the
same rank at the base mark: the incidence source in degree zero, the reduced cone and the pointed
cone in degree one. These are the bases `b₀, D₀`, `b, D` and `z, B` of `reduced_span`. -/
def IncidenceSpread.HasFrames {J : Hall} (I : IncidenceSpread J) : Prop :=
  ∃ n₀ n₁ n₂ : ℕ,
    Nonempty (Basis (Fin n₀) ℚ ((((single I.O).plus (single I.A)).plus
      (single (SFT.base (Sp J.A)))).HB (J.seat (J.loc J.zero)) ℚ 0)) ∧
    Nonempty (Basis (Fin n₀) J.A ((((single I.O).plus (single I.A)).plus
      (single (SFT.base (Sp J.A)))).HN 0)) ∧
    Nonempty (Basis (Fin n₁) ℚ ((Cell.cone I.cone).HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
    Nonempty (Basis (Fin n₁) J.A ((Cell.cone I.cone).HN 1)) ∧
    Nonempty (Basis (Fin n₂) ℚ ((pointsCell I.P I.Q).HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
    Nonempty (Basis (Fin n₂) J.A ((pointsCell I.P I.Q).HN 1))

/-- The conclusions of `PlaneSpread.incidence_pass` for a labelled incidence spread `I` over `J`
and a plane configuration `S` over `H`, along a pass `p : J → H`: the curve, the line and the
plane image of `I` are cartesian over those of `S`, compatibly with the sections, the two maps to
the plane and the labelled branches; the self-nodes and the other attachments are one copy of the
base for each label of `S`. -/
def PlaneSpread.IncidenceLinks {H J : Hall} {x : H.A →+* ℂ} (S : PlaneSpread H.A x)
    (p : Pass J H) (I : IncidenceSpread J)
    (c : SFT.Cart (Sp.map p.ψ) I.C S.C) (l : SFT.Cart (Sp.map p.ψ) I.J S.L)
    (z : SFT.Cart (Sp.map p.ψ) I.Z S.Z) (eo : S.o → (SFT.base (Sp J.A) ⟶ I.O))
    (ea : S.a → (SFT.base (Sp J.A) ⟶ I.A)) : Prop :=
  (SFT.Cart.base (Sp.map p.ψ)).Comm c I.P S.P ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm c I.Q S.Q ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm l I.jP S.jP ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm l I.jQ S.jQ ∧
  c.Comm z (I.c ≫ I.π) S.φ ∧ l.Comm z (I.l ≫ I.π) S.ℓ ∧
  (∀ x : (Sp J.A).pt ℂ, Function.Bijective
    (fun q : Σ _ : S.o, (SFT.base (Sp J.A)).pt x => (eo q.1).an x q.2)) ∧
  (∀ x : (Sp J.A).pt ℂ, Function.Bijective
    (fun q : Σ _ : S.a, (SFT.base (Sp J.A)).pt x => (ea q.1).an x q.2)) ∧
  (∀ b e, (SFT.Cart.base (Sp.map p.ψ)).Comm c (eo e ≫ I.r b) (S.r b e)) ∧
  (∀ e, (SFT.Cart.base (Sp.map p.ψ)).Comm c (ea e ≫ I.b) (S.b e)) ∧
  (∀ e, (SFT.Cart.base (Sp.map p.ψ)).Comm l (ea e ≫ I.k) (S.k e))

/-- `PlaneSpread.incidence_pass` in terms of `IncidenceLinks`. -/
theorem PlaneSpread.incidence_links {H : Hall} {s : H.Mark}
    (S : PlaneSpread H.A (H.loc s).toRingHom) :
    ∃ r : H.A, H.loc s r ≠ 0 ∧ ∀ (J : Hall) (p : Pass J H), p.lift J.zero = s →
      IsUnit (p.ψ r) → ∃ I c l z eo ea, S.IncidenceLinks p I c l z eo ea :=
  S.incidence_pass

section FramesPass

open CategoryTheory.Limits

variable {S₀ S₁ : Scheme} {u : S₀ ⟶ S₁}

/-- The sum of two maps along `u`. -/
private def plusAlong {A A' : Cell (SFT S₀)} {B B' : Cell (SFT S₁)} (f : Along A B u)
    (g : Along A' B' u) : Along (A.plus A') (B.plus B') u :=
  ⟨Cell.plus.desc (f.hom ≫ mapMap _ (Cell.plus.inl B B'))
    (g.hom ≫ mapMap _ (Cell.plus.inr B B'))⟩

private lemma plus_lift_eq {𝒞 : Type*} [Category 𝒞] {A B D : Cell 𝒞} (x : D ⟶ A)
    (y : D ⟶ B) : Cell.plus.lift x y = x ≫ Cell.plus.inl A B + y ≫ Cell.plus.inr A B := by
  apply Cell.plus.hom_ext <;> simp [Preadditive.add_comp]

private lemma mapMap_comp_assoc' {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    {A B D : Cell 𝒞} {X : Cell 𝒟} (f : A ⟶ B) (g : B ⟶ D) (h : D.map F ⟶ X) :
    mapMap F f ≫ mapMap F g ≫ h = mapMap F (f ≫ g) ≫ h := by
  rw [mapMap_comp, Category.assoc]

private lemma isCart_plusAlong {A A' : Cell (SFT S₀)} {B B' : Cell (SFT S₁)}
    {f : Along A B u} {g : Along A' B' u} (hf : f.IsCart) (hg : g.IsCart) :
    (plusAlong f g).IsCart := by
  have : IsIso f.hom := hf
  have : IsIso g.hom := hg
  show IsIso (plusAlong f g).hom
  refine ⟨⟨Cell.plus.lift (mapMap _ (Cell.plus.fst B B') ≫ inv f.hom)
    (mapMap _ (Cell.plus.snd B B') ≫ inv g.hom), ?_, ?_⟩⟩
  · apply Cell.plus.hom_ext' <;> apply Cell.plus.hom_ext <;>
      simp only [plusAlong, Category.assoc, Category.comp_id, Cell.plus.inl_desc_assoc,
        Cell.plus.inr_desc_assoc, Cell.plus.lift_fst, Cell.plus.lift_snd, Cell.plus.inl_fst,
        Cell.plus.inl_snd, Cell.plus.inr_fst, Cell.plus.inr_snd, mapMap_comp_assoc',
        mapMap_id, mapMap_zero, Category.id_comp, zero_comp, comp_zero, IsIso.hom_inv_id]
  · rw [plus_lift_eq, Preadditive.add_comp]
    simp only [plusAlong, Category.assoc, Cell.plus.inl_desc, Cell.plus.inr_desc,
      IsIso.inv_hom_id_assoc, ← mapMap_comp, ← mapMap_add, Cell.plus.total, mapMap_id]

private lemma comm_plusAlong_inl {A A' : Cell (SFT S₀)} {B B' : Cell (SFT S₁)}
    (f : Along A B u) (g : Along A' B' u) :
    f.Comm (plusAlong f g) (Cell.plus.inl A A') (Cell.plus.inl B B') := by
  rw [Along.comm_iff_hom]
  exact Cell.plus.inl_desc _ _

private lemma comm_plusAlong_desc {A A' A'' : Cell (SFT S₀)} {B B' B'' : Cell (SFT S₁)}
    {f : Along A B u} {g : Along A' B' u} {h : Along A'' B'' u} {x : A ⟶ A''} {y : A' ⟶ A''}
    {x' : B ⟶ B''} {y' : B' ⟶ B''} (hx : f.Comm h x x') (hy : g.Comm h y y') :
    (plusAlong f g).Comm h (Cell.plus.desc x y) (Cell.plus.desc x' y') := by
  rw [Along.comm_iff_hom] at *
  apply Cell.plus.hom_ext'
  · simp only [plusAlong, Cell.plus.inl_desc_assoc, hx, Category.assoc, ← mapMap_comp,
      Cell.plus.inl_desc]
  · simp only [plusAlong, Cell.plus.inr_desc_assoc, hy, Category.assoc, ← mapMap_comp,
      Cell.plus.inr_desc]

private lemma comm_plusAlong_lift {A A' A'' : Cell (SFT S₀)} {B B' B'' : Cell (SFT S₁)}
    {f : Along A B u} {g : Along A' B' u} {h : Along A'' B'' u} {x : A'' ⟶ A} {y : A'' ⟶ A'}
    {x' : B'' ⟶ B} {y' : B'' ⟶ B'} (hx : h.Comm f x x') (hy : h.Comm g y y') :
    h.Comm (plusAlong f g) (Cell.plus.lift x y) (Cell.plus.lift x' y') := by
  rw [Along.comm_iff_hom] at *
  rw [plus_lift_eq, plus_lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc]
  simp only [plusAlong, Cell.plus.inl_desc, Cell.plus.inr_desc, mapMap_add, mapMap_comp,
    Preadditive.comp_add, reassoc_of% hx, reassoc_of% hy]

private lemma comm_sub {A A' : Cell (SFT S₀)} {B B' : Cell (SFT S₁)} {f : Along A B u}
    {g : Along A' B' u} {a a' : A ⟶ A'} {b b' : B ⟶ B'} (h : f.Comm g a b)
    (h' : f.Comm g a' b') : f.Comm g (a - a') (b - b') := by
  rw [Along.comm_iff_hom] at *
  simp only [Preadditive.sub_comp, h, h', mapMap_sub, Preadditive.comp_sub]

private lemma comm_neg {A A' : Cell (SFT S₀)} {B B' : Cell (SFT S₁)} {f : Along A B u}
    {g : Along A' B' u} {a : A ⟶ A'} {b : B ⟶ B'} (h : f.Comm g a b) : f.Comm g (-a) (-b) := by
  rw [Along.comm_iff_hom] at *
  simp only [Preadditive.neg_comp, h, mapMap_neg, Preadditive.comp_neg]

private lemma comm_zero {A A' : Cell (SFT S₀)} {B B' : Cell (SFT S₁)} (f : Along A B u)
    (g : Along A' B' u) : f.Comm g 0 0 := by
  rw [Along.comm_iff_hom]
  simp only [zero_comp, mapMap_zero, comp_zero]

/-- A finite sum of copies of the base is cartesian over the same sum downstairs, compatibly
with the inclusions. -/
private lemma exists_sigmaCart (u : S₀ ⟶ S₁) (ι : Type) [Finite ι] :
    ∃ c : SFT.Cart u (∐ fun _ : ι => SFT.base S₀) (∐ fun _ : ι => SFT.base S₁),
      ∀ e, (SFT.Cart.base u).Comm c (Sigma.ι (fun _ : ι => SFT.base S₀) e)
        (Sigma.ι (fun _ : ι => SFT.base S₁) e) := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : SFT.base S₀ ≅ (SFT.baseChangeFunctor u).obj (SFT.base S₁),
      e₀.hom.hom ≫ ((SFT.base S₁).cart u).hom = u :=
    ⟨(SFT.Cart.base u).iso ((SFT.base S₁).cart u), SFT.Cart.iso_hom _ _⟩
  obtain ⟨φ, hφ, hι⟩ : ∃ φ : (∐ fun _ : ι => SFT.base S₀) ⟶
      (SFT.baseChangeFunctor u).obj (∐ fun _ : ι => SFT.base S₁), IsIso φ ∧ ∀ e,
      Sigma.ι (fun _ : ι => SFT.base S₀) e ≫ φ =
        e₀.hom ≫ (SFT.baseChangeFunctor u).map (Sigma.ι (fun _ : ι => SFT.base S₁) e) :=
    ⟨(Limits.Sigma.mapIso fun _ : ι => e₀).hom ≫
      sigmaComparison (SFT.baseChangeFunctor u) (fun _ : ι => SFT.base S₁), inferInstance,
      fun e => by simp only [Limits.Sigma.ι_mapIso_hom_assoc, ι_comp_sigmaComparison]⟩
  refine ⟨((SFT.Cart.ofIso (asIso φ)).comp ((∐ fun _ : ι => SFT.base S₁).cart u)).cast
    (Category.id_comp u), fun e => ?_⟩
  have hb : ((SFT.Cart.ofIso e₀).comp ((SFT.base S₁).cart u)).cast (Category.id_comp u) =
      SFT.Cart.base u := SFT.Cart.ext he₀
  have h₁ : (SFT.Cart.ofIso e₀).Comm (SFT.Cart.ofIso (asIso φ))
      (Sigma.ι (fun _ : ι => SFT.base S₀) e)
      ((Sigma.ι (fun _ : ι => SFT.base S₁) e).baseChange u) := congrArg SFT.Hom.hom (hι e)
  rw [← hb]
  exact (h₁.trans (SFT.comm_baseChange _ u)).cast _

/-- Maps out of a finite sum of copies of the base, compatible on each copy, are compatible. -/
private lemma comm_sigmaDesc {ι : Type} [Finite ι] {X : SFT S₀} {Y : SFT S₁}
    {c : SFT.Cart u (∐ fun _ : ι => SFT.base S₀) (∐ fun _ : ι => SFT.base S₁)}
    (hc : ∀ e, (SFT.Cart.base u).Comm c (Sigma.ι (fun _ : ι => SFT.base S₀) e)
      (Sigma.ι (fun _ : ι => SFT.base S₁) e))
    (d : SFT.Cart u X Y) {x : ι → (SFT.base S₀ ⟶ X)} {y : ι → (SFT.base S₁ ⟶ Y)}
    (h : ∀ e, (SFT.Cart.base u).Comm d (x e) (y e)) :
    c.Comm d (Sigma.desc x) (Sigma.desc y) := by
  have key : c.liftMap d (Sigma.desc y) = Sigma.desc x := by
    refine Sigma.hom_ext _ _ fun e => ?_
    rw [Sigma.ι_comp_desc, ← (h e).liftMap_eq, ← (hc e).liftMap_eq, SFT.Cart.liftMap_comp,
      Sigma.ι_comp_desc]
  rw [← key]
  exact c.comm_liftMap d _

/-- `Comm` along an equal map. -/
private lemma comm_of_eq {X₀ Y₀ : SFT S₀} {X₁ Y₁ : SFT S₁} {a : SFT.Cart u X₀ X₁}
    {b : SFT.Cart u Y₀ Y₁} {f f' : X₀ ⟶ Y₀} {g : X₁ ⟶ Y₁} (h : a.Comm b f g) (e : f' = f) :
    a.Comm b f' g :=
  e ▸ h

/-- Two cartesian squares over sections of the base paste. -/
private lemma comm_base_trans {S₂ : Scheme} {v : S₁ ⟶ S₂} {w : S₀ ⟶ S₂} (e : u ≫ v = w)
    {X₀ : SFT S₀} {X₁ : SFT S₁} {X₂ : SFT S₂} {a : SFT.Cart u X₀ X₁} {a' : SFT.Cart v X₁ X₂}
    {s₀ : SFT.base S₀ ⟶ X₀} {s₁ : SFT.base S₁ ⟶ X₁} {s₂ : SFT.base S₂ ⟶ X₂}
    (h : (SFT.Cart.base u).Comm a s₀ s₁) (h' : (SFT.Cart.base v).Comm a' s₁ s₂) :
    (SFT.Cart.base w).Comm ((a.comp a').cast e) s₀ s₂ := by
  have hb : ((SFT.Cart.base u).comp (SFT.Cart.base v)).cast e = SFT.Cart.base w :=
    SFT.Cart.ext (by simp [e])
  rw [← hb]
  exact (h.trans h').cast e

end FramesPass

/-- Cartesian squares between the pieces of two labelled incidence spreads, compatible with their
sections and branch maps, give cartesian maps between their three cells. -/
private lemma IncidenceSpread.exists_along {J J₁ : Hall} (I : IncidenceSpread J)
    (I₁ : IncidenceSpread J₁) {u : Sp J.A ⟶ Sp J₁.A} (cO : SFT.Cart u I.O I₁.O)
    (cA : SFT.Cart u I.A I₁.A) (cC : SFT.Cart u I.C I₁.C) (cJ : SFT.Cart u I.J I₁.J)
    (hr : ∀ z, cO.Comm cC (I.r z) (I₁.r z)) (hb : cA.Comm cC I.b I₁.b)
    (hk : cA.Comm cJ I.k I₁.k) (hQ : (SFT.Cart.base u).Comm cC I.Q I₁.Q)
    (hP : (SFT.Cart.base u).Comm cC I.P I₁.P) (hjQ : (SFT.Cart.base u).Comm cJ I.jQ I₁.jQ)
    (hjP : (SFT.Cart.base u).Comm cJ I.jP I₁.jP) :
    (∃ v : Along (((single I.O).plus (single I.A)).plus (single (SFT.base (Sp J.A))))
      (((single I₁.O).plus (single I₁.A)).plus (single (SFT.base (Sp J₁.A)))) u, v.IsCart) ∧
    (∃ v : Along (Cell.cone I.cone : Cell (SchFT J.A)) (Cell.cone I₁.cone : Cell (SchFT J₁.A)) u,
      v.IsCart) ∧
    (∃ v : Along (pointsCell I.P I.Q) (pointsCell I₁.P I₁.Q) u, v.IsCart) := by
  have ht : cJ.Comm (SFT.Cart.base u) I.t I₁.t := by
    rw [SFT.hom_base I.t, SFT.hom_base I₁.t]
    exact SFT.Cart.comm_toBase cJ
  have hK := isCart_plusAlong (isCart_plusAlong (Along.isCart_singleCart cO)
    (Along.isCart_singleCart cA)) (Along.isCart_singleCart (SFT.Cart.base u))
  have hmap : (plusAlong (plusAlong (plusAlong (Along.singleCart cO) (Along.singleCart cA))
      (Along.singleCart (SFT.Cart.base u))) (Along.singleCart (SFT.Cart.base u))).Comm
      (plusAlong (Along.singleCart cC) (Along.singleCart cJ)) I.map I₁.map :=
    comm_plusAlong_desc (comm_plusAlong_desc (comm_plusAlong_desc
      (comm_plusAlong_lift (comm_sub (Along.comm_singleCart (hr true))
        (Along.comm_singleCart (hr false))) (comm_zero _ _))
      (comm_plusAlong_lift (Along.comm_singleCart hb) (comm_neg (Along.comm_singleCart hk))))
      (comm_plusAlong_lift (Along.comm_singleCart hQ) (comm_neg (Along.comm_singleCart hjQ))))
      (comm_plusAlong_lift (Along.comm_singleCart hP) (comm_neg (Along.comm_singleCart hjP)))
  have hcon : (plusAlong (Along.singleCart cC) (Along.singleCart cJ)).Comm
      (Along.singleCart cC) I.contract I₁.contract :=
    comm_plusAlong_desc (Along.comm_id _)
      ((Along.comm_singleCart ht).comp (Along.comm_singleCart hP))
  have hcone := (comm_plusAlong_inl (plusAlong (plusAlong (Along.singleCart cO)
    (Along.singleCart cA)) (Along.singleCart (SFT.Cart.base u)))
    (Along.singleCart (SFT.Cart.base u))).comp (hmap.comp hcon)
  have hpts : (Along.singleCart (SFT.Cart.base u)).Comm (Along.singleCart cC)
      (Cell.singleMap I.Q - Cell.singleMap I.P) (Cell.singleMap I₁.Q - Cell.singleMap I₁.P) :=
    comm_sub (Along.comm_singleCart hQ) (Along.comm_singleCart hP)
  exact ⟨⟨_, hK⟩, ⟨_, Along.IsCart.cone hK (Along.isCart_singleCart cC) hcone⟩,
    ⟨_, Along.IsCart.cone (Along.isCart_singleCart _) (Along.isCart_singleCart cC) hpts⟩⟩

/-- **The incidence spread with its frames** (I.5 of piece I; C2.16a–19 of #2721, oai-miner on
#3672: the frames of the incidence source, the reduced cone and the pointed cone on one principal
open; trperiod 1098–1102 and 1145–1155, generically and then a shrink). Every plane configuration
over a Hall `H`, at a mark `s`, has a function `r` not vanishing at `s` such that over every `J`
with a pass to `H` sending the base mark to `s` and inverting `r` there is a labelled incidence
spread with the conclusions of `incidence_pass` whose three cells have frames at the base mark.

Plan of proof.
1. Let `r₀` be the function of `PlaneSpread.incidence` and `f₁ : J₁ → H` the inlet of
   `Pass.inlet_mark s r₀ hr₀`. Over `J₁` take the incidence spread `I₁` constructed in the proof
   of `PlaneSpread.incidence`: `(S.toData.pull f₁.ψ).toIncidence`.
2. Apply `incidence_frames` (CentralInputs.lean) to `I₁.O`, `I₁.A`, `I₁.C`, `I₁.cone`, `I₁.P`,
   `I₁.Q`: it gives ranks `n₀ n₁ n₂` and `t₁` with `J₁.eval J₁.zero t₁ ≠ 0`. Write
   `t₁ * f₁.ψ r₀ ^ m = f₁.ψ a₁` (`IsLocalization.Away.surj`) and take `r := r₀ * a₁`.
3. Given `p : J → H` with `p.lift J.zero = s` and `p.ψ r` a unit, factor `p = f₁.comp g` with
   `g` pointed (`Pass.factor_at`), so that `g.ψ t₁` is a unit. Take
   `I := (S.toData.pull p.ψ).toIncidence`, which satisfies `IncidenceLinks` as in the proof of
   `PlaneSpread.incidence`. Its cells are cartesian over those of `I₁` along `Sp.map g.ψ`: `O`
   and `A` are sigmas of copies of the base, `C` is a base change of a base change (pasting of
   pullbacks), and the cone and the pointed cone are built from these with the same maps. These
   cartesian `Cell.Along` maps are the hypotheses of the three parts of `incidence_frames`, which
   give the six bases. -/
theorem PlaneSpread.incidence_frames_pass {H : Hall} {s : H.Mark}
    (S : PlaneSpread H.A (H.loc s).toRingHom) :
    ∃ r : H.A, H.loc s r ≠ 0 ∧ ∀ (J : Hall) (p : Pass J H), p.lift J.zero = s →
      IsUnit (p.ψ r) → ∃ I c l z eo ea, S.IncidenceLinks p I c l z eo ea ∧ I.HasFrames := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  obtain ⟨r₀, hr₀, hgood⟩ := S.toData.exists_good _ S.generic (PlaneSpread.Spread.good S)
  obtain ⟨J₁, f₁, hf₁, hs₁⟩ := Pass.inlet_mark s r₀ hr₀
  have hcomp₁ : (J₁.loc J₁.zero).toRingHom.comp f₁.ψ = (H.loc s).toRingHom := by
    ext a
    rw [← hs₁, f₁.loc_lift]
    rfl
  -- The incidence spread `I₁` over `J₁`.
  have hD₁ : ∀ t, (S.toData.pull f₁.ψ).Good t := fun t =>
    S.toData.good_pull f₁.ψ t (hgood _ (by
      rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply]
      exact (hf₁.unit.map t.toRingHom).ne_zero))
  have hseat₁ : (Sp.map f₁.ψ).pt (J₁.seat (J₁.loc J₁.zero)) = Sp.pt (H.loc s).toRingHom := by
    change (Sp.map f₁.ψ).pt (Sp.pt (J₁.loc J₁.zero).toRingHom) = _
    rw [Sp.map_pt, Sp.toRingHom_pt, hcomp₁]
  have : PathConnectedSpace ((S.toData.pull f₁.ψ).C.pt (J₁.seat (J₁.loc J₁.zero))) :=
    ((S.C.cart (Sp.map f₁.ψ)).ptHomeo hseat₁).symm.pathConnectedSpace
  have : Smooth (S.toData.pull f₁.ψ).C.π := (S.C.cart (Sp.map f₁.ψ)).smooth_π
  have : IsProjective (S.toData.pull f₁.ψ).C.π :=
    IsProjective.of_isPullback (S.C.cart (Sp.map f₁.ψ)).pb inferInstance
  have : IsProjective (S.toData.pull f₁.ψ).L.π :=
    IsProjective.of_isPullback (S.L.cart (Sp.map f₁.ψ)).pb inferInstance
  obtain ⟨n₀, n₁, n₂, t₁, ht₁, frames⟩ :=
    incidence_frames ((S.toData.pull f₁.ψ).toIncidence hD₁).cone
      ((S.toData.pull f₁.ψ).toIncidence hD₁).P ((S.toData.pull f₁.ψ).toIncidence hD₁).Q
  -- Clear the denominator of `t₁`.
  obtain ⟨m, a₁, ha₁⟩ : ∃ (m : ℕ) (a₁ : H.A), t₁ * f₁.ψ r₀ ^ m = f₁.ψ a₁ := by
    let := f₁.ψ.toAlgebra
    have : IsLocalization.Away r₀ J₁.A := hf₁.away
    exact IsLocalization.Away.surj r₀ t₁
  have hx : ∀ a, (J₁.loc J₁.zero).toRingHom (f₁.ψ a) = (H.loc s).toRingHom a :=
    fun a => RingHom.congr_fun hcomp₁ a
  have hr : (H.loc s).toRingHom (r₀ * a₁) ≠ 0 := by
    rw [map_mul, ← hx a₁, ← ha₁, map_mul, map_pow, hx r₀]
    exact mul_ne_zero hr₀ (mul_ne_zero ht₁ (pow_ne_zero _ hr₀))
  refine ⟨r₀ * a₁, hr, fun J p hp hu => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  -- Factor `p` through the inlet `f₁`.
  obtain ⟨g, hg0, rfl⟩ := Pass.factor_at hf₁ p J.zero J₁.zero (hs₁.trans hp.symm) hu.1
  have hunit : IsUnit (g.ψ t₁) := by
    have h := hu.2
    change IsUnit (g.ψ (f₁.ψ a₁)) at h
    rw [← ha₁, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  obtain ⟨fr₀, fr₁, fr₂⟩ := frames g hunit
  -- The incidence spread `I` over `J`: the base change of the data of `I₁` along `g`.
  have hD₂ : ∀ t, ((S.toData.pull f₁.ψ).pull g.ψ).Good t := fun t =>
    (S.toData.pull f₁.ψ).good_pull g.ψ t (hD₁ _)
  have hseat₂ : (Sp.map g.ψ).pt (J.seat (J.loc J.zero)) = J₁.seat (J₁.loc J₁.zero) := by
    change (Sp.map g.ψ).pt (Sp.pt (J.loc J.zero).toRingHom) = Sp.pt (J₁.loc J₁.zero).toRingHom
    rw [Sp.map_pt, Sp.toRingHom_pt]
    congr 1
    ext a
    rw [← hg0, g.loc_lift]
    rfl
  have : PathConnectedSpace (((S.toData.pull f₁.ψ).pull g.ψ).C.pt (J.seat (J.loc J.zero))) :=
    (((S.toData.pull f₁.ψ).C.cart (Sp.map g.ψ)).ptHomeo hseat₂).symm.pathConnectedSpace
  have : Smooth ((S.toData.pull f₁.ψ).pull g.ψ).C.π :=
    ((S.toData.pull f₁.ψ).C.cart (Sp.map g.ψ)).smooth_π
  have : IsProjective ((S.toData.pull f₁.ψ).pull g.ψ).C.π :=
    IsProjective.of_isPullback ((S.toData.pull f₁.ψ).C.cart (Sp.map g.ψ)).pb inferInstance
  have : IsProjective ((S.toData.pull f₁.ψ).pull g.ψ).L.π :=
    IsProjective.of_isPullback ((S.toData.pull f₁.ψ).L.cart (Sp.map g.ψ)).pb inferInstance
  have e : Sp.map g.ψ ≫ Sp.map f₁.ψ = Sp.map (f₁.comp g).ψ := (Sp.map_comp g.ψ f₁.ψ).symm
  -- The cells of `I` are cartesian over those of `I₁`.
  obtain ⟨cO, hcO⟩ := exists_sigmaCart (Sp.map g.ψ) S.o
  obtain ⟨cA, hcA⟩ := exists_sigmaCart (Sp.map g.ψ) S.a
  obtain ⟨⟨uK, huK⟩, ⟨uC, huC⟩, ⟨uP, huP⟩⟩ := IncidenceSpread.exists_along
    (((S.toData.pull f₁.ψ).pull g.ψ).toIncidence hD₂) ((S.toData.pull f₁.ψ).toIncidence hD₁)
    cO cA ((S.toData.pull f₁.ψ).C.cart (Sp.map g.ψ)) ((S.toData.pull f₁.ψ).L.cart (Sp.map g.ψ))
    (fun z => comm_sigmaDesc hcO _ fun _ => (SFT.Cart.base _).comm_liftMap _ _)
    (comm_sigmaDesc hcA _ fun _ => (SFT.Cart.base _).comm_liftMap _ _)
    (comm_sigmaDesc hcA _ fun _ => (SFT.Cart.base _).comm_liftMap _ _)
    ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _)
    ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _)
  refine ⟨((S.toData.pull f₁.ψ).pull g.ψ).toIncidence hD₂,
    (((S.toData.pull f₁.ψ).C.cart (Sp.map g.ψ)).comp (S.C.cart (Sp.map f₁.ψ))).cast e,
    (((S.toData.pull f₁.ψ).L.cart (Sp.map g.ψ)).comp (S.L.cart (Sp.map f₁.ψ))).cast e,
    (((S.toData.pull f₁.ψ).Z.cart (Sp.map g.ψ)).comp (S.Z.cart (Sp.map f₁.ψ))).cast e,
    Limits.Sigma.ι (fun _ : S.o => SFT.base (Sp J.A)),
    Limits.Sigma.ι (fun _ : S.a => SFT.base (Sp J.A)),
    ⟨comm_base_trans e ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _),
      comm_base_trans e ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _),
      comm_base_trans e ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _),
      comm_base_trans e ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _),
      comm_of_eq (((SFT.comm_baseChange _ _).trans (SFT.comm_baseChange S.φ _)).cast e)
        (PlaneSpread.Spread.Data.c_π _),
      comm_of_eq (((SFT.comm_baseChange _ _).trans (SFT.comm_baseChange S.ℓ _)).cast e)
        (PlaneSpread.Spread.Data.l_π _),
      fun x => (SFT.sigmaPtHomeo _ x).bijective, fun x => (SFT.sigmaPtHomeo _ x).bijective,
      fun _ _ => comm_of_eq (comm_base_trans e ((SFT.Cart.base _).comm_liftMap _ _)
        ((SFT.Cart.base _).comm_liftMap _ _)) (Limits.Sigma.ι_comp_desc _ _),
      fun _ => comm_of_eq (comm_base_trans e ((SFT.Cart.base _).comm_liftMap _ _)
        ((SFT.Cart.base _).comm_liftMap _ _)) (Limits.Sigma.ι_comp_desc _ _),
      fun _ => comm_of_eq (comm_base_trans e ((SFT.Cart.base _).comm_liftMap _ _)
        ((SFT.Cart.base _).comm_liftMap _ _)) (Limits.Sigma.ι_comp_desc _ _)⟩,
    n₀, n₁, n₂, (fr₀ uK huK).1, (fr₀ uK huK).2, (fr₁ uC huC).1, (fr₁ uC huC).2,
    (fr₂ uP huP).1, (fr₂ uP huP).2⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative
