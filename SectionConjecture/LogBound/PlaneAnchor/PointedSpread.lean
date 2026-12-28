import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation

/-!
# Spreading a pointed curve and its ordered sections together

In the curve construction for the ordinary diagram, the embedding at the generic
point must descend with the two given endpoints. The other labels can index
the preimages of the nodes, including the two branches in their original order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence.Spread

/-- Spread a smooth projective curve embedded in a given family, keeping
the two endpoint equations and every labelled section on the same base. -/
theorem spread_pointed_curve
    {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    (S : Tower (WithTop I)) [S.Good]
    {X : ∀ i : Scope c, SFT (S.obj i.idx)} (U : Unif S X)
    (p q : ∀ i : Scope c, SFT.base (S.obj i.idx) ⟶ X i)
    (hp : (Unif.base S c).Hom U p) (hq : (Unif.base S c).Hom U q)
    {C : SFT (S.obj ⊤)} [Smooth C.π] [IsProjective C.π]
    (j : C ⟶ X ⊤) [IsClosedImmersion j.hom]
    (P Q : SFT.base (S.obj ⊤) ⟶ C)
    (hP : P ≫ j = p ⊤) (hQ : Q ≫ j = q ⊤)
    {α : Type} [Finite α] (r : α → (SFT.base (S.obj ⊤) ⟶ C)) :
    ∀ᶠ i in stages (Scope c),
      let f := S.map (Scope.mono_idx (show i ≤ ⊤ from le_top))
      ∃ (D : SFT (S.obj i.idx)) (a : SFT.Cart f C D)
        (k : D ⟶ X i) (L R : SFT.base (S.obj i.idx) ⟶ D)
        (t : α → (SFT.base (S.obj i.idx) ⟶ D)),
        Smooth D.π ∧ IsProjective D.π ∧ IsClosedImmersion k.hom ∧
        a.Comm (U.cart (show i ≤ ⊤ from le_top)) j k ∧
        (SFT.Cart.base f).Comm a P L ∧ (SFT.Cart.base f).Comm a Q R ∧
        (∀ x, (SFT.Cart.base f).Comm a (r x) (t x)) ∧
        L ≫ k = p i ∧ R ≫ k = q i := by
  obtain ⟨e, he, D, ⟨UD⟩⟩ := (spread_obj_from S C (.mk) c).exists
  -- Restrict only after all the sections and the embedding have descended.
  obtain ⟨f, hf, ⟨k, hk⟩, ⟨L, hL⟩, ⟨R, hR⟩, hr⟩ :=
    ((UD.spread_hom (U.res he) j).and (((Unif.base S e).spread_hom UD P).and
      (((Unif.base S e).spread_hom UD Q).and
        (From.all fun x => (Unif.base S e).spread_hom UD (r x))))).exists
  have hs := (UD.res hf).spread @Smooth (inferInstanceAs (Smooth C.π))
  have ht := (UD.res hf).spread @IsProjective (inferInstanceAs (IsProjective C.π))
  have hc := hk.spread @IsClosedImmersion (inferInstanceAs (IsClosedImmersion j.hom))
  have hl := (hL.comp hk).eq ((hp.res he).res hf) hP
  have hu := (hR.comp hk).eq ((hq.res he).res hf) hQ
  obtain ⟨g, hg, h⟩ := (hs.and (ht.and (hc.and (hl.and hu)))).from_scope.exists
  refine eventually_stages.mpr ⟨_, Scope.of_ne_top g ((he.trans hf).trans hg), ?_⟩
  intro i hi
  let a : Scope g := ⟨i.idx, hi⟩
  let b := a.up hg
  obtain ⟨s, t, m, l, u⟩ := h a
  refine ⟨_, (UD.res hf).cart (le_top : b ≤ _), k.val b, L.val b, R.val b,
    fun x => (hr x).choose.val b, s, t, m, hk.comm (le_top : b ≤ _),
    hL.comm (le_top : b ≤ _), hR.comm (le_top : b ≤ _), ?_, l, u⟩
  exact fun x => (hr x).choose_spec.comm (le_top : b ≤ _)

end SectionConjecture.LogBound.PlaneAnchor
