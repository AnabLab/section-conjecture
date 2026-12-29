import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
import OAI.NumberTheory.Transcendence.Geo.Betti.CellCoprod
import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# The singular fibre as the cone of ordered branch differences

Let `π : N ⟶ Z` be the normalization of a singular curve, `E` the locus of nodes and `B` the locus
of branches, which consists of two labelled copies of `E`. The difference of the two maps
`E ⟶ B ⟶ N` is a morphism of cells `f` with `f ≫ π = 0`. We prove that the induced map
`cone f ⟶ Z` is an isomorphism on Betti cohomology, in every degree, with coefficients in any ring
and at every complex point of the base (C2.16–17 of the plan on issue #2721).

The proof works with singular cochains. Proper excision gives a homotopy cartesian square of
cochains on `Z`, `E`, `N` and `B`. As `B` is two copies of `E`, the sequence
`0 ⟶ C(E) ⟶ C(B) ⟶ C(E) ⟶ 0`, given by the pullback along `q` and by the difference of the
restrictions to the two branches, is exact. Pasting gives a fibre sequence
`C(Z) ⟶ C(N) ⟶ C(E)`, and the cochains on `cone f` are the fibre of the second map.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace NormalizationAugmentation

open Function

section Complexes

variable {A B C D G : Cx} {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D} {g : D ⟶ₖ G}

/-- If `B ⟶ D ⟶ G` is a fibre sequence, then a homotopy cartesian square over `B ⟶ D` gives a
fibre sequence `A ⟶ C ⟶ G`, whose second map `k` is the composite `C ⟶ D ⟶ G`. -/
theorem fiberSeq_of_isCart (m : Cx.IsCart t l r b) (hr : g.comp r = 0)
    (s : Cx.FiberSeq r g (.ofEq hr)) {k : C ⟶ₖ G} (hk : g.comp b = k) (hl : k.comp l = 0) :
    Cx.FiberSeq l k (.ofEq hl) := by
  subst hk
  have c : Cx.IsCart (Cx.fiber.lift l (.ofEq hl)) t (Cx.fiber.Triple.right (f := b) (g := g) rfl)
      (Cx.fiber.lift r (.ofEq hr)) := by
    refine Cx.IsCart.cancel_right (t' := Cx.fiber.π (g.comp b)) (b' := Cx.fiber.π g) (r' := b)
      m.flip (Cx.fiber.Triple.cart rfl).flip ?_
    ext i x
    · exact (congrArg (fun u => u.f i x) m.comm).symm
    · rfl
  exact ⟨c.horiz_iff.mpr s.qiso⟩

end Complexes

section Cells

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx)

/-- The pullback along `Cell.coneDesc` is a quasi-isomorphism as soon as the cochains form a fibre
sequence. -/
theorem qiso_pull_coneDesc {X Y Z : Cell C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0)
    (hw : (Cell.pull P f).comp (Cell.pull P g) = 0)
    (s : Cx.FiberSeq (Cell.pull P g) (Cell.pull P f) (.ofEq hw)) :
    (Cell.pull P (Cell.coneDesc f g h)).Qiso := by
  have e : (Cell.cohConeIso P f).hom.comp (Cell.pull P (Cell.coneDesc f g h)) =
      Cx.fiber.lift (Cell.pull P g) (.ofEq hw) := by
    ext <;> simp [Cell.val_pull]
  refine Cx.Hom.Qiso.cancel_left (Cx.iso_qiso (Cell.cohConeIso P f)) ?_
  rw [e]
  exact s.qiso

/-- The version of `qiso_pull_coneDesc` for a difference of two arrows between single cells. -/
theorem qiso_pull_coneDesc_single {X Y Z : C} (u v : X ⟶ Y) (g : Y ⟶ Z)
    (h : (Cell.singleMap u - Cell.singleMap v) ≫ Cell.singleMap g = 0)
    (hw : (P.map u.op - P.map v.op : _ ⟶ₖ _).comp (P.map g.op) = 0)
    (s : Cx.FiberSeq (P.map g.op) (P.map u.op - P.map v.op) (.ofEq hw)) :
    (Cell.pull P (Cell.coneDesc _ _ h)).Qiso := by
  have hw' : (Cell.pull P (Cell.singleMap u - Cell.singleMap v)).comp
      (Cell.pull P (Cell.singleMap g)) = 0 := by
    change Cell.pull P (Cell.singleMap g) ≫ Cell.pull P _ = 0
    rw [← Cell.pull_comp, h, Cell.pull_zero]
  refine qiso_pull_coneDesc P _ _ h hw' ?_
  refine (Cx.FiberSeq.iff_of_qiso (Cell.cohSingleIso P Z).hom (Cell.cohSingleIso P Y).hom
    (Cell.cohSingleIso P X).hom ?_ ?_ ?_ (Cx.iso_qiso _) (Cx.iso_qiso _) (Cx.iso_qiso _)).mpr s
  · exact (Cell.cohSingleIso_naturality P g).symm
  · ext i x
    simp [Cell.val_pull]
  · intro i x
    simp

end Cells

section Branches

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (R : Type) [AddCommGroup R]

/-- If `B` is two copies of `E`, embedded by the sections `p a` of `q`, then the pullback along
`q` and the difference of the two restrictions form a short exact sequence of cochains. -/
theorem shortExact_branches (q : C(B, E)) (p : Bool → C(E, B))
    (hp : ∀ a, q.comp (p a) = .id E)
    (hb : IsHomeomorph (fun y : Σ _ : Bool, E => p y.1 y.2)) :
    Cx.ShortExact (Betti.pull R q) (Betti.pull R (p true) - Betti.pull R (p false)) := by
  have hq (a : Bool) (i : ℤ) (x : (Betti.cochain R E).E i) :
      (Betti.pull R (p a)).f i ((Betti.pull R q).f i x) = x := by
    have := congrArg (fun u => u.f i x) (Betti.pull_comp (A := R) q (p a))
    rw [hp, Betti.pull_id] at this
    exact this.symm
  have bij (i : ℤ) := Betti.bijective_pull_of_sigma R (X := fun _ : Bool => E) p hb i
  refine ⟨fun i => LeftInverse.injective (hq true i), fun i x => ⟨fun h => ?_, ?_⟩, fun i y => ?_⟩
  · have h' : (Betti.pull R (p true)).f i x = (Betti.pull R (p false)).f i x := sub_eq_zero.mp h
    refine ⟨(Betti.pull R (p false)).f i x, (bij i).injective (funext fun a => ?_)⟩
    cases a
    · exact hq false i _
    · exact (hq true i _).trans h'.symm
  · rintro ⟨y, rfl⟩
    exact sub_eq_zero.mpr ((hq true i y).trans (hq false i y).symm)
  · obtain ⟨x, hx⟩ := (bij i).surjective (fun a => if a then y else 0)
    refine ⟨x, ?_⟩
    have h1 : (Betti.pull R (p true)).f i x = y := congrFun hx true
    have h0 : (Betti.pull R (p false)).f i x = 0 := congrFun hx false
    change (Betti.pull R (p true)).f i x - (Betti.pull R (p false)).f i x = y
    rw [h1, h0, sub_zero]

end Branches

end NormalizationAugmentation

open NormalizationAugmentation in
/-- Z is the singular curve, N its normalization, E the nodes and B the branches.
In C2 take the true branch on C and the false one on J at each attachment.
In the subsequent contraction to P, Q − P uses −δ(1) on Q → P. The line term
F_J(j_Q) − F_J(j_P) is retained in the separate de Rham comparison. -/
theorem normalization_augmentation [BettiExcision]
    {S : Scheme.{0}} {Z N E B : SFT S}
    (i : E ⟶ Z) (π : N ⟶ Z) (q : B ⟶ E) (j : B ⟶ N)
    [IsClosedImmersion j.hom]
    (he : IsProperExcision i.hom π.hom)
    (hsq : q ≫ i = j ≫ π)
    (hc : π.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom)
    (p : Bool → (E ⟶ B)) (hp : ∀ a, p a ≫ q = 𝟙 E)
    (hb : ∀ x : S.pt ℂ,
      IsHomeomorph (fun y : Σ _ : Bool, E.pt x => (p y.1).an x y.2)) :
    let f := Cell.singleMap (p true ≫ j) - Cell.singleMap (p false ≫ j)
    ∃ h : f ≫ Cell.singleMap π = 0,
      ∀ (x : S.pt ℂ) (R : Type) [Ring R] (n : ℤ),
        Function.Bijective (Cell.pullB x R n (Cell.coneDesc f (Cell.singleMap π) h)) := by
  intro f
  have ha (a : Bool) : (p a ≫ j) ≫ π = i := by
    rw [Category.assoc, ← hsq, ← Category.assoc, hp, Category.id_comp]
  have h : f ≫ Cell.singleMap π = 0 := by
    simp only [f, Preadditive.sub_comp, ← Cell.singleMap_comp, ha, sub_self]
  refine ⟨h, fun x R _ n => ?_⟩
  have m := BettiExcision.proper x R i π q j he hsq hc
  have s := shortExact_branches R (q.an x) (fun a => (p a).an x)
    (fun a => by rw [← SFT.comp_an, hp, SFT.id_an]) (hb x)
  have hd : (Betti.pull R ((p true).an x) - Betti.pull R ((p false).an x)).comp
      (Betti.pull R (j.an x)) =
      Betti.pull R ((p true ≫ j).an x) - Betti.pull R ((p false ≫ j).an x) := by
    rw [SFT.comp_an, SFT.comp_an, Betti.pull_comp, Betti.pull_comp]
    rfl
  have hw : (Betti.pull R ((p true ≫ j).an x) - Betti.pull R ((p false ≫ j).an x)).comp
      (Betti.pull R (π.an x)) = 0 := by
    have e (a : Bool) : (Betti.pull R ((p a ≫ j).an x)).comp (Betti.pull R (π.an x)) =
        Betti.pull R (i.an x) := by
      rw [← Betti.pull_comp, ← SFT.comp_an, ha]
    change (Betti.pull R ((p true ≫ j).an x)).comp (Betti.pull R (π.an x)) -
      (Betti.pull R ((p false ≫ j).an x)).comp (Betti.pull R (π.an x)) = 0
    rw [e, e, sub_self]
  have F : Cx.FiberSeq (Betti.pull R (π.an x))
      (Betti.pull R ((p true ≫ j).an x) - Betti.pull R ((p false ≫ j).an x)) (.ofEq hw) :=
    fiberSeq_of_isCart m s.comp_eq_zero s.fiberSeq hd hw
  exact qiso_pull_coneDesc_single (Betti.via (SFT.anFunctor x) R) _ _ π h hw F n

end SectionConjecture.LogBound.PlaneAnchor.Relative
