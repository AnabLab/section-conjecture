import SectionConjecture.Standard.PicardComparison.Tower

/-!
# Comparing two routes around a square of base changes

The curve and its Jacobian use the same comparison of iterated pullbacks in
Lemma 4.1, step 5 of #2313. On the curve we need the projection to the model.
On the Jacobian we need compatibility with the comparison of good models.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.PicardComparison

open SmoothProjCurve.GoodModel (pullback_obj_congr)

variable {S U V W : Scheme.{0}} {u : U ⟶ S} {v : V ⟶ U} {i : W ⟶ S} {l : V ⟶ W}
  (h : v ≫ u = l ≫ i)

/-- The comparison used by `genericFibreBaseChangeIso`. -/
def square (A : Over S) :
    (Over.pullback v).obj ((Over.pullback u).obj A) ≅
      (Over.pullback l).obj ((Over.pullback i).obj A) :=
  ((Over.pullbackComp v u).app A).symm ≪≫ eqToIso (pullback_obj_congr h A) ≪≫
    (Over.pullbackComp l i).app A

private theorem square_eq (A : Over S) :
    square h A = tower h A ≪≫ (tower (v := l) (u := i) rfl A).symm := by
  ext1
  simp [square, tower]

private theorem map_fst' {A B : Over W} (f : A ⟶ B) :
    ((Over.pullback l).map f).left ≫ pullback.fst B.hom l =
      pullback.fst A.hom l ≫ f.left := pullback.lift_fst ..

/-- The inverse identification of the extended generic fibre projects to the inverse
identification over the original field. -/
theorem square_inv_fst {A : Over S} {X : Over W} (γ : (Over.pullback i).obj A ≅ X) :
    (square h A ≪≫ (Over.pullback l).mapIso γ).inv.left ≫
      pullback.fst (pullback.snd A.hom u) v ≫ pullback.fst A.hom u =
    pullback.fst X.hom l ≫ γ.inv.left ≫ pullback.fst A.hom i := by
  simp only [square_eq, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Over.comp_left,
    Category.assoc, tower_inv_fst, tower_fst]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst A.hom i) (map_fst' (l := l) γ.inv)).trans
      (Category.assoc _ _ _))

/-- Compatibility of the two generic identifications with scalar extension of a map. -/
theorem square_comp {A B : Over S} {X : Over W} (γ : (Over.pullback i).obj A ≅ X)
    (e : X ≅ (Over.pullback i).obj B) (θ : A ≅ B)
    (hθ : (Over.pullback i).map θ.hom = γ.hom ≫ e.hom) :
    (square h A).hom ≫ (Over.pullback l).map γ.hom ≫ (Over.pullback l).map e.hom ≫
        (tower rfl B).hom =
      (Over.pullback v).map ((Over.pullback u).map θ.hom) ≫ (tower h B).hom := by
  rw [square_eq, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← Functor.map_comp_assoc,
    ← hθ, tower_naturality, tower_naturality, Iso.inv_hom_id_assoc]

variable {w : V ⟶ S} {A B : Over S}

/-- Conjugate an endomorphism by the base change of a comparison of models. -/
def transport (u : U ⟶ S) (θ : A ≅ B) (n : End ((Over.pullback u).obj A)) :
    End ((Over.pullback u).obj B) :=
  (Over.pullback u).map θ.inv ≫ n ≫ (Over.pullback u).map θ.hom

/-- Transport commutes with passage to a fibre. -/
theorem onFibre_transport (hw : v ≫ u = w) (θ : A ≅ B) (n : End ((Over.pullback u).obj A)) :
    onFibre hw (transport u θ n) =
      (Over.pullback w).map θ.inv ≫ onFibre hw n ≫ (Over.pullback w).map θ.hom := by
  simp only [transport, onFibre, Functor.map_comp, Category.assoc, tower_naturality]
  rw [← cancel_epi (tower hw B).hom, Iso.hom_inv_id_assoc, ← tower_naturality_assoc hw θ.inv,
    Iso.hom_inv_id_assoc]

/-- The generic fibre of a transported extension under compatible identifications. -/
theorem transport_extension (hw : v ≫ u = w) (θ : A ≅ B) (n : End ((Over.pullback u).obj A))
    {Y : Over V} (γ : (Over.pullback v).obj ((Over.pullback u).obj A) ≅ Y)
    (e : Y ≅ (Over.pullback w).obj B)
    (hc : γ.hom ≫ e.hom = (Over.pullback v).map ((Over.pullback u).map θ.hom) ≫
      (tower hw B).hom) (φ : Y ⟶ Y) (hn : (Over.pullback v).map n ≫ γ.hom = γ.hom ≫ φ) :
    onFibre hw (transport u θ n) = e.inv ≫ φ ≫ e.hom := by
  rw [tower_naturality] at hc
  rw [onFibre_transport, ← cancel_epi ((Over.pullback w).mapIso θ).hom,
    Functor.mapIso_hom, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp,
    ← cancel_epi (tower hw A).hom, onFibre]
  simp only [Category.assoc, ← hc, ← reassoc_of% hc, Iso.hom_inv_id_assoc, reassoc_of% hn]

end SectionConjecture.PicardComparison
