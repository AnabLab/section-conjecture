import SectionConjecture.Standard.Jacobian

/-!
# The Picard-supported Abel map after base change

For the Abel tests in Lemma 9.3 (`lem:fibre`), compute the divisor class of the Abel
morphism after a field extension. The normalized diagonal-minus-section family is
sliced along a Cartesian square over the extension of spectra.
-/

namespace SectionConjecture.PicBaseChange

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

section Cart

variable {k K : Type} [Field k] [Field K] {i : Sp K ⟶ Sp k} {Y : SchFT k} {Y' : SchFT K}

/-- The `K`-point of the base change `Y'` given by an `i`-point of `Y`. -/
noncomputable def cartLift (c : SFT.Cart i Y' Y) (t : Over.mk i ⟶ PicCore.over Y) :
    star K ⟶ Y' :=
  have hw : t.left ≫ Y.π = 𝟙 (Sp K) ≫ i := (Over.w t).trans (Category.id_comp i).symm
  ⟨c.pb.lift _ _ hw, c.pb.lift_snd ..⟩

/-- Projecting a Cartesian lift recovers the given point. -/
lemma cartPoint_cartLift (c : SFT.Cart i Y' Y) (t : Over.mk i ⟶ PicCore.over Y) :
    cartPoint c (cartLift c t) = t :=
  Over.OverMorphism.ext (c.pb.lift_fst ..)

/-- The base change to `Y'` of a `k`-point of `Y`. -/
noncomputable def cartBase (c : SFT.Cart i Y' Y) (q : star k ⟶ Y) : star K ⟶ Y' :=
  have hw : (i ≫ q.hom) ≫ Y.π = 𝟙 (Sp K) ≫ i := by
    rw [Category.assoc, q.over]
    exact (Category.comp_id i).trans (Category.id_comp i).symm
  ⟨c.pb.lift _ _ hw, c.pb.lift_snd ..⟩

/-- The base-changed point projects to the original point. -/
lemma cartBase_hom (c : SFT.Cart i Y' Y) (q : star k ⟶ Y) :
    (cartBase c q).hom ≫ c.hom = i ≫ q.hom :=
  c.pb.lift_fst ..

/-- Lifting a point from the ground field is base change. -/
lemma cartLift_hom_eq_cartBase (c : SFT.Cart i Y' Y) {t : Over.mk i ⟶ PicCore.over Y}
    {q : star k ⟶ Y} (h : t.left = i ≫ q.hom) : (cartLift c t).hom = (cartBase c q).hom :=
  c.pb.hom_ext ((c.pb.lift_fst ..).trans (h.trans (c.pb.lift_fst ..).symm))
    ((c.pb.lift_snd ..).trans (c.pb.lift_snd ..).symm)

/-- A classifying map evaluates to the fibre of its classified family. -/
lemma onField_eq_fiber {q : star k ⟶ Y} {J₀ : AGp (Sp k)}
    {P : Lines Y (PicCore.over J₀.alg)} (r : RepresentsZero Y q J₀ P)
    (φ : PicCore.over Y ⟶ PicCore.over J₀.alg) {L : Lines Y (PicCore.over Y)}
    (hφ : specializeLine Y φ P = L) (c : SFT.Cart i Y' Y) (t : Over.mk i ⟶ PicCore.over Y) :
    r.onField c ((secOver J₀ (Over.mk i)).symm (t ≫ φ)) = fiber c t L := by
  rw [r.onField_eq, Equiv.apply_symm_apply, ← hφ, fiber_specialize]

end Cart

section Family

variable {k : Type} [Field k] {Y : SchFT k}

/-- Draft Lemma 9.3 (`lem:fibre`), after an arbitrary base change: the Abel morphism
`φ : Y → Pic⁰_Y` based at `q` (a genuine Picard scheme morphism, from `r.universal`) sends an
`i`-point `t` of `Y` to the class of `t − q` on the base change `Y'`. -/
theorem exists_onField_abel_cart [Smooth Y.π] [IsSeparated Y.π] [GeometricallyConnected Y.π]
    (q : star k ⟶ Y) (hd : ∀ z, Y.π.rdim z = 1) {J₀ : AGp (Sp k)}
    {P : Lines Y (PicCore.over J₀.alg)} (r : RepresentsZero Y q J₀ P) :
    ∃ φ : PicCore.over Y ⟶ PicCore.over J₀.alg,
      ∀ {K : Type} [Field K] {i : Sp K ⟶ Sp k} {Y' : SchFT K} (c : SFT.Cart i Y' Y)
        (reg : ∀ z, IsRegularLocalRing (Y'.X.Os z)) [IsIntegral Y'.X]
        [AlgebraicGeometry.IsNoetherian Y'.X] (t : Over.mk i ⟶ PicCore.over Y)
        (q' : star K ⟶ Y'), q'.hom ≫ c.hom = i ≫ q.hom → ∀ a b : Y'.X.PrimeDiv,
        a.val = (cartLift c t).hom (⊥ : PrimeSpectrum K) →
        b.val = q'.hom (⊥ : PrimeSpectrum K) →
        r.onField c ((secOver J₀ (Over.mk i)).symm (t ≫ φ)) =
          Scheme.WeilDiv.toPic reg (Finsupp.single a 1 - Finsupp.single b 1) := by
  obtain ⟨L, hL, hbase, hslice⟩ := exists_abelFamily_cart q hd
  obtain ⟨φ, hφ, -⟩ := r.universal L hL hbase
  refine ⟨φ, ?_⟩
  intro K _ i Y' c reg _ _ t q' hq a b ha hb
  rw [onField_eq_fiber r φ hφ c t, ← cartPoint_cartLift c t]
  exact hslice c reg (cartLift c t) q' hq a b ha hb

end Family

end SectionConjecture.PicBaseChange
