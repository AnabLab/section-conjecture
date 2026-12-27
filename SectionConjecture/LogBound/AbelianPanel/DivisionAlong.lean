import SectionConjecture.LogBound.AbelianPanel.DivisionFibre
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Realization

/-!
# Multiplication from a division section over a change of rings

For #2720, relativepaths 23–53. A section over B dividing the original
section defines a morphism of relative cells over Spec B → Spec H.A.
The cover needs no Hall or choice of a connected component.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence Cell AGp
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {B : Type} [CommRing B]

/-- The iterated base change used in the marked fibres of the original panel. -/
abbrev divisionGroup (G : AGp (Sp H.E)) (ρ : H.A →+* B) :=
  (G.baseChange (toE H)).baseChange (Sp.map ρ)

def divisionCart (G : AGp (Sp H.E)) (ρ : H.A →+* B) :
    AGp.Cart (Sp.map (ρ.comp (algebraMap H.E H.A))) (divisionGroup G ρ) G :=
  (((G.baseChange (toE H)).cart (Sp.map ρ)).comp (G.cart (toE H))).cast
    (Sp.map_comp ρ (algebraMap H.E H.A)).symm

variable {G : AGp (Sp H.E)} (ρ : H.A →+* B)

section Section

variable (D : G.pt (Sp.pt (ρ.comp (algebraMap H.E H.A))))

/-- A B-valued point regarded as a section of the pulled-back ambient group. -/
def divisionSection : SFT.base (Sp B) ⟶ (divisionGroup G ρ).alg where
  hom := (divisionCart G ρ).alg.pb.lift D.val.hom (𝟙 _) (by
    rw [Category.id_comp]
    exact congrArg Scheme.pt.hom D.property)
  «over» := (divisionCart G ρ).alg.pb.lift_snd _ _ _

lemma divisionSection_cart :
    (divisionSection ρ D).hom ≫ (divisionCart G ρ).alg.hom = D.val.hom :=
  (divisionCart G ρ).alg.pb.lift_fst _ _ _

def divisionMarks : Option Unit → (SFT.base (Sp B) ⟶ (divisionGroup G ρ).alg)
  | none => divisionSection ρ (0 : G.pt (Sp.pt (ρ.comp (algebraMap H.E H.A))))
  | some _ => divisionSection ρ D

abbrev divisionCell := TwoMarks.cell (divisionMarks ρ D)

lemma divisionSection_mul (N : ℕ) :
    divisionSection ρ D ≫ (N • 𝟙 (divisionGroup G ρ)).alg = divisionSection ρ (N • D) := by
  have hc : (divisionCart G ρ).Comm (divisionCart G ρ)
      (N • 𝟙 (divisionGroup G ρ)) (N • 𝟙 G) := by
    apply AGp.Cart.comm_of_pt
    intro R _ s x
    exact map_nsmul ((divisionCart G ρ).pt rfl) N x
  apply (divisionCart G ρ).alg.hom_ext
  rw [SFT.comp_hom, Category.assoc, hc.alg.eq, ← Category.assoc, divisionSection_cart,
    divisionSection_cart]
  exact congrArg Scheme.pt.hom (AGp.alg_val (N • 𝟙 G) D)

/-- A smooth projective ambient variety suffices for the relative cell. -/
lemma divisionCell_compatible (h : G.AbVar) : Compatible (divisionCell ρ D) := by
  have hs : Smooth (divisionGroup G ρ).alg.π := by
    have := smooth_overHall G h.toGood
    change Smooth (pullback.snd (overHall G).π (Sp.map ρ))
    infer_instance
  have hp : IsProjective (divisionGroup G ρ).alg.π :=
    .of_isPullback ((overHall G).cart (Sp.map ρ)).pb (projective_overHall G h)
  refine ⟨Cell.cone (Cell.singleZ
    (FreeAbelianGroup.of (SnPair.compactMap (divisionMarks ρ D (some ()))) -
      FreeAbelianGroup.of (SnPair.compactMap (divisionMarks ρ D none)))),
    ⟨mapConeZIso _ _ ≪≫ eqToIso ?_⟩⟩
  simp [ZArrow.mapZ_of]
  rfl

/-- The hypothesis for transport along the lifted étale route. Smoothness
over the rationals is only needed here, not to define the morphism. -/
lemma divisionCell_lisse [Algebra ℚ B] [Algebra.Smooth ℚ B] (h : G.AbVar) :
    IteratedPeriods.Etale.LisseCohomology (divisionCell ρ D) := by
  have := BettiMarkingLaws.holds
  have := IteratedPeriods.Etale.CohomologyTheory.holds
  exact (IteratedPeriods.Etale.CohomologyTheory.sound _
    (BettiMarkingLaws.solid (divisionCell_compatible ρ D h))).toLisseCohomology

end Section

variable (Y : G.pt (Sp.pt (algebraMap H.E H.A)))

private lemma divisionSection_field (Z : G.pt (Sp.pt (algebraMap H.E H.A)))
    (i : Option Unit) (hi : abelianMarks Y i = sectionOf G Z) :
    divisionSection ρ (G.map ρ (Sp.pt_map _ ρ) Z) = fieldMarks Y ρ i := by
  apply (divisionCart G ρ).alg.hom_ext
  rw [divisionSection_cart, AGp.val_map, Scheme.pt.hom_map]
  have eq := (fieldMarks_comm Y ρ i).eq
  rw [SFT.Cart.base_hom, hi] at eq
  change _ = (fieldMarks Y ρ i).hom ≫
    ((overHall G).cart (Sp.map ρ)).hom ≫ (G.alg.cart (toE H)).hom
  rw [← Category.assoc, eq, Category.assoc]
  exact congrArg (Sp.map ρ ≫ ·) (pullback.lift_fst ..).symm

variable (N : ℕ) (D : G.pt (Sp.pt (ρ.comp (algebraMap H.E H.A))))
    (hD : N • D = G.map ρ (Sp.pt_map _ ρ) Y)

include hD in
lemma divisionMarks_mul (i : Option Unit) :
    divisionMarks ρ D i ≫ (N • 𝟙 (divisionGroup G ρ)).alg = fieldMarks Y ρ i := by
  cases i with
  | none =>
    rw [divisionMarks, divisionSection_mul, smul_zero]
    simpa only [map_zero] using divisionSection_field ρ Y 0 none rfl
  | some i =>
    rw [divisionMarks, divisionSection_mul, hD]
    exact divisionSection_field ρ Y Y (some i) rfl

/-- The map of two-section cones over B, before composing with base change. -/
def divisionLocalMap : divisionCell ρ D ⟶ TwoMarks.cell (fieldMarks Y ρ) :=
  TwoMarks.mapSections (N • 𝟙 (divisionGroup G ρ)).alg (divisionMarks_mul ρ Y N D hD)

/-- The geometric morphism required by transport on the division cover. -/
def divisionAlong : Along (divisionCell ρ D) (relative Y) (Sp.map ρ) :=
  (fieldAlong Y ρ).lcomp (divisionLocalMap ρ Y N D hD)

variable {s : (Sp B).pt ℂ} {t : (Sp H.A).pt ℂ} (e : (Sp.map ρ).pt s = t)
    (R : Type) [CommRing R]

lemma divisionAlong_boundary (r : R) :
    (divisionAlong ρ Y N D hD).pullB R 1 e
        (δB t R (TwoMarks.diff (abelianMarks Y)) (show (0 : ℤ) + 1 = 1 from rfl)
          (unitB t R r)) =
      δB s R (TwoMarks.diff (divisionMarks ρ D)) (show (0 : ℤ) + 1 = 1 from rfl)
        (unitB s R r) := by
  let a := δB t R (TwoMarks.diff (abelianMarks Y)) (show (0 : ℤ) + 1 = 1 from rfl)
    (unitB t R r)
  refine (Along.pullB_lcomp R 1 e (fieldAlong Y ρ) (divisionLocalMap ρ Y N D hD) a).trans ?_
  refine (congrArg (pullB s R 1 (divisionLocalMap ρ Y N D hD))
    (TwoMarks.pullB_boundary _ (fieldMarks_comm Y ρ) R e r)).trans ?_
  unfold divisionLocalMap TwoMarks.mapSections pullB δB
  rw [← δS_pullS, pullS_id, LinearMap.id_apply]

/-- Restriction to the ambient group is multiplication by N after base change. -/
lemma divisionAlong_restrictB [ExpTheory] (h : G.Good) (a : (relative Y).HB t R 1) :
    pullB s R 1 (inCone (TwoMarks.diff (divisionMarks ρ D)))
        ((divisionAlong ρ Y N D hD).pullB R 1 e a) =
      N • (Along.singleCart ((overHall G).cart (Sp.map ρ))).pullB R 1 e
        (pullB t R 1 (inCone (TwoMarks.diff (abelianMarks Y))) a) := by
  have := (h.of_cart (divisionCart G ρ)).connected s
  have comm (b : (TwoMarks.cell (fieldMarks Y ρ)).HB s R 1) :
      pullB s R 1 (inCone (TwoMarks.diff (divisionMarks ρ D)))
          (pullB s R 1 (divisionLocalMap ρ Y N D hD) b) =
        N • pullB s R 1 (inCone (TwoMarks.diff (fieldMarks Y ρ))) b := by
    rw [divisionLocalMap, TwoMarks.restrict_mapSections]
    exact TwoMarks.pullB_nsmul (G := divisionGroup G ρ) (s := s) N _
  rw [divisionAlong, Along.pullB_lcomp, comm]
  exact congrArg (N • ·) ((Along.comm_inCone _ _ _ _
    (TwoMarks.comm_diff _ (fieldMarks_comm Y ρ))).pullB R 1 e a)

/-- After reduction modulo the division order, every pulled-back class
is a multiple of the pullback of the original boundary class. -/
lemma divisionAlong_mod [ExpTheory] (h : G.Good) (a : (relative Y).HB t (ZMod N) 1) :
    ∃ r : ZMod N, (divisionAlong ρ Y N D hD).pullB (ZMod N) 1 e a =
      r • (divisionAlong ρ Y N D hD).pullB (ZMod N) 1 e
        (δB t (ZMod N) (TwoMarks.diff (abelianMarks Y)) (show (0 : ℤ) + 1 = 1 from rfl)
          (unitB t (ZMod N) 1)) := by
  have hz : pullB s (ZMod N) 1 (inCone (TwoMarks.diff (divisionMarks ρ D)))
      ((divisionAlong ρ Y N D hD).pullB (ZMod N) 1 e a) = 0 := by
    rw [divisionAlong_restrictB ρ Y N D hD e (ZMod N) h, ← Nat.cast_smul_eq_nsmul (ZMod N),
      ZMod.natCast_self, zero_smul]
  have ex := exact_δS_pullS (SFT.anFunctor s) (ZMod N) (TwoMarks.diff (divisionMarks ρ D))
    (show (0 : ℤ) + 1 = 1 from rfl)
  obtain ⟨z, he⟩ := (ex _).mp hz
  obtain ⟨r, rfl⟩ := (unitB s (ZMod N)).surjective z
  refine ⟨r, ?_⟩
  rw [divisionAlong_boundary, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  exact he.symm

/-- When the auxiliary path has the same image displacement as the
division path, its reading is the coefficient of the original boundary. -/
lemma divisionAlong_finite [ExpTheory] (h : G.Good)
    {T : AGp (Sp B)} {u : Option Unit → (SFT.base (Sp B) ⟶ T.alg)}
    (f : T ⟶ divisionGroup G ρ) (hu : ∀ i, u i ≫ f.alg = fieldMarks Y ρ i)
    (p : TwoMarks.Route (divisionMarks ρ D) s) (q : TwoMarks.Route u s)
    (hp : N • pathLog (G := divisionGroup G ρ) (s := s) p =
      f.d s (pathLog (G := T) (s := s) q))
    (hN : (N : R) = 0) (a : (relative Y).HB t R 1) :
    (divisionAlong ρ Y N D hD).pullB R 1 e a =
      TwoMarks.read u s R q (pullB s R 1 (TwoMarks.mapSections f.alg hu)
        ((fieldAlong Y ρ).pullB R 1 e a)) •
          (divisionAlong ρ Y N D hD).pullB R 1 e
            (δB t R (TwoMarks.diff (abelianMarks Y)) (show (0 : ℤ) + 1 = 1 from rfl)
              (unitB t R 1)) := by
  have := (h.of_cart (divisionCart G ρ)).connected s
  rw [divisionAlong_boundary, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
    divisionAlong, Along.pullB_lcomp, divisionLocalMap]
  exact TwoMarks.finite_division N (divisionMarks_mul ρ Y N D hD) f hu p q hp hN _

end SectionConjecture.LogBound.AbelianPanel
