import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.AdicTransport
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary

/-!
# The étale tower map of a continuous collapse

Let `X` and `Y` be separated schemes of finite type over two bases `S` and `T`, and let `c` be a
continuous map from the fibre of `Y` at a complex point `y` to the fibre of `X` at a complex point
`x`. This file constructs the map which `c` induces, in the opposite direction, on the towers of
étale cohomology of chosen legs of the two fibres (C2.16; point 6 of the central comparison for
issue #2721). No morphism of schemes inducing `c` is assumed.

At each finite level the étale cohomology of a leg is read in the singular cohomology of the
marked fibre (`CollapseTower.reading`). The reading is bijective by Artin comparison and commutes
with changes of coefficients, so conjugating pullback along `c` by the two readings gives a map of
towers (`CollapseTower.towerHom`). The integral statement is checked one level at a time, and the
rational one follows from it because rational classes are spanned by integral ones.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence IteratedPeriods.Etale

namespace CollapseTower

variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T} {x : S.pt ℂ} {y : T.pt ℂ}

/-- The reading of an étale class of a leg in the singular cohomology of the marked fibre. -/
def reading (l : (Cell.single X).Leg (Arch.toGeomPt x)) (R : Type) [Ring R] (i : ℤ)
    (v : l.cell.Het R i) : Betti.cohom R (X.pt x) i :=
  Cell.singleB x R i X ((Cell.single X).relEB R i x (l.stalk R i v))

variable [ArtinKit]

/-- Before the identification with ordinary cohomology, the reading is characterized by the
comparison map of the leg at the identity complex point. -/
theorem pullB_relEB (l : (Cell.single X).Leg (Arch.toGeomPt x)) (R : Type) [Ring R] (i : ℤ)
    (v : l.cell.Het R i) :
    l.arrow.pullB R i (Cell.pt_idC x) ((Cell.single X).relEB R i x (l.stalk R i v)) =
      l.cell.EB (Sp.pt (RingHom.id ℂ)) R i v :=
  l.cart.relEB_stalk (s := x) v

/-- The reading is additive. -/
theorem reading_add (l : (Cell.single X).Leg (Arch.toGeomPt x)) (R : Type) [Ring R] (i : ℤ)
    (v w : l.cell.Het R i) : reading l R i (v + w) = reading l R i v + reading l R i w := by
  refine (congrArg (Cell.singleB x R i X) ?_).trans (map_add (Cell.singleB x R i X) _ _)
  apply (l.cart.bijective_pullB R i (Cell.pt_idC x)).injective
  refine (pullB_relEB l R i (v + w)).trans ?_
  rw [map_add, map_add, pullB_relEB, pullB_relEB]

/-- The reading with finite coefficients is bijective, by Artin comparison. -/
theorem reading_bijective (l : (Cell.single X).Leg (Arch.toGeomPt x)) (M : ℕ) [NeZero M]
    (i : ℤ) : Function.Bijective (reading l (ZMod M) i) :=
  (Cell.singleB x (ZMod M) i X).bijective.comp
    ((bijective_relEB i M x).comp (l.stalk (ZMod M) i).bijective)

/-- The reading commutes with a change of coefficients. -/
theorem reading_postEX (l : (Cell.single X).Leg (Arch.toGeomPt x)) {R R' : Type} [Ring R]
    [Ring R'] (i : ℤ) (a : R →+ R') (v : l.cell.Het R i) :
    reading l R' i (l.cell.postEX (SFT.forget _) i a v) =
      (Betti.post (X.pt x) a).H i (reading l R i v) := by
  refine Eq.trans (congrArg (Cell.singleB x R' i X) ?_)
    (Cell.singleS_postS (SFT.anFunctor x) R a _)
  apply (l.cart.bijective_pullB R' i (Cell.pt_idC x)).injective
  rw [pullB_relEB, Cell.EB_post, ← pullB_relEB]
  exact l.arrow.postS_pullB i (Cell.pt_idC x) a _

omit [ArtinKit] in
/-- Pullback of singular cohomology commutes with a change of coefficients. -/
theorem post_pullH {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (c : C(P, Q))
    {R R' : Type} [Ring R] [Ring R'] (i : ℤ) (a : R →+ R') (v : Betti.cohom R Q i) :
    (Betti.post P a).H i (Betti.pullH R c i v) =
      Betti.pullH R' c i ((Betti.post Q a).H i v) := by
  rw [Betti.pullH_apply, Betti.pullH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    Betti.post_pull, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

/-- The reading with finite coefficients, as an additive equivalence. -/
def readingEquiv (l : (Cell.single X).Leg (Arch.toGeomPt x)) (M : ℕ) [NeZero M] (i : ℤ) :
    l.cell.Het (ZMod M) i ≃+ Betti.cohom (ZMod M) (X.pt x) i :=
  { Equiv.ofBijective _ (reading_bijective l M i) with
    map_add' := reading_add l (ZMod M) i }

/-- The additive equivalence is given by the reading. -/
theorem readingEquiv_apply (l : (Cell.single X).Leg (Arch.toGeomPt x)) (M : ℕ) [NeZero M]
    (i : ℤ) (v) : readingEquiv l M i v = reading l (ZMod M) i v := rfl

variable (l : (Cell.single X).Leg (Arch.toGeomPt x)) (r : (Cell.single Y).Leg (Arch.toGeomPt y))
  (c : C(Y.pt y, X.pt x)) (p : ℕ) [Fact p.Prime] (i : ℤ)

/-- The map with finite coefficients induced by `c`: pullback conjugated by the readings. -/
def level (M : ℕ) [NeZero M] : l.cell.Het (ZMod M) i →+ r.cell.Het (ZMod M) i :=
  (readingEquiv r M i).symm.toAddMonoidHom.comp
    ((Betti.pullH (ZMod M) c i).toAddMonoidHom.comp (readingEquiv l M i).toAddMonoidHom)

/-- The map with finite coefficients reads as pullback along `c`. -/
theorem reading_level (M : ℕ) [NeZero M] (v : l.cell.Het (ZMod M) i) :
    reading r (ZMod M) i (level l r c i M v) =
      Betti.pullH (ZMod M) c i (reading l (ZMod M) i v) :=
  (readingEquiv r M i).apply_symm_apply _

/-- The map of étale towers induced by `c`. -/
def towerHom : (l.cell.etTower p i).Hom (r.cell.etTower p i) where
  f b := level l r c i (p ^ b)
  comm {m n} h v := by
    apply (reading_bijective r (p ^ m) i).injective
    refine (reading_postEX r i _ _).trans ?_
    rw [reading_level, post_pullH, reading_level]
    exact congrArg _ (reading_postEX l i _ v).symm

/-- Each level of the tower map reads as pullback along `c`. -/
theorem reading_towerHom (b : ℕ) (v : l.cell.Het (ZMod (p ^ b)) i) :
    reading r (ZMod (p ^ b)) i ((towerHom l r c p i).f b v) =
      Betti.pullH (ZMod (p ^ b)) c i (reading l (ZMod (p ^ b)) i v) :=
  reading_level l r c i (p ^ b) v

/-- Pullback along `c` on the Betti cohomology of the single cells. -/
def pullCell (R : Type) [CommRing R] :
    (Cell.single X).HB x R i →ₗ[R] (Cell.single Y).HB y R i :=
  (Cell.singleB y R i Y).symm.toLinearMap ∘ₗ
    Betti.pullH R c i ∘ₗ (Cell.singleB x R i X).toLinearMap

omit [ArtinKit] in
/-- The ordinary class of a pullback along `c`. -/
theorem singleB_pullCell (R : Type) [CommRing R] (v : (Cell.single X).HB x R i) :
    Cell.singleB y R i Y (pullCell c i R v) = Betti.pullH R c i (Cell.singleB x R i X v) :=
  (Cell.singleB y R i Y).apply_symm_apply _

omit [ArtinKit] in
/-- Pullback along `c` commutes with extension of scalars from the integers. -/
theorem castB_pullCell (R : Type) [CommRing R] (v : (Cell.single X).HB x ℤ i) :
    (Cell.single Y).castB y i ℤ R (pullCell c i ℤ v) =
      pullCell c i R ((Cell.single X).castB x i ℤ R v) := by
  apply (Cell.singleB y R i Y).injective
  rw [Cell.singleB_castB, singleB_pullCell, singleB_pullCell, Cell.singleB_castB,
    Betti.extendH_pullH]

/-- The reading of the reduction of an integral class. -/
theorem reading_etLiftZ (v : (Cell.single X).HB x ℤ i) (b : ℕ) :
    reading l (ZMod (p ^ b)) i (etLiftZ p i l v b) =
      Cell.singleB x (ZMod (p ^ b)) i X ((Cell.single X).castB x i ℤ (ZMod (p ^ b)) v) :=
  congrArg _ (relEB_etLiftZ p i l v b)

/-- On integral classes the limit of the tower map is pullback along `c`. -/
theorem towerHom_lim (v : (Cell.single X).HB x ℤ i) :
    (towerHom l r c p i).lim (etLiftZ p i l v) = etLiftZ p i r (pullCell c i ℤ v) := by
  refine Deep.ATower.Lim.ext fun b => (reading_bijective r (p ^ b) i).injective ?_
  rw [Deep.ATower.Hom.lim_apply, reading_towerHom, reading_etLiftZ, reading_etLiftZ,
    castB_pullCell, singleB_pullCell]

/-- On rational classes the rationalized tower map is pullback along `c`. -/
theorem towerHom_rat (v : (Cell.single X).HB x ℚ i) :
    (towerHom l r c p i).rat (l.arrow.etLift p i (Cell.pt_idC x) v) =
      r.arrow.etLift p i (Cell.pt_idC y) (pullCell c i ℚ v) := by
  induction v using ((Cell.single X).isBaseChange_castB x i ℤ ℚ).inductionOn with
  | add _ _ a b => simp only [map_add, a, b]
  | smul _ _ ih => rw [map_smul (pullCell c i ℚ), map_smulₛₗ, map_smul, map_smulₛₗ, ih]
  | tmul v =>
    rw [cast_etLift, Deep.ATower.Hom.rat_toRat, towerHom_lim, ← castB_pullCell, cast_etLift]

end CollapseTower

/-- A continuous map between two marked fibres gives a unique map of
étale towers on the chosen legs by finite Betti comparison. Its limit
and rationalization agree with pullback in the same markings. -/
theorem collapse_tower [ArtinKit] {S T : Scheme.{0}} (X : SFT S) (Y : SFT T)
    {x : S.pt ℂ} {y : T.pt ℂ}
    (l : (Cell.single X).Leg (Arch.toGeomPt x))
    (r : (Cell.single Y).Leg (Arch.toGeomPt y))
    (c : C(Y.pt y, X.pt x)) (p : ℕ) [Fact p.Prime] :
    ∃! u : (l.cell.etTower p 1).Hom (r.cell.etTower p 1),
      (∀ (b : ℕ) (v : l.cell.Het (ZMod (p ^ b)) 1),
        Cell.singleB y (ZMod (p ^ b)) 1 Y
          ((Cell.single Y).relEB (ZMod (p ^ b)) 1 y (r.stalk _ _ (u.f b v))) =
        Betti.pullH (ZMod (p ^ b)) c 1
          (Cell.singleB x (ZMod (p ^ b)) 1 X
            ((Cell.single X).relEB (ZMod (p ^ b)) 1 x (l.stalk _ _ v)))) ∧
      (∀ v : (Cell.single X).HB x ℤ 1,
        u.lim (etLiftZ p 1 l v) = etLiftZ p 1 r
          ((Cell.singleB y ℤ 1 Y).symm (Betti.pullH ℤ c 1 (Cell.singleB x ℤ 1 X v)))) ∧
      ∀ v : (Cell.single X).HB x ℚ 1,
        u.rat (l.arrow.etLift p 1 (Cell.pt_idC x) v) =
          r.arrow.etLift p 1 (Cell.pt_idC y)
            ((Cell.singleB y ℚ 1 Y).symm (Betti.pullH ℚ c 1 (Cell.singleB x ℚ 1 X v))) := by
  refine ⟨CollapseTower.towerHom l r c p 1,
    ⟨CollapseTower.reading_towerHom l r c p 1, CollapseTower.towerHom_lim l r c p 1,
      CollapseTower.towerHom_rat l r c p 1⟩, fun u hu => ?_⟩
  refine Deep.ATower.Hom.ext fun b v =>
    (CollapseTower.reading_bijective r (p ^ b) 1).injective ?_
  exact (hu.1 b v).trans (CollapseTower.reading_towerHom l r c p 1 b v).symm

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
