import SectionConjecture.LogBound.AbelianPanel.DivisionFiniteRow
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.TransportProof
import OAI.NumberTheory.Transcendence.Curves.Paths.EtalePathMap
import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB

/-!
# The lifted division row on finite Betti fibres

For #2720, relativepaths 23–53. Test both endpoint conditions of
`row_along` in Betti cohomology. A complex étale path on the upper
scheme suffices, even when the endpoint embeddings of its constants
differ. All transport matrices come from the lower marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel.DivisionTorsion

open AlgebraicGeometry CategoryTheory Module Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell Arch IteratedPeriods IteratedPeriods.Etale Curves.Paths

attribute [local irreducible] Along.pullHet

section Fibres

variable {S T : Scheme.{0}} {X : Cell (SFT S)} {Y : Cell (SFT T)} {u : T ⟶ S}

/-- The finite comparison is linear over the coefficient ring. -/
def finiteComparison [ArtinKit] (x : S.pt ℂ) (a : X.Leg (toGeomPt x))
    (N : ℕ) [NeZero N] (i : ℤ) :
    a.cell.Het (ZMod N) i ≃ₗ[ZMod N] X.HB x (ZMod N) i := by
  let F (v : a.cell.Het (ZMod N) i) := X.relEB (ZMod N) i x (a.stalk (ZMod N) i v)
  have e (v) : a.arrow.pullB (ZMod N) i (pt_idC x) (F v) =
      a.cell.EB (Sp.pt (RingHom.id ℂ)) (ZMod N) i v :=
    a.cart.relEB_stalk (s := x) v
  let φ : a.cell.Het (ZMod N) i →+ X.HB x (ZMod N) i :=
    AddMonoidHom.mk' F (by
      intro v w
      apply (a.cart.bijective_pullB (ZMod N) i (pt_idC x)).injective
      rw [e, map_add (a.arrow.pullB (ZMod N) i (pt_idC x)), e, e, map_add])
  exact LinearEquiv.ofBijective (φ.toZModLinearMap N)
    ((bijective_relEB (A := X) i N x).comp (a.stalk (ZMod N) i).bijective)

/-- Naturality of the comparison for any commuting square of legs.
The upper cell need not be the cartesian pullback of the lower one. -/
theorem finiteComparison_pull [ArtinKit] (f : Along Y X u)
    {x : S.pt ℂ} {y : T.pt ℂ} (e : u.pt y = x)
    (a : X.Leg (toGeomPt x)) (b : Y.Leg (toGeomPt y))
    (j : Along b.cell a.cell (𝟙 _)) (hj : j.base ≫ a.arrow.base = b.arrow.base ≫ f.base)
    (N : ℕ) [NeZero N] (i : ℤ) (v : a.cell.Het (ZMod N) i) :
    finiteComparison y b N i (j.pullHet (ZMod N) i v) =
      f.pullB (ZMod N) i e (finiteComparison x a N i v) := by
  subst x
  change Y.relEB (ZMod N) i y (b.cart.stalkHet (ZMod N) i (j.pullHet (ZMod N) i v)) = _
  rw [← f.fiberHet_stalk (ZMod N) i (toGeomPt y) a.cart b.cart j hj]
  exact relEB_fiber f (ZMod N) i y (a.stalk (ZMod N) i v)

private theorem leg_square (f : Along Y X u) {x : S.pt ℂ} {y : T.pt ℂ} (e : u.pt y = x)
    (a : X.Leg (toGeomPt x)) (b : Y.Leg (toGeomPt y)) :
    ∃ j : Along b.cell a.cell (𝟙 _), j.base ≫ a.arrow.base = b.arrow.base ≫ f.base := by
  subst x
  refine ⟨a.cart.lift (b.arrow.comp f) (𝟙 _) (Category.id_comp _), ?_⟩
  exact (a.cart.lift_base (b.arrow.comp f) (𝟙 _) (Category.id_comp _)).trans
    (Along.comp'_base b.arrow f _ rfl)

private abbrev complexLift (u : T ⟶ S) {x : S.pt ℂ} {y : T.pt ℂ} (e : u.pt y = x) :
    (toGeomPt x).Lift u :=
  ⟨y.hom, congrArg Scheme.pt.hom e⟩

private theorem complexLift_push (u : T ⟶ S) {x x' : S.pt ℂ} {y y' : T.pt ℂ}
    (e : u.pt y = x) (d : u.pt y' = x') (r : ComplexEtalePath y y') :
    (complexLift u e).pushPath (complexLift u d) r = mapEtalePath u e d r := by
  subst x x'
  exact OverPoint.Lift.pushPath_taut (f := u) r

end Fibres

variable {H : Hall} {ι : Type} {X : Cell (SchFT H.A)} {i : ℤ}
    {m : GeometricFamilies.Marking H ι X i} (lat : m.Lattice) [ArtinKit]
    {S : Scheme.{0}} {Y : Cell (SFT S)} {u : S ⟶ Sp H.A}

/-- The same integral lift is used on the étale and Betti sides. -/
theorem finiteComparison_tower (s : H.Mark) (f : Along Y X u)
    {x : S.pt ℂ} (e : u.pt x = H.seat (H.loc s))
    (a : X.Leg (H.port (H.loc s))) (b : Y.Leg (toGeomPt x))
    (j : Along b.cell a.cell (𝟙 _)) (hj : j.base ≫ a.arrow.base = b.arrow.base ≫ f.base)
    (l : ℕ) (d : ι) :
    finiteComparison x b (2 ^ l) i (j.pullHet (ZMod (2 ^ l)) i (towerMark lat s a d l)) =
      f.pullB (ZMod (2 ^ l)) i e
        (X.castB (H.seat (H.loc s)) i ℤ (ZMod (2 ^ l)) (integralMark lat s d)) := by
  rw [finiteComparison_pull f e a b j hj]
  exact congrArg (f.pullB (ZMod (2 ^ l)) i e)
    (relEB_etLiftZ 2 i a (integralMark lat s d) l)

/-- Pulling back the integral class before reduction gives the same result. -/
theorem finiteComparison_tower_int (s : H.Mark) (f : Along Y X u)
    {x : S.pt ℂ} (e : u.pt x = H.seat (H.loc s))
    (a : X.Leg (H.port (H.loc s))) (b : Y.Leg (toGeomPt x))
    (j : Along b.cell a.cell (𝟙 _)) (hj : j.base ≫ a.arrow.base = b.arrow.base ≫ f.base)
    (l : ℕ) (d : ι) :
    finiteComparison x b (2 ^ l) i (j.pullHet (ZMod (2 ^ l)) i (towerMark lat s a d l)) =
      Y.castB x i ℤ (ZMod (2 ^ l)) (f.pullB ℤ i e (integralMark lat s d)) :=
  (finiteComparison_tower lat s f e a b j hj l d).trans
    (f.coeffB_pullB i e (algebraMap ℤ (ZMod (2 ^ l))) (integralMark lat s d)).symm

variable [Fintype ι] [DecidableEq ι]
    {A : ArithmeticSystem 2 H ι} (ht : m.DefinesArithmeticTransport A) (hA : A.Integral)
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t))
    {κ : Type*} (c : Basis κ ℤ (X.HB (H.seat (H.loc t)) ℤ i))

include c ht in
set_option maxHeartbeats 400000 in
/-- A lifted complex route and two Betti computations supply the
boundary row. No choice of markings on the upper scheme is involved. -/
theorem row_betti (hY : LisseCohomology Y) (f : Along Y X u)
    (x y : S.pt ℂ) (ex : u.pt x = H.seat (H.loc s)) (ey : u.pt y = H.seat (H.loc t))
    (r : ComplexEtalePath x y) (hr : mapEtalePath u ex ey r = q)
    (l : ℕ) (o : ι) (fixed : ∀ d, (hA.trZ s t q).val d o = if d = o then 1 else 0)
    (z w : ι → ZMod (2 ^ l))
    (source : ∀ d, f.pullB (ZMod (2 ^ l)) i ex
        (X.castB (H.seat (H.loc s)) i ℤ (ZMod (2 ^ l)) (integralMark lat s d)) =
      z d • f.pullB (ZMod (2 ^ l)) i ex
        (X.castB (H.seat (H.loc s)) i ℤ (ZMod (2 ^ l)) (integralMark lat s o)))
    (read : Y.HB y (ZMod (2 ^ l)) i →ₗ[ZMod (2 ^ l)] ZMod (2 ^ l))
    (target : ∀ d, read (f.pullB (ZMod (2 ^ l)) i ey
      (X.castB (H.seat (H.loc t)) i ℤ (ZMod (2 ^ l)) (integralMark lat t d))) = w d)
    (one : w o = 1) :
    z = w ᵥ* (hA.trZ s t q).val.map (PadicInt.toZModPow l) := by
  let a := MetricVelocity.baseLeg X (H.seat (H.loc s))
  let b := MetricVelocity.baseLeg X (H.seat (H.loc t))
  let a' := MetricVelocity.baseLeg Y x
  let b' := MetricVelocity.baseLeg Y y
  obtain ⟨j, hj⟩ := leg_square f ex a a'
  obtain ⟨k, hk⟩ := leg_square f ey b b'
  refine row_along lat ht hA s t q a b c hY f (complexLift u ex) (complexLift u ey) r
    ((complexLift_push u ex ey r).trans hr) a' b' j hj k hk l o fixed z w ?_
    (read.comp (finiteComparison y b' (2 ^ l) i).toLinearMap) ?_ one
  · intro d
    apply (finiteComparison x a' (2 ^ l) i).injective
    rw [map_smul, finiteComparison_tower lat s f ex a a' j hj l d,
      finiteComparison_tower lat s f ex a a' j hj l o]
    exact source d
  · intro d
    change read (finiteComparison y b' (2 ^ l) i
      (k.pullHet (ZMod (2 ^ l)) i (towerMark lat t b d l))) = _
    rw [finiteComparison_tower lat t f ey b b' k hk l d]
    exact target d

end SectionConjecture.LogBound.AbelianPanel.DivisionTorsion
