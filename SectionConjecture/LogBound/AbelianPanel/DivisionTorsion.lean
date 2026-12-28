import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
import Mathlib.RingTheory.Flat.Basic

/-!
# Finite transport of an integral marking

For #2720, relativepaths 23–53. Work with arbitrary arithmetic routes,
including those obtained after changing the embedding of the constants.
The rational comparison determines the coordinates modulo torsion.
A genuine integral Betti basis at the target also gives equality of
classes in finite cohomology. For the relative abelian panel one may
use any basis supplied by `integral_log_basis` at that mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel.DivisionTorsion

open AlgebraicGeometry Module Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell Deep IteratedPeriods IteratedPeriods.Etale

variable {H : Hall} {ι : Type} {X : Cell (SchFT H.A)} {i : ℤ}
    {m : GeometricFamilies.Marking H ι X i} (lat : m.Lattice)

/-- Choose one integral lift for each marked rational column. -/
def integralMark (s : H.Mark) (j : ι) : X.HB (H.seat (H.loc s)) ℤ i :=
  ((lat s).lift j).choose

theorem cast_integralMark (s : H.Mark) (j : ι) :
    X.castB (H.seat (H.loc s)) i ℤ ℚ (integralMark lat s j) = m.b s j :=
  ((lat s).lift j).choose_spec

def towerMark (s : H.Mark) (a : X.Leg (H.port (H.loc s))) (j : ι) : a.cell.ETZ 2 i :=
  etLiftZ 2 i a (integralMark lat s j)

theorem towerMark_rat [ArtinKit] (s : H.Mark) (a : X.Leg (H.port (H.loc s))) (j : ι) :
    (a.cell.etTower 2 i).toRat (towerMark lat s a j) = m.et 2 s a j := by
  rw [towerMark, ← cast_etLift, cast_integralMark]
  rfl

/-- A basis at the target suffices. It need not be the marking. -/
theorem toRat_injective [ArtinKit] {κ : Type*} (t : H.Mark)
    (b : X.Leg (H.port (H.loc t))) (c : Basis κ ℤ (X.HB (H.seat (H.loc t)) ℤ i)) :
    Function.Injective (b.cell.etTower 2 i).toRat := by
  let : Module.Free ℤ_[2] (b.cell.ETZ 2 i) :=
    Module.Free.of_basis ((isBaseChange_etLiftZ 2 i b).basis c)
  exact Module.Flat.tensorProduct_mk_injective ℤ_[2] (b.cell.ETZ 2 i) ℚ_[2]

private theorem coeff_smul (B : ATower 2) (l : ℕ) [Module (ZMod (2 ^ l)) (B l)]
    (z : ℤ_[2]) (x : B l) : PadicInt.toZModPow l z • x = z • x := by
  change algebraMap ℤ_[2] (ZMod (2 ^ l)) z • x = _
  simpa [Algebra.algebraMap_eq_smul_one] using
    adic_smul (LinearMap.toSpanSingleton (ZMod (2 ^ l)) (B l) x).toAddMonoidHom z 1

private theorem projected_sum [Fintype ι] (B : ATower 2) (l : ℕ)
    [Module (ZMod (2 ^ l)) (B l)] (w : ι → B.Lim) (z : ι → ℤ_[2]) :
    B.proj l (∑ j, z j • w j) = ∑ j, PadicInt.toZModPow l (z j) • w j l := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ATower.proj_apply, coeff_smul]

private theorem trZ_entry [DecidableEq ι] [Fintype ι]
    {A : ArithmeticSystem 2 H ι} (hA : A.Integral)
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t)) (k j : ι) :
    algebraMap ℤ_[2] ℚ_[2] ((hA.trZ s t q).val k j) = (A.tr s t q).val k j :=
  congrArg (fun M : GL ι ℚ_[2] => M.val k j) (hA.up_trZ s t q)

/-- Compare sums before specializing the tower to the étale complex. -/
private theorem rat_combination [Fintype ι] (C : ATower 2)
    (v : ι → C.Lim) (w : ι → C.Rat) (z : ι → ℤ_[2]) (r : ι → ℚ_[2])
    (hv : ∀ k, C.toRat (v k) = w k)
    (hz : ∀ k, algebraMap ℤ_[2] ℚ_[2] (z k) = r k) :
    C.toRat (∑ k, z k • v k) = ∑ k, r k • w k := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, hv k, ← hz k, IsScalarTower.algebraMap_smul]

private theorem rat_column_of_lifts [Fintype ι] {B C : ATower 2}
    (F : B.Hom C) (u : B.Lim) (x : B.Rat)
    (v : ι → C.Lim) (w : ι → C.Rat) (z : ι → ℤ_[2]) (r : ι → ℚ_[2])
    (hu : B.toRat u = x) (hv : ∀ k, C.toRat (v k) = w k)
    (hz : ∀ k, algebraMap ℤ_[2] ℚ_[2] (z k) = r k)
    (h : F.rat x = ∑ k, r k • w k) :
    C.toRat (F.lim u) = C.toRat (∑ k, z k • v k) :=
  (F.rat_toRat u).symm.trans ((congrArg F.rat hu).trans
    (h.trans (rat_combination C v w z r hv hz).symm))

variable [DecidableEq ι] [Fintype ι] [ArtinKit]
    {A : ArithmeticSystem 2 H ι} (ht : m.DefinesArithmeticTransport A) (hA : A.Integral)
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t))
    (a : X.Leg (H.port (H.loc s))) (b : X.Leg (H.port (H.loc t)))

set_option maxHeartbeats 400000 in
theorem rational_column (j : ι) :
    (b.cell.etTower 2 i).toRat
        ((ht.ready.transportTower 2 i a b q).lim (towerMark lat s a j)) =
      (b.cell.etTower 2 i).toRat
        (∑ k, (hA.trZ s t q).val k j • towerMark lat t b k) := by
  exact rat_column_of_lifts (B := a.cell.etTower 2 i) (C := b.cell.etTower 2 i)
    (ht.ready.transportTower 2 i a b q) (towerMark lat s a j) (m.et 2 s a j)
    (towerMark lat t b) (m.et 2 t b)
    (fun k => (hA.trZ s t q).val k j) (fun k => (A.tr s t q).val k j)
    (towerMark_rat lat s a j) (towerMark_rat lat t b)
    (fun k => trZ_entry hA s t q k j) (ht.tr s t q a b j)

/-- Even with torsion present, the coordinates of *any* integral tower
lifting the transported finite class are the reduced matrix column.
Take B, hB and hb from `BettiMarkingLaws.basis 2 m t b` and `lat`. -/
theorem transport_coordinates {B : Basis ι ℚ_[2] (b.cell.ET 2 i)}
    (hB : ⇑B = m.et 2 t b)
    (hb : OAI.NumberTheory.Transcendence.IntegralBasis (b.cell.etTower 2 i).toRat B)
    (l : ℕ) (j : ι) (w : b.cell.ETZ 2 i)
    (hw : w l = ht.ready.transportHet (2 ^ l) i a b q (towerMark lat s a j l)) (k : ι) :
    PadicInt.toZModPow l (hb.coords w k) =
      ((hA.trZ s t q).val.map (PadicInt.toZModPow l)) k j := by
  let v := (ht.ready.transportTower 2 i a b q).lim (towerMark lat s a j)
  have hv : hb.coords v = fun k => (hA.trZ s t q).val k j := by
    rw [hb.coords_eq_iff_sum]
    refine (rational_column lat ht hA s t q a b j).trans ?_
    simp only [map_sum, map_smul, towerMark_rat, hB]
  obtain ⟨u, hu⟩ := ht.ready.strict 2 i b l (w - v) (sub_eq_zero.mpr hw)
  have entry : hb.coords v k = (hA.trZ s t q).val k j := congrFun hv k
  rw [Matrix.map_apply, ← entry, ← sub_eq_zero, ← map_sub, ← Pi.sub_apply,
    ← map_sub, ← hu, map_nsmul, Pi.smul_apply, map_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

variable {κ : Type*} (c : Basis κ ℤ (X.HB (H.seat (H.loc t)) ℤ i))

include c

/-- The literal column law in the finite étale fibre, with no
assumption that the route is induced by a complex topological path. -/
theorem transport_column (l : ℕ) (j : ι) :
    ht.ready.transportHet (2 ^ l) i a b q (towerMark lat s a j l) =
      ∑ k, ((hA.trZ s t q).val.map (PadicInt.toZModPow l)) k j • towerMark lat t b k l := by
  have e := toRat_injective t b c (rational_column lat ht hA s t q a b j)
  exact (congrArg ((b.cell.etTower 2 i).proj l) e).trans
    (projected_sum (b.cell.etTower 2 i) l (towerMark lat t b) (fun k => (hA.trZ s t q).val k j))

/-- On a general finite input, the same matrix multiplies the column
of coefficients on the left. -/
theorem transport_vector (l : ℕ) (z : ι → ZMod (2 ^ l)) :
    ht.ready.transportHet (2 ^ l) i a b q (∑ j, z j • towerMark lat s a j l) =
      ∑ k, (((hA.trZ s t q).val.map (PadicInt.toZModPow l)) *ᵥ z) k • towerMark lat t b k l := by
  simp only [map_sum, map_smul, transport_column lat ht hA s t q a b c,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- A finite reading on the target sees the same matrix on the right. -/
theorem transport_reading (l : ℕ)
    (read : b.cell.Het (ZMod (2 ^ l)) i →ₗ[ZMod (2 ^ l)] ZMod (2 ^ l)) (j : ι) :
    read (ht.ready.transportHet (2 ^ l) i a b q (towerMark lat s a j l)) =
      ((fun k => read (towerMark lat t b k l)) ᵥ*
        (hA.trZ s t q).val.map (PadicInt.toZModPow l)) j := by
  rw [transport_column lat ht hA s t q a b c, Matrix.vecMul, dotProduct]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

set_option maxHeartbeats 400000 in
/-- The finite comparison sends the transported column to the same
linear combination of the reductions of the integral Betti lifts. -/
theorem transport_betti_column (l : ℕ) (j : ι) :
    X.relEB (ZMod (2 ^ l)) i (H.seat (H.loc t)) (b.stalk (ZMod (2 ^ l)) i
      (ht.ready.transportHet (2 ^ l) i a b q (towerMark lat s a j l))) =
      ∑ k, ((hA.trZ s t q).val.map (PadicInt.toZModPow l)) k j •
        X.castB (H.seat (H.loc t)) i ℤ (ZMod (2 ^ l)) (integralMark lat t k) := by
  have e (w : b.cell.Het (ZMod (2 ^ l)) i) :
      b.arrow.pullB (ZMod (2 ^ l)) i (pt_idC (H.seat (H.loc t)))
        (X.relEB (ZMod (2 ^ l)) i (H.seat (H.loc t)) (b.stalk (ZMod (2 ^ l)) i w)) =
      b.cell.EB (Sp.pt (RingHom.id ℂ)) (ZMod (2 ^ l)) i w :=
    b.cart.relEB_stalk (s := H.seat (H.loc t)) w
  apply (b.cart.bijective_pullB (ZMod (2 ^ l)) i (pt_idC (H.seat (H.loc t)))).injective
  rw [e, transport_column lat ht hA s t q a b c]
  simp only [map_sum, ZMod.map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← e, towerMark, relEB_etLiftZ]

/-- In particular, `read` can be a division reading on the target
relative Betti group. No comparison between the endpoint embeddings
is needed. -/
theorem transport_betti_reading (l : ℕ)
    (read : X.HB (H.seat (H.loc t)) (ZMod (2 ^ l)) i →ₗ[ZMod (2 ^ l)] ZMod (2 ^ l))
    (j : ι) :
    read (X.relEB (ZMod (2 ^ l)) i (H.seat (H.loc t)) (b.stalk (ZMod (2 ^ l)) i
      (ht.ready.transportHet (2 ^ l) i a b q (towerMark lat s a j l)))) =
      ((fun k => read (X.castB (H.seat (H.loc t)) i ℤ (ZMod (2 ^ l)) (integralMark lat t k))) ᵥ*
        (hA.trZ s t q).val.map (PadicInt.toZModPow l)) j := by
  rw [transport_betti_column lat ht hA s t q a b c, Matrix.vecMul, dotProduct]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end SectionConjecture.LogBound.AbelianPanel.DivisionTorsion
