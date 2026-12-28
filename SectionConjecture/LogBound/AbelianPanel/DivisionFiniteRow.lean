import SectionConjecture.LogBound.AbelianPanel.DivisionTorsion

/-!
# Transporting the boundary row on the division cover

For #2720, relativepaths 23–53. After multiplication by the level
the restriction of a relative class vanishes modulo the level.
Transport its resulting boundary multiple along the lifted route.
It suffices that the original system fixes the boundary column.
No marking, integral matrix or choice of constants on the cover
is used to compare the resulting rows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel.DivisionTorsion

open AlgebraicGeometry CategoryTheory Module Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell Deep IteratedPeriods IteratedPeriods.Etale Site

attribute [local irreducible] Along.pullHet

variable {H : Hall} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Cell (SchFT H.A)} {i : ℤ}
    {m : GeometricFamilies.Marking H ι X i} (lat : m.Lattice)
    {A : ArithmeticSystem 2 H ι} (ht : m.DefinesArithmeticTransport A) (hA : A.Integral)
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t))
    (a : X.Leg (H.port (H.loc s))) (b : X.Leg (H.port (H.loc t)))
    {κ : Type*} (c : Basis κ ℤ (X.HB (H.seat (H.loc t)) ℤ i)) [ArtinKit]

include c in
/-- The finite transport fixes the marked boundary vector whenever its
column in the integral transport is the prescribed coordinate vector. -/
theorem fixes_column (l : ℕ) (j : ι)
    (fixed : ∀ k, (hA.trZ s t q).val k j = if k = j then 1 else 0) :
    ht.ready.transportHet (2 ^ l) i a b q (towerMark lat s a j l) =
      towerMark lat t b j l := by
  rw [transport_column lat ht hA s t q a b c]
  simp [Matrix.map_apply, fixed, apply_ite, ite_smul]

include c ht in
set_option maxHeartbeats 400000 in
/-- The source row equals the target row applied to the reduced
transport. The two legs upstairs may lie over different embeddings
of the constants. -/
theorem row_along {S : Scheme.{0}} {Y : Cell (SFT S)} {u : S ⟶ Sp H.A}
    (hY : LisseCohomology Y) (f : Along Y X u)
    (x : (H.port (H.loc s)).Lift u) (y : (H.port (H.loc t)).Lift u)
    (r : EtPath x.up y.up) (hr : x.pushPath y r = q)
    (a' : Y.Leg x.up) (b' : Y.Leg y.up)
    (j : Along a'.cell a.cell (𝟙 _)) (hj : j.base ≫ a.arrow.base = a'.arrow.base ≫ f.base)
    (k : Along b'.cell b.cell (𝟙 _)) (hk : k.base ≫ b.arrow.base = b'.arrow.base ≫ f.base)
    (l : ℕ) (o : ι) (fixed : ∀ d, (hA.trZ s t q).val d o = if d = o then 1 else 0)
    (z w : ι → ZMod (2 ^ l))
    (source : ∀ d, j.pullHet (ZMod (2 ^ l)) i (towerMark lat s a d l) =
      z d • j.pullHet (ZMod (2 ^ l)) i (towerMark lat s a o l))
    (read : b'.cell.Het (ZMod (2 ^ l)) i →ₗ[ZMod (2 ^ l)] ZMod (2 ^ l))
    (target : ∀ d, read (k.pullHet (ZMod (2 ^ l)) i (towerMark lat t b d l)) = w d)
    (one : w o = 1) :
    z = w ᵥ* (hA.trZ s t q).val.map (PadicInt.toZModPow l) := by
  have comm (d : ι) := ht.ready.transportHet_along (2 ^ l) i a b hY x y r a' b'
    f j hj k hk (towerMark lat s a d l)
  simp only [hr] at comm
  funext d
  have eq := transport_reading lat ht hA s t q a b c l (read.comp (k.pullHet _ i)) d
  simp only [LinearMap.comp_apply, target] at eq
  rw [← eq, ← comm, source d, map_smul, comm o,
    fixes_column lat ht hA s t q a b c l o fixed, map_smul, target, one, smul_eq_mul, mul_one]

end SectionConjecture.LogBound.AbelianPanel.DivisionTorsion
