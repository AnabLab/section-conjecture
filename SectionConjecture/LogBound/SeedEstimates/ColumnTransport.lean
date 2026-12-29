import SectionConjecture.LogBound.SeedEstimates.SystemNotes

/-!
# Carrying the invariant columns along a route

Part of #2120 (H instruction (c), the auxiliary vector). `RootedSweep.composite_columns` fixes
the column `c` of a frame point by `b *ᵥ c = shift d *ᵥ v`, where `push b` takes the point to the
frame at a mark over the centre and `v` is an invariant vector. That argument uses only routes
built from field maps.

Here the relation is carried along any route whose lifts to the arms are one route of field
maps `O.Along φ` (`carry_column`). The frame moves by `trZ` (`TorsorFrame.tr_frame`), `trZ` is
the transport on the arms (`proj`), and that transport fixes the shifted invariant vector
(`invariant_level`). So the column of the transported point is the column of the point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open MarkedCharts.HallFrames

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {O : VariationTuple} {I : Type} [DecidableEq I] [Fintype I]
    (V : TensorPresentation O I)

/-- Transport along a route commutes with the action of the frame group. -/
theorem sol_pushSol {H : Hall} {G : Type} [Group G] (T : Torsor H.A G) {x y : H.Pt}
    (r : H.Route x y) (g : G) (P : Sol x.toRingHom T) :
    r.sol (T.pushSol g P) = T.pushSol g (r.sol P) :=
  EtalePathAction.sol_comp r P (T.act g⁻¹).toAlgHom

/-- **The column is carried along a route of field maps on the arms.** If the lifts of `r` to
the arms form one route `O.Along φ` between marks over the centre, the frame relation
`push b P = frame s` with `b *ᵥ c = shift ds *ᵥ v` becomes, after transport along `r`, the
relation `push b' (r.sol P) = frame t` with `b' *ᵥ c = shift dt *ᵥ v` for the same column `c`. -/
theorem carry_column {H : Hall} (a : ∀ j, Pass H (O.U j)) {X : ArithmeticSystem 2 H I}
    {h : X.Integral}
    (proj : ∀ s t (r : H.Route (H.loc s) (H.loc t)), h.trZ s t r =
      V.tr (x := fun j => (a j).lift s) (y := fun j => (a j).lift t)
        (fun j => (a j).sendLift s t r))
    (F : ArithmeticSystem.TorsorFrame h) {m : ℕ} {v : I → ℤ} (hv : V.InvariantVector v)
    {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t)) {φ : ℂ →+* ℂ}
    (u : O.Along φ (fun j => (a j).lift s) (fun j => (a j).lift t))
    (hr : (fun j => (a j).sendLift s t r) = u.route)
    (ds : O.Same O.cp (fun j => (a j).lift s)) (dt : O.Same O.cp (fun j => (a j).lift t))
    {P : Sol (H.loc s).toRingHom (F.T m)} {b : GL I (DigitRing m)}
    (hb : (F.T m).pushSol b P = F.frame m s) {c : I → DigitRing m}
    (hc : b.val *ᵥ c = fun k => (((V.shift ds).val *ᵥ v) k : DigitRing m)) :
    (F.T m).pushSol (ArithmeticSystem.toDigitRing m (h.trZ s t r) * b) (r.sol P) =
        F.frame m t ∧
      (ArithmeticSystem.toDigitRing m (h.trZ s t r) * b).val *ᵥ c =
        fun k => (((V.shift dt).val *ᵥ v) k : DigitRing m) := by
  refine ⟨?_, ?_⟩
  · rw [Torsor.pushSol_mul, ← sol_pushSol, hb]
    exact F.tr_frame m s t r
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, hc, proj, hr]
    exact invariant_level V ds dt u hv m

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
