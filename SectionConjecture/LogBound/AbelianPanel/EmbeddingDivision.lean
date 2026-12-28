import SectionConjecture.LogBound.AbelianPanel.DivisionRows
import SectionConjecture.LogBound.PathLifts.Cut
import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn

/-!
# The actual image of a prescribed division along an embedding return

A return specifies its action on complex points, even when the cover
has extra constants. The full-level case of the simultaneous band
comparison therefore identifies every transported record with the
image of its original geometric point.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.Availability
open PeriodBounds MarkedSystems GeometricFamilies AGp Geo

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h l N : ℕ}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))}

/-- The field endomorphism of a return fixes the given base point. -/
theorem base_return (p : EmbeddingReturn H) : (base H).map p.φ = base H := by
  calc
    _ = ((Sp.pt (algebraMap H.E H.A)).map (H.eval p.x)).map p.φ :=
      congrArg (fun s : (Sp H.E).pt ℂ => s.map p.φ) (map_eval p.x).symm
    _ = _ := by rw [Scheme.pt.map_map, p.via, map_eval]

/-- Specialization of the universal division point commutes with the
actual field embedding of the return. -/
theorem DivisionCover.specialize_return (C : DivisionCover Y N)
    (p : EmbeddingReturn H) (a : Sol (H.eval p.x) C.B) :
    C.specialize (map_eval p.y)
      (EtalePathAction.sol (x := H.eval p.x) (y := H.eval p.y) p.route a) =
      G.map p.φ (base_return p) (C.specialize (map_eval p.x) a) := by
  have eq := H.sol_via (x := H.loc p.x) (y := H.loc p.y) p.φ p.spec a
  apply AGp.pt.ext
  unfold specialize
  rw [AGp.val_map, AGp.val_map, AGp.val_map, Scheme.pt.map_map]
  exact congrArg (fun f : C.B →+* ℂ => C.D.val.map f) eq

set_option maxHeartbeats 400000 in
/-- In the output of `on_tilt_route`, take `p` to be the passed return
and use `EmbeddingReturn.pass_route` with the action at `l, le_rfl`. -/
theorem DivisionCover.carried_return (C : DivisionCover Y (2 ^ l))
    (p : EmbeddingReturn H)
    (r : PathCoordinates.Mark h (2 ^ l) (atMark G Y p.x))
    (g : PathCoordinates.Mark h (2 ^ l) (atMark G Y p.y))
    (move :
      let e : 2 ^ l = 2 ^ (l - l) * 2 ^ l := by rw [Nat.sub_self, pow_zero, one_mul]
      ∀ (a : Sol (H.eval p.x) C.B) z, r.point z = C.specialize (map_eval p.x) a →
        (PathLifts.cut g e (by positivity) (by positivity)).point z =
          C.specialize (map_eval p.y)
            (EtalePathAction.sol (x := H.eval p.x) (y := H.eval p.y) p.route a))
    (z : Fin h → ℤ) :
    g.point (Marking.reduce (2 ^ l) z) =
      G.map p.φ (base_return p) (r.point (Marking.reduce (2 ^ l) z)) := by
  let w := Marking.reduce (2 ^ l) z
  obtain ⟨a, ha, -⟩ := C.lift (map_eval p.x) (r.point w) (r.over_point w)
  have eq := move a (Marking.reduce (2 ^ l) z) ha.symm
  rw [PathLifts.point, Nat.sub_self, pow_zero, one_smul, C.specialize_return, ha] at eq
  exact eq

set_option maxHeartbeats 400000 in
/-- Directly accepts the full-level action output of `on_tilt_route`:
the route is the sent return on the actual pass. -/
theorem DivisionCover.carried_pass (C : DivisionCover Y (2 ^ l))
    {J : Hall} (d : Pass J H) (p : EmbeddingReturn J)
    (r : PathCoordinates.Mark h (2 ^ l) (atMark G Y (d.lift p.x)))
    (g : PathCoordinates.Mark h (2 ^ l) (atMark G Y (d.lift p.y)))
    (move :
      let e : 2 ^ l = 2 ^ (l - l) * 2 ^ l := by rw [Nat.sub_self, pow_zero, one_mul]
      ∀ (a : Sol (H.eval (d.lift p.x)) C.B) z,
        r.point z = C.specialize (map_eval (d.lift p.x)) a →
        (PathLifts.cut g e (by positivity) (by positivity)).point z =
          C.specialize (map_eval (d.lift p.y))
            (EtalePathAction.sol (x := H.eval (d.lift p.x)) (y := H.eval (d.lift p.y))
              (d.sendLift p.x p.y p.route) a)) :
    ∀ z : Fin h → ℤ, g.point (Marking.reduce (2 ^ l) z) =
      G.map p.φ (base_return (p.pass d)) (r.point (Marking.reduce (2 ^ l) z)) := by
  refine C.carried_return (p.pass d) r g ?_
  rw [p.pass_route]
  exact move

/-- The identity returns used for landing flags preserve every label. -/
theorem carried_id (p : EmbeddingReturn H) (id : p.φ = RingHom.id ℂ)
    (r : PathCoordinates.Mark h (2 ^ l) (atMark G Y p.x))
    (g : PathCoordinates.Mark h (2 ^ l) (atMark G Y p.y))
    (carry : ∀ z : Fin h → ℤ, g.point (Marking.reduce (2 ^ l) z) =
      G.map p.φ (base_return p) (r.point (Marking.reduce (2 ^ l) z)))
    (z : Fin h → ℤ) :
    g.point (Marking.reduce (2 ^ l) z) = r.point (Marking.reduce (2 ^ l) z) := by
  rw [carry]
  apply AGp.pt.ext
  rw [AGp.val_map, id, Scheme.pt.map_id]

/-- A root of the vector extension is projected and descended using
the given Cartesian arrow. Only its ground embedding changes. -/
theorem projected_return (p : EmbeddingReturn H)
    {k : Type} [Field k] {X B : AGp (Sp k)} {u : Sp k ⟶ Sp H.E}
    (b : AGp.Cart u B G) (f : X ⟶ B) {s₀ : (Sp k).pt k}
    {s t : (Sp k).pt ℂ} (hs : u.pt s = base H) (ht : u.pt t = base H)
    (σ τ : k →+* ℂ) (hσ : s₀.map σ = s) (hτ : s₀.map τ = t)
    (via : p.φ.comp σ = τ) (R : X.pt s₀) :
    G.map p.φ (base_return p) (b.pt hs (f.pt s (X.map σ hσ R))) =
      b.pt ht (f.pt t (X.map τ hτ R)) := by
  have e : s.map p.φ = t := by rw [← hσ, Scheme.pt.map_map, via, hτ]
  rw [← AGp.Cart.pt_map b hs ht p.φ e (base_return p), ← f.naturality, AGp.map_map]
  subst τ
  rfl

end SectionConjecture.LogBound.AbelianPanel
