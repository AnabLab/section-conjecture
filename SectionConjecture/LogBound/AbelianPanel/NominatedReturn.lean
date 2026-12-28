import SectionConjecture.LogBound.AbelianPanel.ReturnGround

/-!
# Choosing the source of a nominated algebraic root

The common root is fixed over the algebraic field before a return
is considered. Recover the source embedding once for the whole
field. Comparison at full level then identifies the source record
of every given root with its record in the transported frame.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.Availability
open PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {k : Type} [Field k]
    {X B : AGp (Sp k)} {u : Sp k ⟶ Sp H.E}
    (b : AGp.Cart u B G) (f : X ⟶ B)

/-- At a common lift use the projection of the *given* algebraic root.
With `f = W.E.p` this is the projected `SharedBox.pointAt`. -/
def groundRoot (τ : k →+* ℂ) (ht : u.pt (Sp.pt τ) = base H)
    (R : X.pt (Sp.pt (algebraMap k k))) : G.pt (base H) :=
  b.pt ht (f.pt (Sp.pt τ) (X.map τ (by
    rw [Sp.pt_map]
    exact congrArg Sp.pt (RingHom.ext fun _ => rfl)) R))

theorem groundRoot_map (p : EmbeddingReturn H) (σ τ : k →+* ℂ)
    (hs : u.pt (Sp.pt σ) = base H) (ht : u.pt (Sp.pt τ) = base H)
    (via : p.φ.comp σ = τ) (R : X.pt (Sp.pt (algebraMap k k))) :
    G.map p.φ (base_return p) (groundRoot b f σ hs R) = groundRoot b f τ ht R :=
  projected_return p b f (s₀ := Sp.pt (algebraMap k k)) hs ht σ τ (by
    rw [Sp.pt_map]; exact congrArg Sp.pt (RingHom.ext fun _ => rfl)) (by
    rw [Sp.pt_map]; exact congrArg Sp.pt (RingHom.ext fun _ => rfl)) via R

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

set_option maxHeartbeats 400000 in
/-- Choose the embedding before both markings. Use `carried_return`
for the action and `panelMark_fixed_flags` for the local record.
The source record is the pullback of the given target record. -/
theorem nominated_return (p : EmbeddingReturn H) (τ : k →+* ℂ)
    (ht : u.pt (Sp.pt τ) = base H) :
    ∃ σ : k →+* ℂ, p.φ.comp σ = τ ∧ ∃ hs : u.pt (Sp.pt σ) = base H,
      (∀ F : H.A →+* k, H.eval p.y = τ.comp F → H.eval p.x = σ.comp F) ∧
      ∀ {Y : G.pt (Sp.pt (algebraMap H.E H.A))} {h l : ℕ}
        (r : PathCoordinates.Mark h (2 ^ l) (atMark G Y p.x))
        (g a : PathCoordinates.Mark h (2 ^ l) (atMark G Y p.y)),
      (∀ z : Fin h → ℤ, g.point (Marking.reduce (2 ^ l) z) =
        G.map p.φ (base_return p) (r.point (Marking.reduce (2 ^ l) z))) →
      ∀ (R : X.pt (Sp.pt (algebraMap k k))) (w : Fin h → ℤ),
      a.point (Marking.reduce (2 ^ l) w) = groundRoot b f τ ht R →
      let z := Marking.reps (g.pull a (Marking.reduce (2 ^ l) w))
      r.point (Marking.reduce (2 ^ l) z) = groundRoot b f σ hs R ∧
      g.point (Marking.reduce (2 ^ l) z) = groundRoot b f τ ht R ∧
      ∀ v : Fin h → ℤ, r.point (Marking.reduce (2 ^ l) v) = groundRoot b f σ hs R ↔
        Marking.reduce (2 ^ l) v = g.pull a (Marking.reduce (2 ^ l) w) := by
  obtain ⟨σ, via, hs, ev⟩ := return_ground p u τ ht
  refine ⟨σ, via, hs, ev, ?_⟩
  intro Y h l r g a carry R w loc z
  have here : g.point (Marking.reduce (2 ^ l) z) = groundRoot b f τ ht R := by
    unfold z
    rw [Marking.reduce_reps, g.point_pull, loc]
  have there : r.point (Marking.reduce (2 ^ l) z) = groundRoot b f σ hs R := by
    apply injective_return p
    rw [← carry, groundRoot_map b f p σ τ hs ht via, here]
  refine ⟨there, here, fun v => ?_⟩
  rw [← there, r.injective.eq_iff]
  unfold z
  rw [Marking.reduce_reps]

end SectionConjecture.LogBound.AbelianPanel
