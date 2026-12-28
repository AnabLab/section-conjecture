import SectionConjecture.LogBound.PlaneAnchor.NodalForm
import OAI.NumberTheory.Transcendence.Geo.An.CP

/-!
# Retain the marked nodes in the affine chart

The simultaneous descent of the plane and its marked points clears
one common denominator. Normalize by that unit on the intermediate
chart, before choosing the first variation. This does not change
any projective point, even away from the generic mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic

/-- The representative at every complex point remains a representative
of that very point. Surjectivity of the reindexing is used only for
exhaustiveness of the list of critical points. -/
theorem normalized_nodes {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {N N' : Type}
    {A : Terms d → ℂ} {v : N → Fin 3 → ℂ} (h : NodalForm A v)
    (l : N' → N) (hl : Function.Surjective l)
    (f : R →+* S) (u : R →+* ℂ) (ε : S →+* ℂ) (hu : ε.comp f = u)
    {δ : R} (unit : IsUnit (f δ))
    (a : Terms d → S) (ha : ∀ i, ε (a i) = A i)
    (ν : N' → Fin 3 → R) (rep : ∀ e i, u (ν e i) = v (l e) i * u δ) :
    ∃ x : N' → Fin 3 → S, NodalForm (ε ∘ a) (fun e => ε ∘ x e) ∧
      (∀ e i, ε (x e i) = v (l e) i) ∧
      ∀ (t : S →+* ℂ) e (p : CP (Fin 3)), PSpace.Rep p (t ∘ f ∘ ν e) →
        PSpace.Rep p (t ∘ x e) := by
  let b : Sˣ := unit.unit⁻¹
  let x (e : N') (i : Fin 3) : S := f (ν e i) * b
  have read (e i) : ε (x e i) = v (l e) i := by
    have cancel : u δ * ε b = 1 := by
      rw [← hu, RingHom.comp_apply, ← map_mul, show f δ * (b : S) = 1 from
        unit.unit.val_inv, map_one]
    change ε (f (ν e i) * (b : S)) = _
    rw [map_mul, ← RingHom.comp_apply, hu, rep, mul_assoc, cancel, mul_one]
  refine ⟨x, ?_, read, ?_⟩
  · rw [show ε ∘ a = A from funext ha, show (fun e => ε ∘ x e) = v ∘ l
      from funext fun e => funext (read e)]
    refine ⟨h.monic, h.infinity, fun e => h.affine (l e), fun e => h.node (l e), ?_⟩
    intro X Y h₀ h₁ h₂
    obtain ⟨e, he⟩ := h.off X Y h₀ h₁ h₂
    obtain ⟨j, rfl⟩ := hl e
    exact ⟨j, he⟩
  · intro t e p hp
    have eq : t ∘ x e = t b • (t ∘ f ∘ ν e) := by
      funext i
      simp [x, mul_comm]
    rw [eq]
    exact CP.rep_smul hp (b.isUnit.map t).ne_zero

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
