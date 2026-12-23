import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Group

/-!
# Conjugacy of sections extends from a normal subgroup

Draft Lemma 8.2 (`lem:graph`, "Descending the tests") uses that abelian sections have trivial
geometric centralizer, and concludes: "Equality of local sections descends by the same
centralizer argument". We prove the group-theoretic step. Let `π : E → G` be a homomorphism
with geometric kernel `π.ker`, and `s₁, s₂` two sections over `G`. Suppose that over a normal
subgroup `H` they are conjugate by a geometric element `a`, and that no nontrivial geometric
element centralizes `s₁(H)`. Then `a` conjugates `s₁` to `s₂` on all of `G`.
-/

namespace SectionConjecture.PartI

variable {E G : Type*} [Group E] [Group G] (π : E →* G)

/-- **Conjugacy of sections extends from a normal subgroup** (draft Lemma 8.2, `lem:graph`).
The conjugator over `H` is unique by the centralizer condition, and for every `g ∈ G` the
element `s₂(g)⁻¹ a s₁(g)` is a second conjugator over `H`. -/
theorem conj_eq_of_conj_on_normal (s₁ s₂ : G →* E) (hs₁ : ∀ g, π (s₁ g) = g)
    (hs₂ : ∀ g, π (s₂ g) = g) (H : Subgroup G) [H.Normal]
    (hcent : ∀ b ∈ π.ker, (∀ h ∈ H, b * s₁ h = s₁ h * b) → b = 1)
    {a : E} (ha : a ∈ π.ker) (hH : ∀ h ∈ H, a * s₁ h * a⁻¹ = s₂ h) (g : G) :
    a * s₁ g * a⁻¹ = s₂ g := by
  let x := (s₂ g)⁻¹ * a * s₁ g
  have hx : π x = 1 := by
    simp only [x, map_mul, map_inv, MonoidHom.mem_ker.mp ha, hs₁, hs₂, mul_one, inv_mul_cancel]
  have hxH (h : G) (hh : h ∈ H) : x * s₁ h * x⁻¹ = s₂ h := by
    have hc : g * h * g⁻¹ ∈ H := Subgroup.Normal.conj_mem inferInstance h hh g
    have h1 := hH _ hc
    simp only [map_mul, map_inv] at h1
    simp only [x]
    calc (s₂ g)⁻¹ * a * s₁ g * s₁ h * ((s₂ g)⁻¹ * a * s₁ g)⁻¹
        = (s₂ g)⁻¹ * (a * (s₁ g * s₁ h * (s₁ g)⁻¹) * a⁻¹) * s₂ g := by group
      _ = (s₂ g)⁻¹ * (s₂ g * s₂ h * (s₂ g)⁻¹) * s₂ g := by rw [h1]
      _ = s₂ h := by group
  have hb : a⁻¹ * x = 1 := by
    refine hcent _ (π.ker.mul_mem (π.ker.inv_mem ha) hx) fun h hh => ?_
    have e1 := hH h hh
    have e2 := hxH h hh
    calc a⁻¹ * x * s₁ h = a⁻¹ * (x * s₁ h * x⁻¹) * x := by group
      _ = a⁻¹ * (a * s₁ h * a⁻¹) * x := by rw [e2, e1]
      _ = s₁ h * (a⁻¹ * x) := by group
  have hxa : x = a := (inv_mul_eq_one.mp hb).symm
  have h2 : (s₂ g)⁻¹ * a * s₁ g = a := hxa
  calc a * s₁ g * a⁻¹ = s₂ g * ((s₂ g)⁻¹ * a * s₁ g) * a⁻¹ := by group
    _ = s₂ g := by rw [h2]; group

end SectionConjecture.PartI
