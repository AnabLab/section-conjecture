import SectionConjecture.LogBound.RetainedTests.Cost

/-!
# Energy of actual lifted pairs

Appendix A, Proposition A.1 (`prop:ucal`), erratum A-1,
step 1. Apply [A, H.9] in the form of H6Bound to the
canonical fee and its translates and recenterings.
-/

namespace SectionConjecture.LogBound.RetainedTests

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds SurfaceMetric Arena Schanuel.Circuit Schanuel.CAT
open Filter Topology TopologicalSpace Metric
open scoped UpperHalfPlane
open Flags Holes

namespace Hole

variable [Digit] {C D k a e : ℝ}

/-- The original field, its two vertices and the chosen
trivializing cover of the affine hyperbolic surface. -/
structure Edge where
  U : Opens ℂ
  p : ℍ → U
  fleet : Fleet .hyp p
  A : Arena
  [regular : A.Spry]
  X : Type
  [alphabet : Alphabet X]
  [group : AddCommGroup X]
  ρ : deck p →* Equiv.Perm X
  f : ℍ → A X
  equivariant : ∀ γ x, f (γ.val x) = run (ρ γ) (f x)
  x : ℍ
  y : ℍ
  cover : SurfaceMetric.Roof p
  τ : deck cover.b → Equiv.Perm X
  agree : ∀ γ, τ (cover.ψ γ) = ρ γ
  area : ℝ

attribute [local instance] Edge.regular Edge.alphabet Edge.group

variable (v : Edge)

/-- Boundary values in a single common model. Their degree
normalized energy is bounded by every valid price on the
original endpoints, including after recentering. -/
structure Values (v : Edge) where
  Y : Type 1
  [metric : MetricSpace Y]
  [space : Space Y]
  [wSpace : WSpace Y]
  left : deck v.cover.b → Y
  right : deck v.cover.b → Y
  control : ∀ l t, v.cover.Billed (v.cover.q v.x) (v.cover.q v.y) l v.τ
      (v.f v.x) (v.f v.y) t →
    v.cover.tab (v.cover.q v.x) (v.cover.q v.y) l left right ≤ t

attribute [local instance] Values.metric Values.space Values.wSpace

/-- Original boundary values, in the given marking. -/
def Edge.original : Values v where
  Y := v.A v.X
  left γ := run (v.τ γ) (v.f v.x)
  right γ := run (v.τ γ) (v.f v.y)
  control _ _ h := h.base

/-- Translations by one common amount. -/
def Edge.shifted (J : ℝ) : Values v where
  Y := v.A v.X
  left γ := run (v.τ γ) (v.A.shift (v.f v.x) J)
  right γ := run (v.τ γ) (v.A.shift (v.f v.y) J)
  control _ _ h := h.translated J

/-- The two recentered states use the same caps, the same
monodromy and an additive action on the labels. -/
def Edge.recentered (G : Glow v.A) (hg : G.ShiftCharges)
    (ht : ∀ γ s t, v.τ γ (s + t) = v.τ γ s + v.τ γ t) (J T : ℝ)
    (hx : Caps 0 T (v.A.shift (v.f v.x) J))
    (hy : Caps 0 T (v.A.shift (v.f v.y) J)) : Values v where
  Y := G.S v.X
  left γ := run (v.τ γ) (G.record (v.A.shift (v.f v.x) J))
  right γ := run (v.τ γ) (G.record (v.A.shift (v.f v.y) J))
  control _ _ h := h.recost G hg ht J T hx hy

/-- Uniform estimates on the original field, with separation
of consecutive vertices from each other and from the punctures. -/
structure Edge.Bounds (v : Edge) (C k a e : ℝ) : Prop where
  dist : Straits v.U (v.p v.x) (v.p v.y) C k
  lip : LipschitzWith (Real.exp (C * k)).toNNReal v.f
  size : v.area ≤ a
  variation : v.A.price v.p v.f ≤ e * (Real.log k / k) * v.area

variable {v} (z : Values v)

/-- Total cost on the cover of both full orbits of holes.
Division by its degree is done only in the error estimate. -/
def Values.fee (l : ℝ) : ℝ :=
  SurfaceEnergy.fee (v.cover.duo (v.cover.q v.x) (v.cover.q v.y) l) (Sum.elim z.left z.right)

/-- The canonical field record uses the actual total fee. -/
def Values.field (D k : ℝ) :=
  record (n := Nat.card (deck v.cover.b)) Nat.card_pos v.area (v.A.price v.p v.f)
    (z.fee (-D * k)) k

/-- The pinned uniform hole bound of [A, H.9] with the
area term from [A, G.12]. The cover degree is unrestricted. -/
theorem Values.estimate (hD : H6 C D k) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (h : v.Bounds C k a e) :
    (z.field D k).Estimate (constants a D ha) D k e := by
  apply Hole.estimate ha D hk Nat.card_pos h.size h.variation
  exact z.control _ _ (hD.billed v.fleet v.equivariant h.lip v.cover v.τ v.agree h.dist)

/-- The normalized energy uses the same vertices and cover,
and the raw-to-native conversion is exact. -/
theorem Values.error (D : ℝ) (hk : 1 < k) :
    (z.field D k).error k = k / Real.log k *
      v.cover.tab (v.cover.q v.x) (v.cover.q v.y) (-D * k) z.left z.right :=
  normalized Nat.card_pos _ _ _ hk

end Hole

end
end SectionConjecture.LogBound.RetainedTests
