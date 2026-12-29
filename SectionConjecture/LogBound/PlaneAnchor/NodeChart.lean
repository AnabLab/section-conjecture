import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Holomorphic charts over a labelled node of the plane pencil

The parameter is `(s,g,w)`. We retain the original plane equation, so the
coefficient of `u v` in the chart is one. The free coefficients `g` first
enter in degree two in time. Different points of the entire face `w = 0`
can require different neighbourhoods. Their parametrizations must agree on
the face as germs in the pointed base and both plane coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

/-- Plane equations before division by the leading coefficient. -/
structure Pencil (S G : Type) where
  central : S × ℂ × ℂ → ℂ
  first : S × ℂ × ℂ → ℂ
  free : (S × G × ℂ) × ℂ × ℂ → ℂ

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- At fixed base point and free coefficients the time variable is the last parameter. -/
def Pencil.equation (F : Pencil S G) (t : (S × G × ℂ) × ℂ × ℂ) : ℂ :=
  F.central (t.1.1, t.2) + t.1.2.2 * F.first (t.1.1, t.2) + t.1.2.2 ^ 2 * F.free t

/-- The vertical direction is not tangent and the Hessian is nonsingular. -/
def ordinary (f : ℂ × ℂ → ℂ) : Prop :=
  let H := fderiv ℂ (fderiv ℂ f) 0
  H (0, 1) (0, 1) ≠ 0 ∧
    H (1, 0) (1, 0) * H (0, 1) (0, 1) - H (1, 0) (0, 1) * H (0, 1) (1, 0) ≠ 0

/-- The input at one labelled moving node, before choosing branches. -/
structure Pencil.Nodal (F : Pencil S G) (p : S) (a : S → ℂ × ℂ) : Prop where
  centre : AnalyticAt ℂ a p
  central : AnalyticAt ℂ F.central (p, a p)
  first : AnalyticAt ℂ F.first (p, a p)
  free : ∀ g, AnalyticAt ℂ F.free ((p, g, 0), a p)
  node : ∀ᶠ s in 𝓝 p, F.central (s, a s) = 0 ∧
    fderiv ℂ (fun z => F.central (s, z)) (a s) = 0
  transverse : ordinary (fun z => F.central (p, a p + z))
  smooths : F.first (p, a p) ≠ 0

/-- A local coordinate change over the parameters and a smoothing unit. -/
structure Chart (S G : Type) where
  uv : (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ
  xy : (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ
  h : S × G × ℂ → ℂ

/-- Local inverse identities are in the ambient plane, including the two axes. -/
structure Chart.At (C : Chart S G) (F : Pencil S G) (p : S) (a : S → ℂ × ℂ) (g : G) : Prop where
  forward : AnalyticAt ℂ C.uv ((p, g, 0), a p)
  inverse : AnalyticAt ℂ C.xy ((p, g, 0), 0)
  unit : AnalyticAt ℂ C.h (p, g, 0)
  nonzero : C.h (p, g, 0) ≠ 0
  left : ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), a p), C.xy (t.1, C.uv t) = t.2
  right : ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ)), C.uv (t.1, C.xy t) = t.2
  equation : ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ)),
    F.equation (t.1, C.xy t) = t.2.1 * t.2.2 - t.1.2.2 * C.h t.1
  face : ∀ᶠ t in 𝓝 (p, g), C.xy ((t.1, t.2, 0), 0) = a t.1 ∧
    C.h (t.1, t.2, 0) = -F.first (t.1, a t.1)

/-- One chart germ about each point of the free coefficient space.
We identify both coordinate maps with their restrictions at zero free
coefficients. The two germs use the same ordering of the branches. -/
structure Charts (F : Pencil S G) (p : S) (a : S → ℂ × ℂ) where
  chart : G → Chart S G
  valid : ∀ g, (chart g).At F p a g
  forward : ∀ g, ∀ᶠ t in 𝓝 ((p, g), a p),
    (chart g).uv ((t.1.1, t.1.2, 0), t.2) = (chart 0).uv ((t.1.1, 0, 0), t.2)
  inverse : ∀ g, ∀ᶠ t in 𝓝 ((p, g), (0 : ℂ × ℂ)),
    (chart g).xy ((t.1.1, t.1.2, 0), t.2) = (chart 0).xy ((t.1.1, 0, 0), t.2)

end SectionConjecture.LogBound.PlaneAnchor.Node
