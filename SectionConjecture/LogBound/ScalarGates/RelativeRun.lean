import SectionConjecture.LogBound.ArcGates.Terminal
import SectionConjecture.LogBound.TorusCovariance.Extras

/-!
# Running products of the relative gates

manuscript/pojunction.tex (`prop:scajunction`). The ordinary-factor gates `J_e` are kept as
the actual relative gates. Each evaluated gate is the step `Route.basic` of `TorusCovariance`
rescaled on its own fresh modes: `diag(y'_i^k) ⊗ 1` after and `diag(y_i^k) ⊗ 1` before,
with `y_i`, `y'_i` the values of the moving coordinate at the two vertices
(`ArcGates.arcGate_basic`, and for the ramp gates `ScalarGates.ArcEval`).

* `relPort`: the port of a step with these rescalings (`scaleModes`).
* `relPort_covariance`: the relative port changes with the endpoint markings exactly as
  `Route.port` (`Route.covariance`). The rescalings act on the fresh modes, the marking
  changes `extra` on the labels, so they commute (`extra_scaleModes`).
* `Run.pushRel`, `Run.nextRel`: appending relative ports on fresh modes keeps the relation
  `arc = label · common` between the two lists, as `Run.next` does for the ports.
* `relPort_self`: with the markings of the route itself the relative port is the rescaled
  `Route.basic`, i.e. the evaluated relative gate.
* `Ordered.relProducts`, `Ordered.relIdentity`: the relative products of an ordered list of
  steps, and the exact identity `arc = label · common` at its end. The labels and the action
  of `relProducts` are those of `Ordered.products` by definition, so the two runs index the
  same registers.
* `Run.Passive.nextRel`: a moving relabelling stays passive past a relative step.

The rescalings depend only on the vertex values, which the two lists share, so the output
change `C` is the same as for the additive products.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open ScalarGates (modeScale)
open ArcGates (modeScale_mul modeScale_one)
open TorusActions
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {n : ℕ} [NeZero n] {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)

/-- The rescaling `diag(c^k) ⊗ 1` of the fresh modes, as a unit. -/
def scaleModes (D : ℕ) (c : ℂˣ) : GL (Fin D × m) ℂ where
  val := modeScale D (c : ℂ) ⊗ₖ (1 : Matrix m m ℂ)
  inv := modeScale D ((c⁻¹ : ℂˣ) : ℂ) ⊗ₖ (1 : Matrix m m ℂ)
  val_inv := by
    rw [← mul_kronecker_mul, modeScale_mul, Units.mul_inv, modeScale_one, mul_one,
      one_kronecker_one]
  inv_val := by
    rw [← mul_kronecker_mul, modeScale_mul, Units.inv_mul, modeScale_one, mul_one,
      one_kronecker_one]

omit [NeZero n] in
/-- A change of labels commutes with a rescaling of the modes. -/
theorem permuteJets_scaleModes (D : ℕ) (e : Perm m) (c : ℂˣ) :
    permuteJets D e * scaleModes (m := m) D c = scaleModes D c * permuteJets D e := by
  apply Units.ext
  simp only [Units.val_mul, permuteJets, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk,
    OneHom.coe_mk, scaleModes]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, mul_one, one_mul]

variable {y z : s.Q → ℂˣ} {i : s.Q}

theorem extra_scaleModes {D : ℕ} (a b : Endpoint n y) (c : ℂˣ) :
    extra p D a b * scaleModes D c = scaleModes D c * extra p D a b :=
  permuteJets_scaleModes D _ c

namespace Route

variable (v : AbsoluteValue ℂ ℝ) (cd : s.Code) (D : ℕ) (A B : Route n i y z)
  (a a' : Endpoint n y) (b b' : Endpoint n z)

/-- The relative port: the port rescaled by the moving coordinate at each end, on the fresh
modes. -/
def relPort : GL (Fin D × m) ℂ :=
  scaleModes D (z i) * A.port p v cd D a b * (scaleModes D (y i))⁻¹

/-- **Covariance of the relative ports.** -/
theorem relPort_covariance (hv : Radicals.Tame n v) (hy : Small v cd i y)
    (hz : Small v cd i z) :
    relPort p v cd D B a' b' = extra p D b b' * relPort p v cd D A a b * (extra p D a a')⁻¹ := by
  have h1 := extra_scaleModes p (D := D) a a' (y i)
  have h2 : (scaleModes (m := m) D (y i))⁻¹ * (extra p D a a')⁻¹ =
      (extra p D a a')⁻¹ * (scaleModes D (y i))⁻¹ := by
    rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, h1]
  rw [relPort, relPort, covariance p v cd D A B a a' b b' hv hy hz]
  simp only [mul_assoc]
  rw [h2, ← mul_assoc (scaleModes D (z i)), ← extra_scaleModes p b b' (z i)]
  simp only [mul_assoc]

/-- With the markings of the route itself, the relative port is the rescaled step. -/
theorem relPort_self :
    relPort p v cd D A A.left A.right =
      scaleModes D (z i) * basic p v cd D A * (scaleModes D (y i))⁻¹ := by
  rw [relPort, port, extra, extra, same, same, map_one, map_one, one_mul, inv_one, mul_one]

end Route

namespace Run

attribute [local instance] Run.fin Run.dec

variable (t : Run s n) (v : AbsoluteValue ℂ ℝ) (cd : s.Code) (D : ℕ) {x z : Vertex s n}
  {i : s.Q} (A B : Route n i x.y z.y)

/-- Extend the two products by one relative gate on a fresh set of modes. -/
def pushRel (x z : Vertex s n) (A B : Route n i x.y z.y) : Run s n where
  labels := Fin D × t.labels
  act := extend t.act D
  common := A.relPort t.act v cd D x.first z.first * keep D t.common
  arc := B.relPort t.act v cd D x.second z.second * keep D t.arc

/-- **The relative gates cancel at the joint vertex** on every previous mode, as the ports
do in `Run.next`. -/
theorem nextRel (hv : Radicals.Tame n v) (hx : Small v cd i x.y) (hz : Small v cd i z.y)
    (h : t.Matches x) : (t.pushRel v cd D x z A B).Matches z := by
  unfold Matches at h ⊢
  simp only [pushRel]
  rw [Route.relPort_covariance t.act v cd D A B x.first x.second z.first z.second hv hx hz,
    h, map_mul, keep_label, extend_label, mul_assoc, inv_mul_cancel_left, mul_assoc]
  rfl

/-- **A moving relabelling stays passive past a relative step**, as in `Passive.next`: the
rescalings act on the fresh modes only. -/
theorem Passive.nextRel {r : Run s n} {u : Perm r.labels} (hu : r.Passive u) :
    (r.pushRel v cd D x z A B).Passive (passive D u) := by
  have hs (w : ℂˣ) : Commute (matrix (passive D u)) (scaleModes (m := r.labels) D w) := by
    rw [passive_eq, keep_matrix]
    exact permuteJets_scaleModes D u w
  have hp {y' z' : s.Q → ℂˣ} (E : Route n i y' z') (a : Endpoint n y') (b : Endpoint n z') :
      Commute (matrix (passive D u)) (E.relPort r.act v cd D a b) :=
    ((hs _).mul_right (E.passive_port r.act hu.1 v cd D a b)).mul_right (hs _).inv_right
  refine ⟨?_, ?_, ?_⟩
  · intro g
    apply Equiv.ext
    intro j
    exact Prod.ext rfl (Equiv.congr_fun (hu.1 g) j.2)
  · apply Commute.mul_right (hp A _ _)
    rw [passive_eq]
    exact hu.2.1.map (keep D)
  · apply Commute.mul_right (hp B _ _)
    rw [passive_eq]
    exact hu.2.2.map (keep D)

end Run

namespace Ordered

attribute [local instance] Run.fin Run.dec

variable {v : AbsoluteValue ℂ ℝ} {o : Vertex s n}

/-- The product of the relative gates on the common list, on the labels of `products`. -/
def relCommon : {x : Vertex s n} → (q : Ordered v o x) → GL (products p q).labels ℂ
  | _, .start => 1
  | z, .add (x := x) q _ c D A _ _ _ => A.relPort (products p q).act v c D x.first z.first *
      keep D (relCommon q)

/-- The product of the relative gates on the arc list, on the labels of `products`. -/
def relArc : {x : Vertex s n} → (q : Ordered v o x) → GL (products p q).labels ℂ
  | _, .start => 1
  | z, .add (x := x) q _ c D _ B _ _ => B.relPort (products p q).act v c D x.second z.second *
      keep D (relArc q)

/-- The two products of the relative gates, in chronological order, with one new set of
modes at each step. Labels and action are those of `products`, reducibly. -/
abbrev relProducts {x : Vertex s n} (q : Ordered v o x) : Run s n where
  labels := (products p q).labels
  act := (products p q).act
  common := relCommon p q
  arc := relArc p q

/-- **Exact identity of the relative products** at the matched evaluation: the arc list is the
common list after the change of the final markings. -/
theorem relIdentity {x : Vertex s n} (q : Ordered v o x) (hv : Radicals.Tame n v) (h : o.first = o.second) :
    (relProducts p q).Matches x := by
  induction q with
  | start => exact Run.begin_same p h
  | add q i c D A B hx hz ih =>
    exact Run.nextRel (relProducts p q) v c D A B hv hx hz ih

end Ordered

end
end SectionConjecture.LogBound.TorusCovariance
