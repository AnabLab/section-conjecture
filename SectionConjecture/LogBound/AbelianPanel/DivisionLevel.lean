import SectionConjecture.LogBound.AbelianPanel.DivisionRows
import SectionConjecture.LogBound.PathLifts.Cut

/-!
# Restricting a logarithmic marking to a shorter level

Multiplication by the quotient of the levels projects both the divided
logarithm and the divided periods. Thus a chart cut from a long marking
has the same root and cycle basis as the marking at the retained level.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open AGp

namespace SectionConjecture.LogBound.AbelianPanel

variable {h n M N : ℕ}

private lemma eq_of_root_and_cycles {A : Type} [AddCommGroup A] {Y : A}
    (p q : PathCoordinates.Mark h N Y) (hr : p.root = q.root)
    (hc : ∀ z : Fin h → ℤ,
      p.basis.map (Marking.reduce N z) = q.basis.map (Marking.reduce N z)) : p = q := by
  have hb : p.basis.map = q.basis.map := by
    apply DFunLike.ext
    intro z
    simpa only [Marking.reduce_reps] using hc (Marking.reps z)
  rcases p with ⟨x, _, ⟨f, _, _⟩⟩
  rcases q with ⟨y, _, ⟨g, _, _⟩⟩
  change x = y at hr
  change f = g at hb
  subst y
  subst g
  rfl

variable {H : Hall} {G : AGp (Sp H.E)}

private lemma project_divided_exp (e : n = M * N) (hM : M ≠ 0) (L : G.Lie (base H)) :
    M • G.exp (base H) ((n : ℂ)⁻¹ • L) = G.exp (base H) ((N : ℂ)⁻¹ • L) := by
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, e, Nat.cast_mul,
    mul_comm (M : ℂ) (N : ℂ), mul_inv_rev, mul_smul,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hM)]

variable [ExpTheory]

/-- Cutting a logarithmic marking at any divisor preserves its integral cycles. -/
theorem cut_markOfLog (m : G.Mark (base H) (Fin h)) (hm : m.Integral) (hg : G.Good)
    [NeZero n] [NeZero N] {Y : G.pt (base H)} (L : G.Lie (base H))
    (hL : G.exp (base H) L = Y) (e : n = M * N) (hM : M ≠ 0) :
    PathLifts.cut (markOfLog m hm hg n L hL) e hM (NeZero.ne N) =
      markOfLog m hm hg N L hL := by
  refine eq_of_root_and_cycles _ _ (project_divided_exp e hM L) ?_
  intro z
  refine (PathLifts.cycle (markOfLog m hm hg n L hL) e hM (NeZero.ne N) z).trans ?_
  change M • (cycleBasis m hm hg n).map (Marking.reduce n z) =
    (cycleBasis m hm hg N).map (Marking.reduce N z)
  rw [cycleBasis_reduce, cycleBasis_reduce]
  exact project_divided_exp e hM (m.int hm z).val

/-- The cut used by a named chart is the local marking at the shorter level. -/
theorem cut_divisionMark (E : G.VecExt) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (hg : G.AbVar) {l b : ℕ} (hl : b ≤ l) (v : H.Mark) :
    PathLifts.cut (divisionMark E m hm Z L hL hg l v)
      (show 2 ^ l = 2 ^ (l - b) * 2 ^ b by rw [← pow_add, Nat.sub_add_cancel hl])
      (by positivity) (by positivity) =
    divisionMark E m hm Z L hL hg b v := by
  exact cut_markOfLog m hm hg.toGood _ (project_log E Z v (L v) (hL v))
    (show 2 ^ l = 2 ^ (l - b) * 2 ^ b by rw [← pow_add, Nat.sub_add_cancel hl])
    (by positivity)

end SectionConjecture.LogBound.AbelianPanel
