import SectionConjecture.LogBound.AbelianPanel.DivisionRecord
import SectionConjecture.LogBound.Markings.Torus
import SectionConjecture.LogBound.PathCoordinates.Marks

/-!
# The marked division point of a logarithmic record

For #2720, relativepaths 23–53. The root is the exponential of the
divided logarithm. Identify the marked torsion basis at precisely the
specified level, so the very same integral vector that controls the
boundary row can be read as a path label.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open AGp

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ} [ExpTheory]
    (m : G.Mark (base H) (Fin h)) (hm : m.Integral) (hg : G.Good)
    (N : ℕ) [NeZero N]

/-- The full level-N marking obtained from the chosen cycles. -/
def cycleBasis : Marking.Basis h N (G.pt (base H)) :=
  (Marking.Basis.standard h N).transport (m.torus hg hm)

theorem cycleBasis_reduce (z : Fin h → ℤ) :
    (cycleBasis m hm hg N).map (Marking.reduce N z) = AGp.divide N (m.int hm z) := by
  change m.torus hg hm ((Marking.Basis.standard h N).map (Marking.reduce N z)) = _
  rw [Marking.Basis.standard_reduce, Mark.torus_cast]
  change G.exp (base H) (m.real (fun i => (z i : ℝ) / N)) = _
  rw [AGp.divide, ← m.period_int hm, ← m.period_real, ← map_smul]
  apply congrArg (G.exp (base H))
  apply congrArg m.period
  funext i
  simp [div_eq_mul_inv, mul_comm]

/-- The path marking at a given logarithm of the endpoint. -/
def markOfLog {Y : G.pt (base H)} (L : G.Lie (base H)) (e : G.exp (base H) L = Y) :
    PathCoordinates.Mark h N Y where
  root := G.exp (base H) ((N : ℂ)⁻¹ • L)
  projects := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀
      (Nat.cast_ne_zero.mpr (NeZero.ne N)), e]
  basis := cycleBasis m hm hg N

/-- The geometric point of the signed record is exactly the chosen
division point, for any choice of its logarithm. -/
theorem markOfLog_record (E : G.VecExt) (D : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (v : H.Mark) (LY LD : E.total.Lie (base H))
    (hY : E.total.exp (base H) LY = atMark E.total ((N • 𝟙 E.total).pt _ D) v)
    (hD : E.total.exp (base H) LD = atMark E.total D v)
    {Y : G.pt (base H)} (e : G.exp (base H) (E.p.d (base H) LY) = Y) :
    (markOfLog m hm hg N _ e).point
        (Marking.reduce N (divisionRecord E m hm (divisionCycle E N D v LY LD hY hD))) =
      atMark G (E.p.pt _ D) v := by
  simp only [PathCoordinates.Mark.point, markOfLog, cycleBasis_reduce]
  exact divisionRecord_point E m hm N (NeZero.ne N) D v LY LD hY hD

end SectionConjecture.LogBound.AbelianPanel
