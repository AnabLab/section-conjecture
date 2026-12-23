import SectionConjecture.LogBound.SmallDivision.Descent
import SectionConjecture.LogBound.SmallDivision.Vertical
import SectionConjecture.LogBound.Division.Common

/-!
# The actual local tuple of (12.5)

Take the small division of the multiple on the fixed patch. Use the
section of the vector extension at that point. In particular, the
vertical logarithm includes the correction by the discrepancy of the
two sections.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV AV.Local Vertical Vertical.Coefficients Coordinates Division SmallDivision
open scoped Classical

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}

namespace Original.Charts

omit [Algebra k (PadicAlgCl p)] in
theorem prime_small (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

variable (W : Patch T (PadicAlgCl p)) (z : ρ → l.T.R)

/-- The canonical coordinates at the division point and the horizontal
and vertical slots in (12.5). -/
def dividedTuple (s : l.Multiple) (b : W.ball.Point) (r : ℕ) :=
  (s.logTuple z).divide l.sectionAtZero (2 ^ r)
    (W.ball.root W.ball.padic x.odd (prime_small p) r b).val

/-- The center and all the local entries are defined over the same
finite coefficient field. -/
structure LocalData (S : Finset (PadicAlgCl p)) (s : l.Multiple) where
  center : W.ball.Point
  actual : center.val = s.q
  defined : ∀ r j, (dividedTuple W z s center r).entries u j ∈ field ℚ_[p] S

variable {W z}

namespace LocalData

variable {S : Finset (PadicAlgCl p)} {s : l.Multiple} (d : LocalData W z S s)

def root (r : ℕ) := W.ball.root W.ball.padic x.odd (prime_small p) r d.center

theorem point (r : ℕ) :
    2 ^ r • l.T.toChart.point (d.root r).val = l.T.toChart.point s.q := by
  rw [root, W.ball.point_root, d.actual]

theorem allowed (r : ℕ) : T.Allowed r (d.root r).val := W.allowed _ _

theorem logged (r : ℕ) :
    let t := l.sectionAtZero
    let a := dividedTuple W z s d.center r
    ∃ v : l.T.R → PadicAlgCl p, t.Logged (l.φ.W.family.map (d.root r).val t.val) v a.v ∧
      a.z = v ∘ z :=
  s.logTuple_divide (by positivity : 0 < (2 : ℕ) ^ r) z _ (d.point r)

end LocalData

end Original.Charts
end
end SectionConjecture.LogBound.Counterexample
