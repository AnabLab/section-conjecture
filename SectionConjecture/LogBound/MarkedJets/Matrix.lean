import SectionConjecture.LogBound.MarkedJets.Roots

/-!
# Vanishing and a common complex rank on the marked coordinates

Lemmas 12.2 and 17.1. Use the very same divided tuple for
the vanishing equations and the rank pivot in the common
Taylor matrix.
-/

namespace SectionConjecture.LogBound.MarkedJets

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {S : r.Selected E D B W t i} {j : S.C.sample.R.reps}

variable {v : Point H S j} (g : Roots v)

/-- Algebraic coordinates of the common centre, with one entry
for every group and logarithm variable of (12.5). -/
def entries (n : ℕ) : Slots σ ρ f.π.a → k :=
  ((D.evaluate v.g z).divide l.sectionAtZero (2 ^ n) (g.q n)).entries u

omit [IsAlgClosed k] in
/-- Under the local embedding these are precisely the entries
at the marked representative, including the chosen root. -/
theorem realizes (n : ℕ) :
    (Algebra.ofId k ℂ_[p]) ∘ entries g n =
      ((D.evaluate (S.lifted.eval j) z).divide l.sectionAtZero (2 ^ n)
        (S.lifted.root S.admissible n j).val).entries u := by
  rw [entries, ← Tuple.map_entries, exact_tuple g]

omit [IsAlgClosed k] in
/-- Every polynomial on the fixed list vanishes at this
very point, at every cut-off. -/
theorem vanish (n R : ℕ) :
    ∀ j, MvPolynomial.aeval (entries g n) (H.list.rows n R j) = 0 :=
  (H.valid v.g v.avoid (AlgHom.id k k) n (g.q n) (g.divides n) (g.allowed n n)).1 R

variable [Finite σ] [Finite ρ] [Algebra.IsAlgebraic ℚ k]

omit [IsAlgClosed k] in
/-- Use one pivot over the ground field. Its size records the
complex rank for all embeddings. -/
theorem pivot (n R a : ℕ) (ha : a + 1 ≤ R) :
    ∃ J : Pivot (matrix (a + 1) (algebraMap k k) (entries g n) (H.list.rows n R)),
      Nat.card (Column (Slots σ ρ f.π.a) (a + 1)) - J.index.1.val ≤
        (a + 1) ^ (2 * f.π.a - 1) ∧
      ∀ w : k →+* ℂ, J.index.1.val =
        Module.finrank ℂ (Jet.images (a + 1) w (entries g n) (H.list.rows n R)) :=
  H.list.jet_pivot (H.valid v.g v.avoid) (AlgHom.id k k) n
    (g.q n) (g.divides n) (g.allowed n n) a R ha

end
end SectionConjecture.LogBound.MarkedJets
