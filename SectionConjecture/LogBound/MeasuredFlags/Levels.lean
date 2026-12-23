import SectionConjecture.LogBound.MeasuredFlags.States

/-!
# The single levels of the five flags

Section 16 and Lemma 17.3. Both kinds of products,
the graph, and the first-register copies are evaluated on the
same two states.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Ranks Flags
open Shear (twice whole)
open Active Active.Stage

variable {u v w : ℕ → ℕ} {c N : ℕ} {U : Ultrafilter (Stage u v c)}
variable {r : ℕ → Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]

variable {P : States r w u v c} {hU : Tendsto Stage.world U.toFilter World.good}

/-- The limit on the paired register for a single ordinary level. -/
def Gives (P : States r w u v c) (U : Ultrafilter (Stage u v c))
    (X : Restrictions (fun k => (r k).AB)) (a : ℝ) : Prop :=
  Tendsto (Register.reading P.both (Register.both w X)) U.toFilter (𝓝 a)

namespace Values

variable (x : Values P hU)

/-- No loss at the zero subgroup of the first register. -/
theorem m_zero : x.m ⊥ = 0 :=
  tendsto_nhds_unique (x.first ⊥)
    (Shear.limit_bot (A := fun i => (r (w i)).A) hU P.left)

/-- No loss at the zero subgroup of the scalar register. -/
theorem n_zero : x.n ⊥ = 0 :=
  tendsto_nhds_unique (x.second ⊥)
    (Shear.limit_bot (A := fun i => (r (w i)).B) hU P.right)

variable (b : Ready P hU N)
variable (S : Restrictions (fun k => (r k).A)) (T : Restrictions (fun k => (r k).B))

include b in
/-- Sum formula for a general sheared product. -/
theorem shifted (f : ∀ k, (r k).B →+ (r k).A)
    (ha : ∀ᶠ q in U.toFilter, P.Compatible (fun j => f (w j)) q) :
    Gives P U (Shear.test f S T) (x.m S + x.n T) :=
  P.limit_add hU ha (uniform hU (b.orders.first b.square))
    (uniform hU (b.orders.second b.square))
    (S := Register.along w S) (T := Register.along w T) (x.first S) (x.second T)

include b

/-- The scalar inclusion appearing in the graded flag. -/
theorem pair_limit :
    Gives P U (fun k => (r k).pair (S k) (T k)) (x.m S + x.n T) :=
  x.shifted b S T (fun k => (r k).f) b.inclusion

/-- Unchanged product before the first nontrivial shear. -/
theorem plain : Gives P U (fun k => (S k).prod (T k)) (x.m S + x.n T) := by
  rw [← Shear.test_zero S T]
  exact x.shifted b S T 0 (P.compatible_zero hU)

/-- Copy of a subgroup of the first register. -/
theorem copy : Gives P U (fun k => (r k).copy (S k)) (x.m S) := by
  simpa only [x.n_zero, add_zero] using! x.plain b S ⊥

/-- The graph of f has the length of the whole second register. -/
theorem graph : Gives P U (fun k => (r k).graph) (x.n ⊤) := by
  simpa only [x.m_zero, zero_add] using! x.pair_limit b ⊥ ⊤

/-- The repeated top term at the start of V. -/
theorem top : Gives P U ⊤ (x.m ⊤ + x.n ⊤) := by
  have e : (fun k => (⊤ : AddSubgroup (r k).A).prod (⊤ : AddSubgroup (r k).B)) =
      (⊤ : Restrictions (fun k => (r k).AB)) := by
    funext k
    ext z
    simp
  rw [← e]
  exact x.plain b ⊤ ⊤

end Values

end
end SectionConjecture.LogBound.MeasuredFlags
