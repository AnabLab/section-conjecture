import SectionConjecture.LogBound.Extension.Vector
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation

/-!
# The universal vector extension of §10

Use the existence and dimension theorems proved in OpenAI/math.
The coordinate index on the vector kernel has exactly the dimension
of the original abelian variety. The double dimension h in §12 is
therefore also the dimension of the total group.
-/

open SAV AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.Vertical

open AV

noncomputable section

variable {k : Type} [Field k] {G A : AbVar k} {n a : ℕ}

/-- Compare the dimension over the ground field with the scheme dimension. -/
theorem model_dimension (G : AbVar k) :
    topologicalKrullDim G.sch.left = ((model G).dim : WithBot ℕ∞) := by
  let := AGp.GeometryTheory.assembled
  exact (model_abVar G).semi.good.topologicalKrullDim

/-- A universal vector extension with a basis of its vector kernel. -/
structure Universal (G : AbVar k) (n : ℕ) where
  E : (model G).VecExt
  isUniversal : E.Universal
  coords : E.ker.VectorCoords (Fin n)

namespace Universal

variable (V : Universal G n) (W : Universal A a)

def family : Family G n := bundle V.E V.coords

/-- The action on both sets of coordinates of (12.1). -/
def hom (f : model G ⟶ model A) : V.family.Hom W.family :=
  lifted V.coords W.coords V.isUniversal f

theorem balanced (s : (Sp k).pt ℂ) : V.E.total.Balanced s := by
  let := UVETheory.assembled
  exact V.isUniversal.balanced (model_abVar G).semi s

theorem double (s : (Sp k).pt ℂ) : V.E.total.dim = 2 * (model G).dim := by
  let := UVETheory.assembled
  let := AGp.ExpTheory.assembled
  exact V.isUniversal.dim_av (model_abVar G) s

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Existence before the choices of arithmetic approximations or
projectors. The embedding in the complex numbers is used only to
apply the general existence and dimension results. -/
theorem exists_of_dim (h : topologicalKrullDim G.sch.left = (n : WithBot ℕ∞)) :
    Nonempty (Universal G n) := by
  let := UVETheory.assembled
  let := AGp.ExpTheory.assembled
  let s : (Sp k).pt ℂ := Sp.pt (IsAlgClosed.lift (R := ℚ) (S := k) (M := ℂ)).toRingHom
  obtain ⟨E, hE⟩ := (model_abVar G).exists_universal s
  obtain ⟨ι, hι, ⟨c⟩⟩ := E.vector
  let : Fintype ι := Fintype.ofFinite _
  have hd : (model G).dim = n := by
    rw [model_dimension] at h
    exact_mod_cast h
  have he := hE.dim_av (model_abVar G) s
  rw [E.seq.dim, hd, two_mul] at he
  have hc : Fintype.card ι = n := by
    rw [← c.finrank s, AGp.finrank_lie_eq]
    exact Nat.add_right_cancel he
  exact ⟨⟨E, hE, c.reindex (Fintype.equivFinOfCardEq hc)⟩⟩

theorem exists_for (G : AbVar k) : Nonempty (Universal G (model G).dim) :=
  exists_of_dim (model_dimension G)

end Universal
end
end SectionConjecture.LogBound.Vertical
