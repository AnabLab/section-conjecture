import OAI.NumberTheory.ShaAV.Pow.Points
import OAI.NumberTheory.ShaAV.Statement.Points
import SectionConjecture.LogBound.Markings.Torus

/-!
# Torsion bases at all embeddings of a marking

Descend a complex marking from the period lattice to the algebraic
closure of the ground field and transfer it to any algebraically
closed field. In particular the group of records on the generic
fiber in Proposition 12.1 has rank exactly twice the dimension.
-/

open SAV
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.Marking

noncomputable section

open Vertical

variable {k : Type} [Field k] {h n : ℕ}

namespace Basis

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem annihilated (b : Basis h n A) (z : Records h n) : n • b.map z = 0 := by
  rw [← map_nsmul, killed, map_zero]

/-- Change points via an injective map which is onto the n-torsion. -/
def image (b : Basis h n A) (f : A →+ B) (hf : Function.Injective f)
    (hs : ∀ y : B, n • y = 0 → ∃ x, n • x = 0 ∧ f x = y) : Basis h n B where
  map := f.comp b.map
  inj := hf.comp b.inj
  onto y hy := by
    obtain ⟨x, hx, hxy⟩ := hs y hy
    obtain ⟨z, hz⟩ := b.onto x hx
    exact ⟨z, (congrArg f hz).trans hxy⟩

theorem preimage (b : Basis h n B) (f : A →+ B) (hf : Function.Injective f)
    (hs : ∀ y : B, n • y = 0 → ∃ x, n • x = 0 ∧ f x = y) :
    ∃ a : Basis h n A, ∀ z, f (a.map z) = b.map z := by
  choose g hg using fun z => hs (b.map z) (b.annihilated z)
  have he (z) := (hg z).2
  refine ⟨⟨⟨⟨g, hf (by rw [he, map_zero, map_zero])⟩, ?_⟩, ?_, ?_⟩, he⟩
  · intro x y
    change g (x + y) = g x + g y
    apply hf
    rw [he, map_add, map_add, he, he]
  · intro x y hxy
    exact b.inj ((he x).symm.trans ((congrArg f hxy).trans (he y)))
  · intro x hx
    obtain ⟨z, hz⟩ := b.onto (f x) (by rw [← map_nsmul, hx, map_zero])
    exact ⟨z, hf ((he z).trans hz)⟩

variable [CharZero k] {G : AbVar k}
  {F L : Type} [Field F] [Algebra k F] [IsAlgClosed F] [Field L] [Algebra k L]

/-- The same marking after embedding the algebraically closed constants. -/
def extend (b : Basis h n (G.Point F)) (e : F →ₐ[k] L) (hn : 0 < n) :
    Basis h n (G.Point L) :=
  b.image (G.map e) (G.map_injective e) (PowAPI.desc G hn e)

theorem descend (b : Basis h n (G.Point L)) (e : F →ₐ[k] L) (hn : 0 < n) :
    ∃ a : Basis h n (G.Point F), ∀ z, G.map e (a.map z) = b.map z :=
  b.preimage (G.map e) (G.map_injective e) (PowAPI.desc G hn e)

/-- Full-rank bases over the generic and local fields in §12. -/
theorem exists_for [Algebra.IsAlgebraic ℚ k] (G : AbVar k) (F : Type)
    [Field F] [Algebra k F] [IsAlgClosed F] {a : ℕ}
    (ha : topologicalKrullDim G.sch.left = (a : WithBot ℕ∞)) (hn : 0 < n) :
    Nonempty (Basis (2 * a) n (G.Point F)) := by
  let : Algebra k ℂ := (IsAlgClosed.lift (R := ℚ) (S := k) (M := ℂ)).toRingHom.toAlgebra
  let := AGp.ExpTheory.assembled
  have : NeZero n := ⟨hn.ne'⟩
  have hd : (model G).dim = a := by
    rw [model_dimension] at ha
    exact_mod_cast ha
  obtain ⟨m, hm⟩ := (model_abVar G).exists_mark_dim (base k ℂ)
  let E := algebraicClosure k F
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  let e : E →ₐ[k] ℂ := IsAlgClosed.lift
  obtain ⟨b, _⟩ := (complex m hm n).descend e hn
  rw [← hd]
  exact ⟨b.extend E.val hn⟩

end Basis

end
end SectionConjecture.LogBound.Marking
