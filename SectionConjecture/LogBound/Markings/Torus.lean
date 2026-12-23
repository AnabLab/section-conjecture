import OAI.NumberTheory.Transcendence.MixedTate.Andre.Integral
import SectionConjecture.LogBound.Extension.Algebraic
import SectionConjecture.LogBound.Markings.Levels

/-!
# Integral period coordinates and full torsion markings

Use the integral marking and the torus equivalence of MixedTate to
obtain the full rank in Proposition 12.1 (`prop:two`). In particular
the Euclidean translation by a record divided by the level and the
algebraic translation can be compared in the very same marking.
-/

open SAV
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.Marking

noncomputable section

open Vertical

variable {k : Type} [Field k] {h n : ℕ}

open AGp.Mark

namespace Basis

/-- Transport a full torsion marking across an additive equivalence. -/
def transport {A B : Type} [AddCommGroup A] [AddCommGroup B] (b : Basis h n A)
    (e : A ≃+ B) : Basis h n B where
  map := e.toAddMonoidHom.comp b.map
  inj := e.injective.comp b.inj
  onto x hx := by
    obtain ⟨z, hz⟩ := b.onto (e.symm x) (by rw [← map_nsmul, hx, map_zero])
    exact ⟨z, show e (b.map z) = x by rw [hz, e.apply_symm_apply]⟩

/-- All n-torsion on the standard compact torus, in integral coordinates. -/
def standard (h n : ℕ) [NeZero n] : Basis h n (Torus (Fin h)) where
  map := {
    toFun := fun x i => ZMod.toAddCircle (x i)
    map_zero' := funext fun _ => map_zero _
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
  }
  inj x y hxy := funext fun i => ZMod.toAddCircle_injective n (congrFun hxy i)
  onto x hx := by
    have he (i : Fin h) : ∃ j : ZMod n, ZMod.toAddCircle j = x i := by
      have ht : n • x i = 0 := congrFun hx i
      obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp ht
      refine ⟨m, ?_⟩
      rw [ZMod.toAddCircle_natCast]
      simpa only [mul_one] using hm
    choose z hz using he
    exact ⟨z, funext hz⟩

theorem standard_reduce [NeZero n] (v : Fin h → ℤ) :
    (standard h n).map (reduce n v) = mkTorus (fun i => (v i : ℝ) / n) :=
  funext fun _ => ZMod.toAddCircle_intCast _

variable [Algebra k ℂ] [AGp.ExpTheory] {G : AbVar k}
  (m : (model G).Mark (base k ℂ) (Fin h)) (hm : m.Integral)

/-- The marking supplied by a specified integral period basis. -/
def complex (n : ℕ) [NeZero n] : Basis h n (G.Point ℂ) :=
  (standard h n).transport ((m.torus (model_abVar G).toGood hm).trans (points G ℂ).symm)

theorem complex_reduce [NeZero n] (v : Fin h → ℤ) :
    points G ℂ ((complex m hm n).map (reduce n v)) = m.param (fun i => (v i : ℝ) / n) := by
  change points G ℂ ((points G ℂ).symm
    (m.torus (model_abVar G).toGood hm ((standard h n).map (reduce n v)))) = _
  rw [AddEquiv.apply_symm_apply, standard_reduce, torus_cast]

end Basis

end
end SectionConjecture.LogBound.Marking
