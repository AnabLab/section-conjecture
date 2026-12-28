import OAI.NumberTheory.Transcendence.Basic
import SectionConjecture.LogBound.TorusCharts.MarkingOrder
import SectionConjecture.LogBound.TraceCharts.MarkingAlgebra

/-!
# Algebraic sheets in the prescribed row order

Trmark 269–273, 309–318 and trmean 217–250. Keep the chosen order
of the lifts and of the markings over each lift. The joint point
is fixed before repeating a marking over its windows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence TorusCharts

variable {A N D k Γ : Type} [CommRing A] [CommRing N] [CommRing D]
  [Algebra A N] [Algebra N D]
  [Field k] [Fintype Γ] [Nonempty Γ]

variable (b : A →+* k) (χ : k →+* qbar)
  (r : MarkingOrder Γ (fun x : Sol b N => Sol x.toRingHom D))

/-- Use exactly the marking at the given position, for all its windows. -/
noncomputable def orderedSheet (i : Fin r.marks) : D →+* qbar :=
  χ.comp (r.marked i).2.toRingHom

/-- Its restriction is the chosen representative of the lift. -/
theorem orderedSheet_cover (i : Fin r.marks) :
    (orderedSheet b χ r i).comp (algebraMap N D) = χ.comp (r.base (r.lift i)).toRingHom :=
  RingHom.ext fun x => congrArg χ ((r.marked i).2.commutes x)

variable [Algebra A D] [IsScalarTower A N D]

/-- Every marking restricts to the same algebraic point downstairs. -/
theorem orderedSheet_base (i : Fin r.marks) (x : A) :
    orderedSheet b χ r i (algebraMap A D x) = χ (b x) := by
  rw [IsScalarTower.algebraMap_apply A N D]
  exact (RingHom.congr_fun (orderedSheet_cover b χ r i) _).trans
    (congrArg χ ((r.base (r.lift i)).commutes x))

/-- Distinct markings give distinct points before taking windows. -/
theorem orderedSheet_injective : Function.Injective (orderedSheet b χ r) := by
  let z : Fin r.marks ≃ Sol b D := r.marked.trans (MarkingAlgebra.towerEquiv N b).symm
  intro i j h
  refine z.injective (Sol.ext fun x => χ.injective ?_)
  exact RingHom.congr_fun h x

/-- Repeat each continued marking in all its windows, in any
prescribed order. The graph point itself is fixed before this step. -/
def repeatSheets {X M I : Type} {w : ℕ} (a : M ↪ X × Fin 1)
    (o : I ≃ M × Fin w) : I ↪ X × Fin w where
  toFun i := ((a (o i).1).1, (o i).2)
  inj' := by
    intro i j h
    have hx := congrArg Prod.fst h
    have hw := congrArg Prod.snd h
    exact o.injective (Prod.ext (a.injective (Prod.ext hx (Subsingleton.elim _ _))) hw)

end SectionConjecture.LogBound.TraceCharts
