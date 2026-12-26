import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Room
import OAI.NumberTheory.Transcendence.AffineSol
import SectionConjecture.LogBound.MarkedCharts.Basic

/-!
# The local sheet algebras at the vertices of a path

Part (I4a) of the window of the cover in #2120 (trmark 189–209). At each vertex of a path the
level of a marked chart has a finite étale family over a chart of the vertex: openai/math's
root room `PuiseuxBounds.Room c F e`. Its base `r.D` is the polynomial ring `A[X]` localized at
`shade C c e`, and its algebra `r.E` is finite étale over `r.D`. The line coordinate becomes
`c + X ^ e` (`Room.line`). At an ordinary vertex `e = 1`, and `X` is the arc of the vertex. At
the cusp, `e` is the root order of the marked chart, and `X` is the root of the cusp variable.

This file takes the central fibre of a room over a ring `E`, given a map `base : A →+* E` that
sets `X = 0`:
* `ClearOver C c base`: after `base`, the vertex stays apart from the other holes. This is
  exactly the condition for the central map to exist (`exists_central_iff`), because
  `shade C c e` at `X = 0` is `∏ (base c - base i)`.
* `central r h : r.D →+* E`: the central map. It is `base` on `A` and sends `X` to `0`
  (`central_rail`), and it is the only such map (`central_unique`).
* `Sheet r h`: the central fibre `E ⊗[r.D] r.E`, finite étale over `E`. Its points over a point
  `χ` of `E` are the points of the room over `χ ∘ central r h` (`solEquiv`). `res r h` is the
  map `a ↦ 1 ⊗ₜ a`.
* `isDomain`: the base of a room over a domain is a domain.
* `nonempty_room`: a marked chart has a room at its cusp, with its root order
  (`nonempty_room_cusp`), and one at every ordinary vertex (`nonempty_room_ordinary`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial
open scoped TensorProduct

namespace SheetAlgebras

variable {A G E : Type} [CommRing A] [Group G] [CommRing E]

/-- After `base`, the vertex `c` stays apart from the other holes of `C`: each difference
`base c - base i` with `i ≠ c` a hole is a unit. -/
def ClearOver (C : PuncturedLineData A) (c : A) (base : A →+* E) : Prop :=
  ∀ i ∈ C.holes, i ≠ c → IsUnit (base c - base i)

variable {C : PuncturedLineData A} {c : A} {base : A →+* E}

/-- At `X = 0`, `shade C c e` becomes `∏ (base c - base i)` over the other holes. -/
theorem isUnit_shade_iff (e : ℕ+) :
    IsUnit (eval₂RingHom base 0 (shade C c e)) ↔ ClearOver C c base := by
  classical
  rw [coe_eval₂RingHom, eval_shade, zero_pow e.pos.ne', IsUnit.prod_iff]
  refine ⟨fun h i hi ne => ?_, fun h i hi => ?_⟩
  · simpa using h i (Finset.mem_erase.mpr ⟨ne, hi⟩)
  · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
    rw [zero_add]
    exact h i mem ne

variable {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)

/-- **The central map** of a room: `base` on `A`, and `X ↦ 0`. -/
def central (h : ClearOver C c base) : r.D →+* E :=
  IsLocalization.Away.lift (shade C c e) ((isUnit_shade_iff e).mpr h)

variable (h : ClearOver C c base)

theorem central_algebraMap (p : A[X]) :
    central r h (algebraMap A[X] r.D p) = p.eval₂ base 0 :=
  IsLocalization.Away.lift_eq (shade C c e) ((isUnit_shade_iff e).mpr h) p

theorem central_rail :
    (central r h).comp (algebraMap A[X] r.D) = eval₂RingHom base 0 :=
  RingHom.ext (central_algebraMap r h)

/-- The central map is the only map from the base of the room that is `base` on `A` and sends
`X` to `0`. -/
theorem central_unique (φ : r.D →+* E)
    (hφ : φ.comp (algebraMap A[X] r.D) = eval₂RingHom base 0) : φ = central r h :=
  IsLocalization.ringHom_ext (Submonoid.powers (shade C c e)) (hφ.trans (central_rail r h).symm)

/-- The central map exists exactly when the vertex stays apart from the other holes. -/
theorem exists_central_iff :
    (∃ φ : r.D →+* E, φ.comp (algebraMap A[X] r.D) = eval₂RingHom base 0) ↔
      ClearOver C c base := by
  refine ⟨fun ⟨φ, hφ⟩ => (isUnit_shade_iff e).mp ?_, fun h => ⟨central r h, central_rail r h⟩⟩
  rw [← hφ, RingHom.comp_apply]
  exact (IsLocalization.Away.algebraMap_isUnit (shade C c e)).map φ

/-- **The sheet algebra** of the room over `E`: the central fibre `E ⊗[r.D] r.E` along the
central map. -/
def Sheet : Type :=
  letI := (central r h).toAlgebra
  E ⊗[r.D] r.E

instance : CommRing (Sheet r h) :=
  letI := (central r h).toAlgebra
  by exact (inferInstance : CommRing (E ⊗[r.D] r.E))

instance : Algebra E (Sheet r h) :=
  letI := (central r h).toAlgebra
  by exact (inferInstance : Algebra E (E ⊗[r.D] r.E))

instance : Module.Finite E (Sheet r h) :=
  letI := (central r h).toAlgebra
  by exact (inferInstance : Module.Finite E (E ⊗[r.D] r.E))

instance : Algebra.Etale E (Sheet r h) :=
  letI := (central r h).toAlgebra
  by exact (inferInstance : Algebra.Etale E (E ⊗[r.D] r.E))

/-- A free room gives a free sheet algebra. -/
instance [Module.Free r.D r.E] : Module.Free E (Sheet r h) :=
  letI := (central r h).toAlgebra
  by exact (inferInstance : Module.Free E (E ⊗[r.D] r.E))

/-- The restriction of the room to its central fibre: `a ↦ 1 ⊗ₜ a`. -/
def res : r.E →+* Sheet r h :=
  letI := (central r h).toAlgebra
  (Algebra.TensorProduct.includeRight : r.E →ₐ[r.D] E ⊗[r.D] r.E).toRingHom

/-- On the base of the room, the restriction is the central map. -/
theorem res_algebraMap (x : r.D) :
    res r h (algebraMap r.D r.E x) = algebraMap E (Sheet r h) (central r h x) := by
  let := (central r h).toAlgebra
  exact (Algebra.TensorProduct.includeRight (R := r.D) (A := E) (B := r.E)).commutes x

/-- On `A`, the restriction of the room is `base`. -/
theorem res_rail (p : A[X]) :
    res r h (r.rail p) = algebraMap E (Sheet r h) (p.eval₂ base 0) := by
  rw [Room.rail, RingHom.comp_apply, res_algebraMap, central_algebraMap]

/-- **The points of the sheet algebra** over a point `χ` of `E` are the points of the room
over `χ ∘ central r h`, by restriction along `res r h`. -/
def solEquiv {Ω : Type} [CommRing Ω] (χ : E →+* Ω) :
    Sol χ (Sheet r h) ≃ Sol (χ.comp (central r h)) r.E :=
  letI := (central r h).toAlgebra
  Sol.tensorEquiv (σ := χ) (S := E) (A := r.E)

@[simp] theorem solEquiv_apply {Ω : Type} [CommRing Ω] (χ : E →+* Ω) (x : Sol χ (Sheet r h))
    (a : r.E) : solEquiv r h χ x a = x (res r h a) :=
  rfl

/-- The base of a room over a domain is a domain: `shade C c e` is monic. -/
theorem isDomain [IsDomain A] : IsDomain r.D := by
  have monic : (shade C c e).Monic := by
    classical
    exact monic_prod_of_monic _ _ fun i _ => monic_X_pow_add_C _ e.pos.ne'
  exact IsLocalization.isDomain_of_le_nonZeroDivisors r.D
    (M := Submonoid.powers (shade C c e))
    (powers_le_nonZeroDivisors_of_noZeroDivisors monic.ne_zero)

section Rooms

open MarkedCharts

variable {S : Bottom} (M : MarkedChart S)

/-- **The rooms of a marked chart.** At a vertex `c` whose root order `e` is divisible by the
order of the level group when `c` is a hole, the level has a room, by openai/math's
`room_exists` and the root extension law (`MarkedCharts.rootLaw`). -/
theorem nonempty_room (c : S.A) (e : ℕ+) (pitch : Pitch S.C c M.G e) :
    Nonempty (Room (C := S.C) c M.F e) := by
  have := rootLaw
  exact room_exists M.F pitch

/-- The room at the cusp of the bottom data, with the root order of the chart. -/
theorem nonempty_room_cusp : Nonempty (Room (C := S.C) S.c M.F M.e) :=
  nonempty_room M S.c M.e M.pitch

/-- The room at an ordinary vertex, with any root order (`1` in the path construction). -/
theorem nonempty_room_ordinary {c : S.A} (hc : c ∉ S.C.holes) (e : ℕ+) :
    Nonempty (Room (C := S.C) c M.F e) :=
  nonempty_room M c e fun h => absurd h hc

end Rooms

end SheetAlgebras

end

end SectionConjecture.LogBound.TraceCharts
