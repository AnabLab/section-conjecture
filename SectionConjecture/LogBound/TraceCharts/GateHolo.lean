import SectionConjecture.LogBound.MovingGates.Route
import SectionConjecture.LogBound.InternalSheets.Holo

/-!
# Holomorphy of moving gates in holomorphic markings

Part of (I4) of #2120: the window of the cover has point gates whose
moving gate `MovingGates.gate` is taken at markings that vary with the
lift. If the markings vary holomorphically on `V`, so do the entries
of the gate and of its inverse.

The gate is a polynomial expression in the values of the markings and
commutes with ring maps (`MovingGates.gate_map`). So take the gate
over the ring of functions that are holomorphic on `V`
(`holoSubring`) and evaluate at each point. This avoids
differentiating the jet steps.

* `holoSubring V`: the functions `E → ℂ` holomorphic on `V`.
* `holo_gate`, `holo_gate_inv`: the moving gate and its inverse at
  markings `Γ i p` with `p ↦ Γ i p f` holomorphic on `V` for every `f`
  are entrywise holomorphic on `V` (`InternalSheets.Holo`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence MovingGates MarkedCharts InternalSheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The functions holomorphic on `V`, as a subring of all functions. -/
def holoSubring (V : Set E) : Subring (E → ℂ) where
  carrier := {f | DifferentiableOn ℂ f V}
  mul_mem' hf hg := hf.mul hg
  one_mem' := differentiableOn_const 1
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiableOn_const 0
  neg_mem' hf := hf.neg

/-- Evaluation of holomorphic functions at a point. -/
def holoEval (V : Set E) (p : E) : holoSubring V →+* ℂ :=
  (Pi.evalRingHom (fun _ : E => ℂ) p).comp (holoSubring V).subtype

/-- The constants, as holomorphic functions. -/
def holoConst (V : Set E) (σ : qbar →+* ℂ) : qbar →+* holoSubring V :=
  ((Pi.constRingHom E ℂ).comp σ).codRestrict (holoSubring V)
    fun c => differentiableOn_const (σ c)

/-- A family of markings that vary holomorphically on `V`, as markings
with values in the holomorphic functions. -/
def holoMarking {R : Type*} [Semiring R] (V : Set E) (Γ : E → (R →+* ℂ))
    (hΓ : ∀ f, DifferentiableOn ℂ (fun p => Γ p f) V) : R →+* holoSubring V :=
  (RingHom.pi Γ).codRestrict (holoSubring V) hΓ

variable {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  (ρ : M.G → Equiv.Perm L) (D m : ℕ) {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm L)
  {V : Set E} (σ : qbar →+* ℂ) (Γ : Fin (n + 1) → E → (M.F.A →+* ℂ))
  (hΓ : ∀ i f, DifferentiableOn ℂ (fun p => Γ i p f) V)

include hΓ in
/-- **The moving gate at holomorphic markings is holomorphic.** -/
theorem holo_gate : Holo V fun p => (gate σ ρ D m shear (fun i => Γ i p)).val := by
  intro a b
  let Γ' := fun i => holoMarking V (Γ i) (hΓ i)
  have h (p : E) : (gate σ ρ D m shear (fun i => Γ i p)).val a b =
      ((gate (holoConst V σ) ρ D m shear Γ').val a b).1 p := by
    have e := congrFun (congrFun (gate_map (holoConst V σ) ρ D m shear Γ' (holoEval V p)) a) b
    exact e.symm
  simp only [h]
  exact ((gate (holoConst V σ) ρ D m shear Γ').val a b).2

include hΓ in
/-- **The inverse moving gate at holomorphic markings is holomorphic.** -/
theorem holo_gate_inv : Holo V fun p => (gate σ ρ D m shear (fun i => Γ i p))⁻¹.val := by
  intro a b
  let Γ' := fun i => holoMarking V (Γ i) (hΓ i)
  have h (p : E) : (gate σ ρ D m shear (fun i => Γ i p))⁻¹.val a b =
      ((gate (holoConst V σ) ρ D m shear Γ')⁻¹.val a b).1 p := by
    have e := congrFun (congrFun (gate_inv_map (holoConst V σ) ρ D m shear Γ' (holoEval V p)) a) b
    exact e.symm
  simp only [h]
  exact ((gate (holoConst V σ) ρ D m shear Γ')⁻¹.val a b).2

end

end SectionConjecture.LogBound.TraceCharts
