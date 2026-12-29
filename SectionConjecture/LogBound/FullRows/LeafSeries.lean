import SectionConjecture.LogBound.FullRows.Leaf
import SectionConjecture.LogBound.FullRows.Marked
import SectionConjecture.LogBound.MovingGates.Eval
import SectionConjecture.LogBound.TateSeeds.Gate

/-!
# Convergence of the actual point gates at infinity

Lemma 22.4, trmark 119–145 and 271–295, trmean 239–255. Pass
from local convergence of the markings to all finite jet orders,
the sampled operator and the two matrices of the leaf gate.
This calculation applies on the working region independently of
any discard used to estimate the matched prices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups
open HodgeBounds FourierGates

variable {J K X Y : Type} [Field K] [Fintype J]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Entrywise absolute convergence, including the inverse. -/
def AbsoluteGate (σ : K →+* ℂ) (z : J → ℂ) (g : Air J K X) : Prop :=
  AbsoluteM σ z g.val ∧ AbsoluteM σ z g.inv

namespace AbsoluteGate

variable {σ : K →+* ℂ} {z : J → ℂ}

theorem one : AbsoluteGate σ z (1 : Air J K X) :=
  ⟨absoluteM_one, absoluteM_one⟩

theorem mul {g h : Air J K X} (hg : AbsoluteGate σ z g) (hh : AbsoluteGate σ z h) :
    AbsoluteGate σ z (g * h) :=
  ⟨hg.1.mul hh.1, hh.2.mul hg.2⟩

theorem kron {g : Air J K X} {h : Air J K Y}
    (hg : AbsoluteGate σ z g) (hh : AbsoluteGate σ z h) :
    AbsoluteGate σ z (glTens (g, h)) :=
  ⟨hg.1.kron hh.1, hg.2.kron hh.2⟩

theorem reindex {g : Air J K X} (hg : AbsoluteGate σ z g) (e : X ≃ Y) :
    AbsoluteGate σ z (glReindex e g) :=
  ⟨fun a b => hg.1 (e.symm a) (e.symm b), fun a b => hg.2 (e.symm a) (e.symm b)⟩

theorem perm (τ : Equiv.Perm X) : AbsoluteGate σ z (glPerm (Puiseux J K) τ) := by
  change AbsoluteM σ z (glPerm (Puiseux J K) τ).val ∧
    AbsoluteM σ z (glPerm (Puiseux J K) τ)⁻¹.val
  rw [glPerm_val, glPerm_inv_val, ← τ.pmat_map (R := K) HahnSeries.C,
    ← τ.symm.pmat_map (R := K) HahnSeries.C]
  exact ⟨absoluteM_map_C σ z _, absoluteM_map_C σ z _⟩

theorem rename {I : Type} [Fintype I] (ψ : I ↪ J) {g : Air I K X}
    (hg : AbsoluteGate σ (z ∘ ψ) g) : AbsoluteGate σ z (renameGate ψ g) :=
  ⟨(absoluteM_rename ψ g.val σ z).2 hg.1, (absoluteM_rename ψ g.inv σ z).2 hg.2⟩

/-- Supply the equation for the actual stored gate over the number field. -/
theorem descend {F : Type} [Field F] (φ : F →+* K) {g : Air J K X}
    (hg : AbsoluteGate σ z g) {u : Air J F X} (hu : upU φ u = g) :
    AbsoluteGate (σ.comp φ) z u := by
  subst g
  exact ⟨(absoluteM_up φ σ z u.val).1 hg.1, (absoluteM_up φ σ z u.inv).1 hg.2⟩

variable {σ₀ : qbar →+* ℂ}

/-- The two sets of variables can share the cusp slot. -/
theorem sample {I I' : Type} [Fintype I] [Fintype I']
    (ψ : I ↪ J) (ψ' : I' ↪ J) {g : Air I qbar X} {h : Air I' qbar Y}
    (hg : AbsoluteGate σ₀ (z ∘ ψ) g) (hh : AbsoluteGate σ₀ (z ∘ ψ') h) :
    AbsoluteGate σ₀ z (sampledOp ψ ψ' g h) :=
  (hg.rename ψ).kron (hh.rename ψ')

/-- Fourier conjugation acts on the two absolutely convergent matrices. -/
theorem pump (js jc : J) (ζ : K) (n d : ℕ) [NeZero n] [NeZero d]
    (h : IsPrimitiveRoot ζ d) {g : Air J K X} (hg : AbsoluteGate σ z g) :
    AbsoluteGate σ z (FourierPump.pumpU js jc ζ n d h g) :=
  ⟨FourierPump.absolute_pump js jc ζ n d σ z _ h hg.1,
    FourierPump.absolute_pump js jc ζ n d σ z _ h hg.2⟩

/-- Convergence after passing to the actual template ports. -/
theorem leaf {A : Type} [Fintype A] [DecidableEq A]
    (js jc : J) (n d : ℕ) [NeZero n] [NeZero d] (φ : K →+* qbar) {ζ : K}
    (h : IsPrimitiveRoot ζ d) (eM : Pump.Hub n d X × A ≃ Y) (τ : Equiv.Perm Y)
    {g : Air J qbar X} (hg : AbsoluteGate σ₀ z g) :
    AbsoluteGate σ₀ z (leafGate js jc n d φ h eM τ g) :=
  (perm τ).mul (((hg.pump js jc _ n d (h.map_of_injective φ.injective)).kron one).reindex eM)

open MarkedCharts MovingGates

/-- Convergence at the substituted vertices suffices for every finite
order, even with arbitrary intermediate permutations. -/
theorem moving {S : Bottom} {M : MarkedChart S} (ρ : M.G → Equiv.Perm X) (D m : ℕ)
    {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm X)
    {γ : Fin (n + 1) → (M.F.A →+* Puiseux J qbar)}
    (hγ : ∀ i f, Absolute σ₀ z (γ i f)) :
    AbsoluteGate σ₀ z (gate HahnSeries.C ρ D m shear γ) :=
  ⟨absoluteM_gate σ₀ z ρ D m shear hγ, absoluteM_gate_inv σ₀ z ρ D m shear hγ⟩

open TateSeeds

/-- The same vertex test on the fibre over the centre gives
the actual stationary seed in its single cusp variable. -/
theorem seed {S : Bottom} {M : MarkedChart S} (U : Coords S)
    (ρ : M.G → Equiv.Perm X) (D m : ℕ) (r : Route S X) (γ : r.Markings M U)
    (hγ : ∀ i y, (γ i).1 y ∈ (fibre U).Rooted)
    {x : Unit → ℂ}
    (ha : ∀ i f, Absolute σ₀ x (substMarking (fibre U) (γ i).1 (hγ i) f)) :
    AbsoluteGate σ₀ x (seedGate ρ D m r γ hγ) :=
  moving ρ D m r.shear ha

/-- Check the two original operators at the two restrictions of
a common palette. The actual equation over the coefficient field
puts the result at precisely the embedding used by the marked row. -/
theorem stored_leaf {I I' A P : Type} [Fintype I] [Fintype I']
    [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    (js jc : J) (n d : ℕ) [NeZero n] [NeZero d] (φ : K →+* qbar) {ζ : K}
    (h : IsPrimitiveRoot ζ d) (eM : Pump.Hub n d (X × Y) × A ≃ P) (τ : Equiv.Perm P)
    (ψ : I ↪ J) (ψ' : I' ↪ J) {g : Air I qbar X} {g' : Air I' qbar Y}
    (hg : AbsoluteGate σ₀ (z ∘ ψ) g) (hg' : AbsoluteGate σ₀ (z ∘ ψ') g')
    {u : Air J K P}
    (hu : upU φ u = leafGate js jc n d φ h eM τ (sampledOp ψ ψ' g g')) :
    AbsoluteGate (σ₀.comp φ) z u :=
  ((sample ψ ψ' hg hg').leaf js jc n d φ h eM τ).descend φ hu

end AbsoluteGate
end
end SectionConjecture.LogBound.FullRows
