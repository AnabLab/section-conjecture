import SectionConjecture.LogBound.LeafLinks.Translate

/-!
# The joint moving and stationary leaf at the issued ports

Trwindow 209–221 and trmean 53–76. The sample index belongs to
the moving factor alone. Pair the Fourier array with the fixed
scalar gate before adjoining the unused copies of the two pages.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter Matrix OAI.Analysis.MatrixNorm
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates
open Schanuel Presentation Circuit Window VolumeComparison Puiseux Groups
open FullRows LeafGates
open scoped Kronecker

variable {I L J F G K : Type} [Field F] [Field G] [Field K]
    [Fintype I] [Fintype L] [Fintype J]

section Raw

variable {X Y X' Y' A B : Type} (n : ℕ)
    (r : X ≃ X') (t : Y ≃ Y')

/-- The belt is attached to the moving page in the pump. The scalar
page and then the padding occupy the two rightmost factors. -/
def jointPorts (A : Type) :
    Fin n × ((X × Y) × A) ≃ (Pump.Hub n 1 X' × Y') × A :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((Equiv.prodAssoc _ _ _).symm.trans ((singleHub n r).prodCongr t)).prodCongr
      (Equiv.refl _))

variable [NeZero n] [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (js jc : I) (rel : Fin n × ((X × Y) × A) ≃ B)
    (φ : F →+* qbar) (χ : G →+* qbar) (ψ : I ↪ J) (ξ : L ↪ J)
    (g : Air I F X') (h : Air L G Y')

local notation "pump₀" => FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g
local notation "order₀" => Equiv.trans (Equiv.symm (jointPorts n r t A)) rel

/-- Install both units in the variables of the bank. A shared cusp slot
is allowed. The scalar unit is the same at every sampling rotation. -/
def jointPump : Air J qbar B :=
  glReindex order₀
    (glTens (sampledOp ψ ξ (upU φ pump₀) (upU χ h), (1 : Air J qbar A)))

/-- No extra coefficient allowance is needed for the Fourier change,
amplifier identities, or the final numbering of ports. -/
theorem jointPump_stored [NumberField K] {ι : K →+* qbar}
    {d : I → ℕ+} {d' : L → ℕ+} {e : J → ℕ+}
    {s : GrowthBudget K d} {s' : GrowthBudget K d'}
    (he : e ∘ ψ = d) (he' : e ∘ ξ = d')
    (hg : Stored ι s (upU φ g)) (hh : Stored ι s' (upU χ h)) :
    Stored ι ((s.rename ψ e).merge (s'.rename ξ e))
      (jointPump n r t js jc rel φ χ ψ ξ g h) := by
  have h₀ : upU φ pump₀ = FourierPump.pumpU js jc (ι 1) n 1
      (IsPrimitiveRoot.one.map_of_injective ι.injective) (upU φ g) := by
    rw [← FourierPump.pumpU_upU js jc 1 n 1 φ IsPrimitiveRoot.one]
    apply Units.ext
    simp only [FourierPump.pumpU_val, map_one]
  unfold jointPump
  rw [h₀]
  exact (stored_sampledOp he he'
    (FourierPump.stored_pumpU js jc 1 n 1 ι IsPrimitiveRoot.one hg) hh).reindex_kron_one _

private theorem lifted_reads (φ : F →+* qbar) (ψ : I ↪ J) (p : Port J qbar .arch)
    {q : Port I F .arch} (hq : q = ⟨p.σ.comp φ, p.z ∘ ψ⟩) {u : Air I F B}
    (ha : q.Absolute u.val ∧ q.Absolute u.inv) :
    Reads p (renameGate ψ (upU φ u)) (q.evalM u.val) (q.evalM u.inv) := by
  refine translated_reads φ (RingHom.id qbar) ψ p.σ rfl hq ?_ ha
  ext i j a
  simp [upU_val]

private theorem descended_reads (ι : K →+* qbar) (σ : qbar →+* ℂ)
    {p : Port J K .arch} (hp : p.σ = σ.comp ι)
    {u : Air J K B} {v : Air J qbar B} (hu : upU ι u = v)
    {M N : Matrix B B ℂ}
    (h : Reads (⟨σ, p.z⟩ : Port J qbar .arch) v M N) : Reads p u M N := by
  subst v
  have ha : AbsoluteGate σ p.z (upU ι u) := ⟨h.abs, h.abs_inv⟩
  have hb : AbsoluteGate p.σ p.z u := hp.symm ▸ ha.descend ι rfl
  refine ⟨hb.1, hb.2, ?_, ?_⟩
  · change Puiseux.evalM p.σ p.z u.val = M
    rw [hp]
    exact h.mat
  · change Puiseux.evalM p.σ p.z u.inv = N
    rw [hp]
    exact h.back

/-- Read the descended unit and its inverse at the joint port. Each
factor uses its own coefficient embedding and its own selected variables. -/
theorem jointPump_reads (ι : K →+* qbar) (σ : qbar →+* ℂ)
    {p : Port J K .arch} {q : Port I F .arch} {q' : Port L G .arch}
    (hp : p.σ = σ.comp ι) (hq : q = ⟨σ.comp φ, p.z ∘ ψ⟩)
    (hq' : q' = ⟨σ.comp χ, p.z ∘ ξ⟩)
    {u : Air J K B} (hu : upU ι u = jointPump n r t js jc rel φ χ ψ ξ g h)
    (hg : q.Absolute g.val ∧ q.Absolute g.inv)
    (hh : q'.Absolute h.val ∧ q'.Absolute h.inv) :
    Reads p u
      (reindex order₀ order₀ ((q.evalM (pump₀).val ⊗ₖ q'.evalM h.val) ⊗ₖ 1))
      (reindex order₀ order₀ ((q.evalM (pump₀).inv ⊗ₖ q'.evalM h.inv) ⊗ₖ 1)) := by
  let z : Port J qbar .arch := ⟨σ, p.z⟩
  have h₀ : AbsoluteGate q.σ q.z g := hg
  have h₁ := lifted_reads φ ψ z hq (u := pump₀)
    (h₀.pump js jc 1 n 1 IsPrimitiveRoot.one)
  have h₂ := lifted_reads χ ξ z hq' (u := h) hh
  exact descended_reads ι σ hp hu (((h₁.tensor h₂).pad A).relabel order₀)

end Raw

section Joint

variable {α : Type} {W : Env α} (n : α → ℕ) [∀ i, NeZero (n i)]
    {X Y A : ThermalReg W.thermalScale}
    (M : rackP n ◇ X ⇝ rackP n ◇ X) (N : Y ⇝ Y) (i : α)
    {X' Y' B : Type}
    (r : X i ≃ X') (t : Y i ≃ Y')
    (rel : Fin (n i) × ((X i × Y i) × A i) ≃ B)

local notation "order₁" => Equiv.trans (Equiv.symm (jointPorts (n i) r t (A i))) rel

private theorem joint_matrix
    (m : Matrix (Pump.Hub (n i) 1 X') (Pump.Hub (n i) 1 X') ℂ) (v : Matrix Y' Y' ℂ)
    (hm : M.mat i = m.submatrix (singleHub (n i) r) (singleHub (n i) r))
    (hn : N.mat i = v.submatrix t t) :
    (invG assocG ⨟ ((invG assocG ⨟ (M ⨷ N) ⨟ assocG) ⨷ idG) ⨟ assocG :
      rackP n ◇ ((X ◇ Y) ◇ A) ⇝ _).mat i =
    (reindex order₁ order₁ ((m ⊗ₖ v) ⊗ₖ 1)).submatrix rel rel := by
  simp only [hm, hn]
  ext ⟨a, ⟨x, y⟩, b⟩ ⟨a', ⟨x', y'⟩, b'⟩
  simp [Equiv.mul_pmat, Equiv.pmat_mul, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.reindex_apply, jointPorts]

variable [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [Fintype B] [DecidableEq B]

local notation "D₀" => (dftGate n ⨷ idG : rackP n ◇ X ⇝ rackP n ◇ X)

/-- On a single page, apply the Fourier change to the moving factor,
leave the scalar gate fixed and extend the pair by the identity. The
same port equivalence reads the joint bank entry and its two factors. -/
theorem jointPump_eval [DecidableEq I] {js jc : I} (hj : js ≠ jc)
    (φ : F →+* qbar) (χ : G →+* qbar) (ψ : I ↪ J) (ξ : L ↪ J)
    (g : Air I F X') (h : Air L G Y') (ι : K →+* qbar) (σ : qbar →+* ℂ)
    {p : Port J K .arch} {q : Port I F .arch} {q' : Port L G .arch}
    (hp : p.σ = σ.comp ι) (hq : q = ⟨σ.comp φ, p.z ∘ ψ⟩)
    (hq' : q' = ⟨σ.comp χ, p.z ∘ ξ⟩)
    {u : Air J K B} (hu : upU ι u = jointPump (n i) r t js jc rel φ χ ψ ξ g h)
    (hg : q.Absolute g.val ∧ q.Absolute g.inv)
    (hh : q'.Absolute h.val ∧ q'.Absolute h.inv)
    (hm : M.mat i = rowBlockDiagonal fun j : Fin (n i) =>
      ((samplePort (n i) js jc q j).evalM g.val).submatrix r r)
    (hn : N.mat i = (q'.evalM h.val).submatrix t t) :
    (p.Absolute u.val ∧ p.Absolute u.inv) ∧
    (invG assocG ⨟ ((invG assocG ⨟ ((invG D₀ ⨟ M ⨟ D₀) ⨷ N) ⨟ assocG) ⨷ idG) ⨟ assocG :
      rackP n ◇ ((X ◇ Y) ◇ A) ⇝ _).mat i = (p.evalM u.val).submatrix rel rel := by
  have H := jointPump_reads (n i) r t js jc rel φ χ ψ ξ g h ι σ hp hq hq' hu hg hh
  refine ⟨⟨H.abs, H.abs_inv⟩, ?_⟩
  have hM : (invG D₀ ⨟ M ⨟ D₀).mat i =
      (q.evalM (FourierPump.pumpU js jc 1 (n i) 1 IsPrimitiveRoot.one g).val).submatrix
        (singleHub (n i) r) (singleHub (n i) r) := by
    simp only [hm]
    exact (single_pump_eval (n i) r js jc hj q g hg.1).symm
  rw [H.mat]
  exact joint_matrix n (invG D₀ ⨟ M ⨟ D₀) N i r t rel _ _ hM hn

end Joint

end
end SectionConjecture.LogBound.LeafLinks
