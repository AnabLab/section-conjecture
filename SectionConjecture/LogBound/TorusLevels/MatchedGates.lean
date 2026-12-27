import SectionConjecture.LogBound.TorusLevels.ActualH
import SectionConjecture.LogBound.FullRows.FrozenPerm
import SectionConjecture.LogBound.FullRows.CompiledMinus

/-!
# Receiver gates at a matched common point of H

Doubt 4b of #3672, for the negative row of #2130. Trmean 190–205, 256–274,
Proof-InternalSpecialization §1. The gate of a point atom includes a preparation permutation.
Carry this preparation through the equality of frozen units. The only convergence
assumptions on the descended matrices are then for the actual prepared atoms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates PadicSchanuel.LocalWeights TateSeeds
open Schanuel.Presentation
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]

namespace FullRows

variable {P : Type} [Fintype P] [DecidableEq P] {J K L F : Type}
  [Field K] [Field F] [Fintype J] [Fintype L]

private theorem absolute_of_prepared {σ : K →+* ℂ_[p]} {y : J → ℂ_[p]}
    (G : Air J K P) (π : Equiv.Perm P)
    (a : AbsoluteM σ y (G * glPerm (Puiseux J K) π).val)
    (a' : AbsoluteM σ y (G * glPerm (Puiseux J K) π).inv) :
    AbsoluteM σ y G.val ∧ AbsoluteM σ y G.inv := by
  change AbsoluteM σ y ((G * glPerm (Puiseux J K) π)⁻¹).val at a'
  rw [Units.val_mul, glPerm_val, Equiv.mul_pmat] at a
  rw [_root_.mul_inv_rev, Units.val_mul, glPerm_inv_val, Equiv.pmat_mul] at a'
  constructor
  · intro i j
    simpa only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] using a i (π.symm j)
  · change AbsoluteM σ y (G⁻¹).val
    intro i j
    simpa only [Matrix.submatrix_apply, id_eq, Equiv.symm_symm, Equiv.apply_symm_apply]
      using a' (π.symm i) j

/-- The same preparation on the right preserves the equality of two frozen units.
Only the prepared gates have to be known to converge initially. -/
theorem frozen_prepared_of_frozen [HasFullValueGroup] (E : LocalPriceExtension p)
    (r : Q ≃ P) (σ : K →+* ℂ_[p]) (σ' : F →+* ℂ_[p]) (y : J → ℂ_[p]) (z : L → ℂ_[p])
    (U : Air J K P) (V : Air L F P) (π : Equiv.Perm P)
    (h : ∀ (a : AbsoluteM σ y U.val) (a' : AbsoluteM σ y U.inv)
      (c : AbsoluteM σ' z V.val) (c' : AbsoluteM σ' z V.inv),
      frozenUnit E σ y r U a a' = frozenUnit E σ' z r V c c') :
    let Ga := U * glPerm (Puiseux J K) π
    let Gc := V * glPerm (Puiseux L F) π
    ∀ (a : AbsoluteM σ y Ga.val) (a' : AbsoluteM σ y Ga.inv)
      (c : AbsoluteM σ' z Gc.val) (c' : AbsoluteM σ' z Gc.inv),
      frozenUnit E σ y r Ga a a' = frozenUnit E σ' z r Gc c c' := by
  intro Ga Gc a a' c c'
  obtain ⟨ha, ha'⟩ := absolute_of_prepared U π a a'
  obtain ⟨hc, hc'⟩ := absolute_of_prepared V π c c'
  exact Units.ext <| (frozenUnit_mul_perm E σ y r U π ha ha' a a').trans <|
    (congrArg (fun u : (Matrix Q Q ℂ)ˣ => u.val * (r.trans (π.trans r.symm)).pmat ℂ)
      (h ha ha' hc hc')).trans (frozenUnit_mul_perm E σ' z r V π hc hc' c c').symm

/-- Transfer the receiver's frozen matrices from the lead to the internal row using just the
point atoms. References and the clipping atom agree because the port order is the same. -/
theorem common_atom_hV [HasFullValueGroup] {M : PortLayout} {I R : Type}
    (E : LocalPriceExtension p)
    (r : Q ≃ M.port) (σ : K →+* ℂ_[p]) (σ' : F →+* ℂ_[p]) (y : J → ℂ_[p]) (z : L → ℂ_[p])
    (A : I → (Block M J K)ˣ) (C : I → (Block M L F)ˣ) (τ : R → Equiv.Perm M.port)
    (V : Atom I R → (Matrix Q Q ℂ)ˣ)
    (a : ∀ b, AbsoluteM σ y (atomGate A (fun j => glPerm _ (τ j)) b).val)
    (a' : ∀ b, AbsoluteM σ y (atomGate A (fun j => glPerm _ (τ j)) b).inv)
    (c : ∀ b, AbsoluteM σ' z (atomGate C (fun j => glPerm _ (τ j)) b).val)
    (c' : ∀ b, AbsoluteM σ' z (atomGate C (fun j => glPerm _ (τ j)) b).inv)
    (hV : ∀ b, V b = frozenUnit E σ y r (atomGate A (fun j => glPerm _ (τ j)) b)
      (a b) (a' b))
    (hp : ∀ i, frozenUnit E σ y r (A i) (a (.point i)) (a' (.point i)) =
      frozenUnit E σ' z r (C i) (c (.point i)) (c' (.point i))) :
    ∀ b, V b = frozenUnit E σ' z r (atomGate C (fun j => glPerm _ (τ j)) b) (c b) (c' b) := by
  intro b
  refine (hV b).trans ?_
  cases b with
  | point i => exact hp i
  | ref j =>
    refine frozenUnit_congr E _ _ _ _ ?_
    simp only [atomGate, glPerm_val]
    rw [← (τ j).pmat_map (R := K) HahnSeries.C, ← (τ j).pmat_map (R := F) HahnSeries.C,
      Puiseux.evalM_C, Puiseux.evalM_C, Equiv.pmat_map, Equiv.pmat_map]
  | base =>
    exact (frozenUnit_eq_one E σ y r 1 (a .base) (a' .base) rfl).trans
      (frozenUnit_eq_one E σ' z r 1 (c .base) (c' .base) rfl).symm

end FullRows

namespace LocalSplitting

variable {m n d : ℕ} [NeZero n] [NeZero d] {wit : SuccessWitness p m}
  {C A : RowFamily m}

/-- The lift, sheets and window of the common position, expressed using its physical arc
position. The equality transports dependent data such as the types of the letters. -/
theorem SuccessWitness.forward_position (w : SuccessWitness p m) (i : Fin m) :
    (w.ρ (w.ob (w.lists.forward i)).1, (w.ob (w.lists.forward i)).2) = w.oa i :=
  w.forward_eq (fun a => (w.ρ a.1, a.2)) id (fun _ _ => rfl) i

namespace LeafTemplate

variable {R : RootData p} {w : LevelWitness R} {P : Type}
  (T : LeafTemplate w n d P)

/-- The two moving walks and the common seed converge at the issued tuple. The auxiliary
tuple of the level is used earlier, to construct the matching. -/
def Converges (x : ∀ v, w.La v) (y : R.A ⊕ R.B → ℂ_[p]) (z : R.B → ℂ_[p])
    (u : Unit → ℂ_[p]) : Prop :=
  (∀ i f, RunConv w.s R.σ y (w.arcWalk T.pr T.g x i f)) ∧
  (∀ i f, RunConv w.s' R.σ z (w.commonWalk T.pr T.g (w.matching x) i f)) ∧
  AbsoluteM R.σ u (seedGate T.ρS T.DS T.mS T.r T.γS T.hγS).val

end LeafTemplate

namespace HLeaves

variable (H : HLeaves wit C A n d)

/-- The time and error roots and all shared axes of the actual tuple, including the phases
of the sampling and cusp variables. -/
structure AtRoots (y : A.L → ℂ_[p]) (z : C.L → ℂ_[p]) : Prop where
  hj : H.js' ≠ H.jc'
  hj' : H.js ≠ H.jc
  hζ : wit.R.σ (A.ι H.ζ') = wit.R.σ (C.ι H.ζ)
  ha : ∀ x, y (H.ψa (.inl x)) = wit.R.a x
  hb : ∀ i, y (H.ψa (.inr i)) = z (H.ψb i)
  hsA : ∀ x, H.ψa (.inl x) ≠ H.js'
  hcA : ∀ x, H.ψa (.inl x) ≠ H.jc'
  hs : ∀ i, H.ψa (.inr i) = H.js' ↔ H.ψb i = H.js
  hc : ∀ i, H.ψa (.inr i) = H.jc' ↔ H.ψb i = H.jc
  hyS : y ∘ H.ψSa = z ∘ H.ψSb
  hsS : ∀ i, H.ψSa i = H.js' ↔ H.ψSb i = H.js
  hcS : ∀ i, H.ψSa i = H.jc' ↔ H.ψSb i = H.jc

variable {y : A.L → ℂ_[p]} {z : C.L → ℂ_[p]}

set_option maxHeartbeats 400000 in
/-- The matching at one prepared point via the walk through the sheets of the level.
The placement on both rows uses the same preparation permutation. -/
theorem frozen_prepared [HasFullValueGroup] (E : LocalPriceExtension p) (hy : H.AtRoots y z)
    {o : wit.Oa} {l : wit.Λ} {P : Type} [Fintype P] [DecidableEq P]
    (T : LeafTemplate (wit.level (wit.pair o) l) n d P)
    (x : ∀ v, (wit.level (wit.pair o) l).La v) (π : Equiv.Perm P) (r : Q ≃ P)
    (hc : T.Converges x (y ∘ H.ψa) (z ∘ H.ψb) (y ∘ H.ψSa)) :
    let Xa := T.arc x H.ψa H.ψSa
    let Xc := T.common ((wit.level (wit.pair o) l).matching x) H.ψb H.ψSb
    Stored A.ι A.s (Xa.gate H.js' H.jc' n d A.ι H.hζ') →
    Stored C.ι C.s (Xc.gate H.js H.jc n d C.ι H.hζ) →
    let Ga := Xa.point H.js' H.jc' n d A.ι H.hζ' * glPerm (Puiseux A.L A.K) π
    let Gc := Xc.point H.js H.jc n d C.ι H.hζ * glPerm (Puiseux C.L C.K) π
    ∀ (a : AbsoluteM (wit.R.σ.comp A.ι) y Ga.val) (a' : AbsoluteM (wit.R.σ.comp A.ι) y Ga.inv)
      (c : AbsoluteM (wit.R.σ.comp C.ι) z Gc.val) (c' : AbsoluteM (wit.R.σ.comp C.ι) z Gc.inv),
      frozenUnit E (wit.R.σ.comp A.ι) y r Ga a a' =
        frozenUnit E (wit.R.σ.comp C.ι) z r Gc c c' := by
  intro Xa Xc hA hC
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar n
  refine frozen_prepared_of_frozen E r (wit.R.σ.comp A.ι) (wit.R.σ.comp C.ι) y z
    (Xa.point H.js' H.jc' n d A.ι H.hζ') (Xc.point H.js H.jc n d C.ι H.hζ) π ?_
  exact (wit.level (wit.pair o) l).walk_frozen T.pr T.g T.ρ T.D T.m T.shear E
    (hω.map_of_injective wit.R.σ.injective) (wit.level (wit.pair o) l).U
    T.ρS T.DS T.mS T.r T.γS T.hγS T.eM T.τ r
    hy.hj A.ι H.hζ' hy.hj' C.ι H.hζ hy.hζ x
    (ψM := H.ψa) (ψM' := H.ψb) (y := y) (y' := z) hy.ha hy.hb hy.hsA hy.hcA hy.hs hy.hc
    hc.1 hc.2.1 (ψS := H.ψSa) (ψS' := H.ψSb) hy.hyS hy.hsS hy.hcS hc.2.2
    (t := A.s) (t' := C.s) hA hC

/-- Prepared point gates of the arc sheet, by address on the window's shape. -/
def arcPoint (x : wit.Arc × Fin wit.windows) (c : (H.shape x.2).I) :
    (Block (H.shape x.2).M A.L A.K)ˣ :=
  ((H.tmpl x.2 (wit.pair x.1.1) c).arc (x.1.2 _) H.ψa H.ψSa).point
    H.js' H.jc' n d A.ι H.hζ' * glPerm (Puiseux A.L A.K) ((H.shape x.2).π c)

/-- Prepared point gates of the common sheet, by address on the window's shape. -/
def commonPoint (x : wit.Common × Fin wit.windows) (c : (H.shape x.2).I) :
    (Block (H.shape x.2).M C.L C.K)ˣ :=
  ((H.tmpl x.2 x.1.1 c).common (x.1.2 _) H.ψb H.ψSb).point
    H.js H.jc n d C.ι H.hζ * glPerm (Puiseux C.L C.K) ((H.shape x.2).π c)

set_option maxHeartbeats 400000 in
/-- At the physical arc position for common index i, the matrices of all the receiver
atoms are the frozen units of the common row. This gives the leaf identity of the negative
row using the same gate family as on the positive side. -/
theorem hV_at_forward [HasFullValueGroup] (i : Fin m) (E : LocalPriceExtension p)
    (hy : H.AtRoots y z) :
    let x := wit.ob (wit.lists.forward i)
    let S := H.shape x.2
    let a := H.arcPoint x
    let c := H.commonPoint (wit.ρ x.1, x.2)
    let ga := atomGate a (fun j => glPerm (Puiseux A.L A.K) (S.τ j))
    let gc := atomGate c (fun j => glPerm (Puiseux C.L C.K) (S.τ j))
    ∀ (r : Q ≃ S.M.port) (V : Atom S.I S.J → (Matrix Q Q ℂ)ˣ)
      (_ : ∀ b, (H.tmpl x.2 (wit.pair x.1.1) b).Converges (x.1.2 _)
        (y ∘ H.ψa) (z ∘ H.ψb) (y ∘ H.ψSa))
      (ha : ∀ b, AbsoluteM (wit.R.σ.comp A.ι) y (ga b).val)
      (ha' : ∀ b, AbsoluteM (wit.R.σ.comp A.ι) y (ga b).inv)
      (hc : ∀ b, AbsoluteM (wit.R.σ.comp C.ι) z (gc b).val)
      (hc' : ∀ b, AbsoluteM (wit.R.σ.comp C.ι) z (gc b).inv),
      (∀ b, V b = frozenUnit E (wit.R.σ.comp A.ι) y r (ga b) (ha b) (ha' b)) →
      ∀ b, V b = frozenUnit E (wit.R.σ.comp C.ι) z r (gc b) (hc b) (hc' b) := by
  intro x S a c ga gc r V hconv ha ha' hc hc' hV
  refine common_atom_hV (M := S.M) E r (wit.R.σ.comp A.ι) (wit.R.σ.comp C.ι) y z
    a c S.τ V ha ha' hc hc' hV ?_
  have hs := H.storedC i
  rw [← wit.forward_position i] at hs
  intro b
  exact H.frozen_prepared E hy (o := x.1.1) (l := H.lev x.2 b)
    (H.tmpl x.2 (wit.pair x.1.1) b) (x.1.2 _) (S.π b) r (hconv b)
    (H.storedA (wit.lists.forward i) b) (hs b)
    (ha (.point b)) (ha' (.point b)) (hc (.point b)) (hc' (.point b))

end HLeaves
end LocalSplitting

end
end SectionConjecture.LogBound
