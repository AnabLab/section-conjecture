import SectionConjecture.LogBound.LeafLinks.JointMatched
import SectionConjecture.LogBound.LeafLinks.JointPoint

/-!
# Frozen prepared points with the complete belt inside the moving page

The actual scalar page is shared and is read only once. The outer pump of
the point leaf has order one. The root used for the moving comparison has
order n, the full number of samples at this key.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LeafLinks

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open Puiseux Groups HodgeBounds.FourierGates FullRows
open PadicSchanuel.LocalWeights

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
    {X Y Y' A B : Type} (n : ℕ) [NeZero n]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y'] [DecidableEq Y']
    {J L J' G K K' : Type} [Fintype J] [Fintype L] [Fintype J']
    [DecidableEq J] [DecidableEq J'] [Field G] [Field K] [Field K']
    [NumberField K] [NumberField K']
    (t : Y ≃ Y') (rel : Fin n × ((X × Y) × A) ≃ B)
    (χ : G →+* qbar) (h : Air L G Y')
    (js jc : J) (ξ : L ↪ J) (g : Air J qbar X) (ι : K →+* qbar)
    (js' jc' : J') (ξ' : L ↪ J') (g' : Air J' qbar X) (ι' : K' →+* qbar)
    (E : LocalPriceExtension p) (σ : qbar →+* ℂ_[p]) (y : J → ℂ_[p]) (z : J' → ℂ_[p])
    (r : Q ≃ B) (π : Equiv.Perm B)

local notation "La" => jointPoint n (Equiv.refl X) t js jc rel
  (RingHom.id qbar) χ (Function.Embedding.refl _) ξ g h
local notation "Lc" => jointPoint n (Equiv.refl X) t js' jc' rel
  (RingHom.id qbar) χ (Function.Embedding.refl _) ξ' g' h

/-- Directly compare the receiver readings of two prepared arithmetic
points. No hypothesis relating the scalar slots to the moving axes. -/
theorem frozen_jointPoint {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω n)
    (hj : js ≠ jc) (hj' : js' ≠ jc')
    (hg : AbsoluteM σ y g.val) (hg' : AbsoluteM σ z g'.val)
    (hm : ∀ j : Fin n, evalM σ (FourierPump.phase js jc n 1 ω 1 y j 0) g.val =
      evalM σ (FourierPump.phase js' jc' n 1 ω 1 z j 0) g'.val)
    (hs : y ∘ ξ = z ∘ ξ') (hh : AbsoluteM (σ.comp χ) (y ∘ ξ) h.val)
    {e : J → ℕ+} {e' : J' → ℕ+} {s : GrowthBudget K e} {s' : GrowthBudget K' e'}
    (sa : Stored ι s ((La).gate js jc 1 1 ι IsPrimitiveRoot.one))
    (sc : Stored ι' s' ((Lc).gate js' jc' 1 1 ι' IsPrimitiveRoot.one)) :
    let U := (La).point js jc 1 1 ι IsPrimitiveRoot.one * glPerm (Puiseux J K) π
    let V := (Lc).point js' jc' 1 1 ι' IsPrimitiveRoot.one * glPerm (Puiseux J' K') π
    ∀ (a : AbsoluteM (σ.comp ι) y U.val) (a' : AbsoluteM (σ.comp ι) y U.inv)
      (c : AbsoluteM (σ.comp ι') z V.val) (c' : AbsoluteM (σ.comp ι') z V.inv),
      frozenUnit E (σ.comp ι) y r U a a' = frozenUnit E (σ.comp ι') z r V c c' := by
  intro U V a a' c c'
  have hu := sa.upU_downU.trans (jointPoint_gate n (Equiv.refl X) t js jc rel
    (RingHom.id qbar) χ (Function.Embedding.refl _) ξ g h ι)
  have hv := sc.upU_downU.trans (jointPoint_gate n (Equiv.refl X) t js' jc' rel
    (RingHom.id qbar) χ (Function.Embedding.refl _) ξ' g' h ι')
  have hh' : AbsoluteM (σ.comp χ) (z ∘ ξ') h.val := hs ▸ hh
  have he := evalM_jointPump_matched n (σ := σ) (σ' := σ) (z := y) (z' := z) hω
    hj hj' hu hv hg hh hg' hh'
    (fun j => congrArg (fun M => Matrix.submatrix M (Equiv.refl X) (Equiv.refl X)) (hm j))
    (by rw [hs])
  exact frozen_prepared_congr E (e := r) (e' := r) (τ := π) (τ' := π)
    he rfl rfl a a' c c'

end SectionConjecture.LogBound.LeafLinks
