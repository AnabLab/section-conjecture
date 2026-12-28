import SectionConjecture.LogBound.FullRows.EvaluatedPerm
import SectionConjecture.LogBound.MarkedWindows.TemplateProducts
import SectionConjecture.LogBound.TemplateWires.Labels

/-!
# The same preparation permutation at the two places

Trmean 74–88 and Proof-TemplateProducts §§4–5. Match one active register
and its digit labels across the two readings. Make the port bijection on
all the copies by doubling this one bijection. The transported shears are
then the valued preparations required by `FrozenLeaves.prep_eq`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Window PlacementMean

variable {α β : Type} {w : ThermalScale α} {m : ValuedScale β}
    {X : ThermalReg w} {Y : Safe m} {i : α} {k : β} (f : X i ≃ Y k)

/-- Carry one register identification through all the copies,
with the same order on the two halves at every doubling. -/
def ampOrder : (n : ℕ) → (ampR X n) i ≃ (ampR Y n) k
  | 0 => f
  | n+1 => (ampOrder n).prodCongr (ampOrder n)

private theorem map_swap (n : ℕ) (j : Slot n) (x : (ampR X n) i) :
    ampOrder f n (ArchProducts.gatePorts X n j i x) =
      gatePorts Y n j k (ampOrder f n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases j with
    | inl j => exact congrArg (fun y => (y, ampOrder f n x.2)) (ih j x.1)
    | inr j => exact congrArg (fun y => (ampOrder f n x.2, y)) (ih j x.1)

private theorem map_extend
    (v : ∀ i, Equiv.Perm ((X ◇ X) i)) (v' : ∀ k, Equiv.Perm ((Y ◇ Y) k))
    (hv : ∀ x, (f.prodCongr f) (v i x) = v' k ((f.prodCongr f) x))
    (n : ℕ) (x : (X ◇ ampR X n) i) :
    (f.prodCongr (ampOrder f n)) (ArchProducts.extendPorts v n i x) =
      extendPorts v' n k ((f.prodCongr (ampOrder f n)) x) := by
  induction n with
  | zero => exact hv x
  | succ n ih =>
    let t := Equiv.prodAssoc (Y k) ((ampR Y n) k) ((ampR Y n) k)
    exact congrArg (fun z => t (z, ampOrder f n x.2.2)) (ih (x.1, x.2.1))

section Digits

/-- Put the binary addition of the complex chart on the corresponding
labels at the receiver. -/
@[instance_reducible] def receiverBits {U V : Type} (δ : U ≃ V) (c : GHZ.Config U) : AddCommGroup V :=
  TemplateWires.bits ⟨c.n, δ.symm.trans c.encode⟩

/-- Express the receiver labels in the transported digit chart. Reuse
the register equivalence across letters, with separate digits per leaf. -/
def receiverDigits {U V : Type} {d : ℕ} {A B : Fin d → Type}
    (e : U ≃ V) (π : U ≃ ∀ j, A j) (δ : ∀ j, A j ≃ B j) : V ≃ ∀ j, B j :=
  e.symm.trans (π.trans (Equiv.piCongrRight δ))

theorem receiverDigits_apply {U V : Type} {d : ℕ} {A B : Fin d → Type}
    (e : U ≃ V) (π : U ≃ ∀ j, A j) (δ : ∀ j, A j ≃ B j) (x : U) (j : Fin d) :
    receiverDigits e π δ (e x) j = δ j (π x j) := by
  simp [receiverDigits]

private theorem map_shear {U V : Type} (δ : U ≃ V) (c : GHZ.Config U) (u v : U) :
    (δ.prodCongr δ) (c.shear (u, v)) = FlagTests.skew (receiverBits δ c) (δ u, δ v) := by
  rw [receiverBits, TemplateWires.agreement]
  simp [GHZ.Config.xor]

variable {d : ℕ} {D : Fin d → α → Type} {D' : Fin d → β → Type}
    (π : ∀ i, X i ≃ ∀ j, D j i) (π' : ∀ k, Y k ≃ ∀ j, D' j k)
    (c : ∀ j i, GHZ.Config (D j i)) (c' : ∀ j k, AddCommGroup (D' j k))
    (δ : ∀ j, D j i ≃ D' j k)
    (hπ : ∀ x j, π' k (f x) j = δ j (π i x j))
    (hc : ∀ j, c' j k = receiverBits (δ j) (c j i))

include hπ hc in
private theorem map_chord (v : List Bool) (x : X i × X i) :
    (f.prodCongr f) (chordPorts π (fun j t => (c j t).shear) v i x) =
      chordPorts π' (fun j t => FlagTests.skew (c' j t)) v k ((f.prodCongr f) x) := by
  rcases x with ⟨x, y⟩
  have h (j : Fin d) : ((δ j).prodCongr (δ j))
      ((if v.getD j false then (c j i).shear else Equiv.refl _) (π i x j, π i y j)) =
      (if v.getD j false then FlagTests.skew (c' j k) else Equiv.refl _)
        (δ j (π i x j), δ j (π i y j)) := by
    rw [hc]
    split
    · exact map_shear ..
    · rfl
  simp only [Equiv.prodCongr_apply, Prod.map, chordPorts_apply]
  refine Prod.ext ?_ ?_ <;> apply (π' k).injective <;> funext j <;>
    simp only [hπ, Equiv.apply_symm_apply]
  · have hh := congrArg Prod.fst (h j)
    exact hh
  · have hh := congrArg Prod.snd (h j)
    exact hh

end Digits

private theorem map_belt {L L' T T' Z B : Type} (e : L ≃ L') (a : T ≃ T')
    (π : T' ≃ Z) (rel : L × T ≃ B) (v : Equiv.Perm T) (v' : Equiv.Perm T')
    (h : ∀ x, a (v x) = v' (a x)) :
    ((e.prodCongr (a.trans π)).symm.trans rel).symm.permCongr
      (rel.permCongr ((Equiv.refl L).prodCongr v)) =
      (Equiv.refl L').prodCongr (π.permCongr v') := by
  apply Equiv.ext
  rintro ⟨x,y⟩
  simp [h]

section Match

variable {W : Env α} {X : ThermalReg W.thermalScale} {P : ℕ} [NeZero P]
    {b : α → ℕ} [∀ i, NeZero (b i)]
    {L : Type} {g : L → ℕ} {D : ∀ l, Fin (g l) → ThermalReg W.thermalScale}
    {D' : ∀ l, Fin (g l) → Safe m} (f : X i ≃ Y k)
    (π : ∀ l i, X i ≃ ∀ j, D l j i) (π' : ∀ l k, Y k ≃ ∀ j, D' l j k)
    (c : ∀ l j i, GHZ.Config (D l j i)) (c' : ∀ l j k, AddCommGroup (D' l j k))
    (n : ℕ) (l : L) (r : Slot n × List Bool)
    (δ : ∀ j, D l j i ≃ D' l j k)
    (hπ : ∀ x j, π' l k (f x) j = δ j (π l i x j))
    (hc : ∀ j, c' l j k = receiverBits (δ j) (c l j i))

include hπ hc in
/-- At a shared raw row, use the receiver's order of the belt and its
bijection onto the active register. Pulling back the preparation from
`templatesPorts` gives the permutation in `FrozenLeaves.prep_eq`. -/
theorem frozen_prep_eq {R Z B : Type} (e : Fin (P * b i) ≃ R)
    (a : (Y ◇ ampR Y n) k ≃ Z)
    (rel : (beltP P b ◇ (X ◇ ampR X n)) i ≃ B) :
    let order := e.prodCongr ((f.prodCongr (ampOrder f n)).trans a)
    (order.symm.trans rel).symm.permCongr
      (rel.permCongr (ArchProducts.templatesPorts π c n (l, some r) i)) =
      (Equiv.refl R).prodCongr (a.permCongr (expansionPorts
        (ValuedProducts.shearPorts (π' l) (c' l)) n (some r) k)) := by
  apply map_belt e (f.prodCongr (ampOrder f n)) a rel
    (ArchProducts.expansionPorts (ArchProducts.shearPorts (π l) (c l)) n (some r) i)
  intro x
  have ht := map_extend f (ArchProducts.shearPorts (π l) (c l) r.2)
    (ValuedProducts.shearPorts (π' l) (c' l) r.2)
    (map_chord f (π l) (π' l) (c l) (c' l) δ hπ hc r.2) n x
  apply Prod.ext
  · have hh := congrArg Prod.fst ht
    exact hh
  · have hh := congrArg Prod.snd ht
    exact (map_swap f n r.1 _).trans (congrArg (gatePorts Y n r.1 k) hh)

end Match

end
end SectionConjecture.LogBound.LeafLinks
