import SectionConjecture.LogBound.FormalExtension.Universal

/-!
# Commutative formal group of the vector extension

Trperiod 779–815. The two restrictions to the coordinate axes give
the linear part of the sum. Associativity and commutativity are the
corresponding identities for points over a power series ring.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension.Universal

noncomputable section

open SAV AV Vertical InverseChart MvPowerSeries MvFormalGroup

variable {k σ T : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} {F : Fin r → MvPowerSeries (Fin 2 × Fin r) k}
  (hF : Universal s e F)

include hF

theorem specialize {p : Fin r → MvPowerSeries T k} (hp : ∀ i, constantCoeff (p i) = 0) :
    ∃ Y, Presents s e p Y := by
  obtain ⟨_, _, hY, _, _⟩ := hF
  let a := fun x : Fin 2 × Fin r => p x.2
  have ha (x) : constantCoeff (a x) = 0 := hp _
  have h := hY.substitute ha
  simp only [subst_X (hasSubst_of_constantCoeff_zero ha)] at h
  exact ⟨_, h⟩

theorem axes (j : Fin r) (c : Fin 2) :
    killCompl (Function.Embedding.sectR c (Fin r)) (F j) = X j := by
  obtain ⟨Y, hY⟩ := hF.specialize (p := X) fun i => constantCoeff_X _
  fin_cases c
  · have h := hF.sum hY Presents.zero
    rw [add_zero] at h
    exact (subst₂_X_zero _).symm.trans (congrFun (h.inj hY) j)
  · have h := hF.sum Presents.zero hY
    rw [zero_add] at h
    exact (subst₂_zero_X _).symm.trans (congrFun (h.inj hY) j)

theorem first (j : Fin r) (c : Fin 2) (i : Fin r) :
    coeff (Finsupp.single (c, i) 1) (F j) = if i = j then 1 else 0 := by
  have h := congrArg (coeff (Finsupp.single i 1)) (hF.axes j c)
  rw [coeff_killCompl, Finsupp.embDomain_single, Function.Embedding.sectR_apply, coeff_X] at h
  simpa only [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)] using h

theorem constant (j : Fin r) : constantCoeff (F j) = 0 := by
  obtain ⟨_, _, _, _, h⟩ := hF
  exact h.centered j

/-- The formal group law in the very same parameters as the inverse chart. -/
def group (hF : Universal s e F) : MvFormalGroup k r where
  law := F
  constantCoeff_law := hF.constant
  coeff_law_single := hF.first
  assoc j := by
    have h (c : Fin 3) : ∃ Y, Presents s e (fun i => X (c, i)) Y :=
      hF.specialize (fun i => constantCoeff_X _)
    obtain ⟨Y, hY⟩ := h 0
    obtain ⟨Z, hZ⟩ := h 1
    obtain ⟨W, hW⟩ := h 2
    have h₁ := hF.sum (hF.sum hY hZ) hW
    have h₂ := hF.sum hY (hF.sum hZ hW)
    rw [add_assoc] at h₁
    exact congrFun (h₁.inj h₂) j

theorem comm : hF.group.IsComm := by
  obtain ⟨Y, Z, hY, hZ, h⟩ := id hF
  have hs := hF.sum hZ hY
  rw [add_comm] at hs
  exact fun j => congrFun (hs.inj h) j

end
end SectionConjecture.LogBound.FormalExtension.Universal
