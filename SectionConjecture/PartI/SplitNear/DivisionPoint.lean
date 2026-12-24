import SectionConjecture.Standard.GaloisTensor
import SectionConjecture.Standard.MultiplicativeTate
import OAI.NumberTheory.ShaAV.Statement.Points

/-!
# Descent of division points

Over a finite extension of `ℚ_p`, a division point of a rational point is algebraic.
This lets us descend using ordinary Galois theory on the algebraic closure inside `ℂ_p`.
-/

noncomputable section

attribute [local instance 2000] Valued.completable

namespace SectionConjecture.SplitLocal

open CategoryTheory IntermediateField

/-- A division point of a rational point descends if fixed by the valuation-preserving
automorphisms over its field of definition. First work over the relative algebraic closure,
where these automorphisms induce the full algebraic Galois action (draft §4, division on the
formal `p`-ball over an unramified field). -/
theorem exists_map_val_eq_of_fixed_division (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
    [IsScalarTower ℚ_[p] k ℂ_[p]] {A : SAV.AbVar k}
    (L : IntermediateField k ℂ_[p]) (hL : FiniteDimensional k L)
    (n : ℕ) (hn : 0 < n) (v : A.Point L) (y : A.Point ℂ_[p])
    (hy : n • y = A.map L.val v)
    (hfix : ∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p],
      (∀ z, σ z ∈ PadicComplexInt p ↔ z ∈ PadicComplexInt p) →
      (∀ z ∈ L, σ z = z) → A.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) y = y) :
    ∃ y' : A.Point L, A.map L.val y' = y := by
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let : FiniteDimensional k L := hL
  let : FiniteDimensional ℚ_[p] L := FiniteDimensional.trans ℚ_[p] k L
  let : IsScalarTower ℚ_[p] L ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := algebraicClosure L ℂ_[p]
  let E := C.restrictScalars k
  let : IsAlgClosed C := IsAlgClosure.isAlgClosed L
  let : IsAlgClosed E := ‹IsAlgClosed C›
  let : IsGalois L C := { to_isSeparable := inferInstance, to_normal := inferInstance }
  have hLE : L ≤ E := fun x hx => C.algebraMap_mem (⟨x, hx⟩ : L)
  let i := inclusion hLE
  have hi : E.val.comp i = L.val := rfl
  obtain ⟨u, hu⟩ := SAV.PowAPI.surj A E hn (A.map i v)
  change n • u = A.map i v at hu
  have ht : n • (y - A.map E.val u) = 0 := by
    rw [smul_sub, hy, ← map_nsmul, hu, ← A.map_comp, hi, sub_self]
  obtain ⟨t, -, ht⟩ := SAV.PowAPI.desc A hn E.val _ ht
  let w := t + u
  have hw : A.map E.val w = y := by
    rw [show w = t + u by rfl, map_add, ht, sub_add_cancel]
  let γ (g : C ≃ₐ[L] C) : E →ₐ[k] E := g.toAlgHom.restrictScalars k
  have hg (g : C ≃ₐ[L] C) : A.map (γ g) w = w := by
    obtain ⟨σ, hσ⟩ :=
      Standard.exists_algEquiv_comp_eq_of_isAlgebraic C.val (C.val.comp g.toAlgHom)
    obtain ⟨τ, hτn, hτσ⟩ := Standard.exists_algEquiv_norm_eq (k := L) σ
    have hτ (a : C) : τ (C.val a) = C.val (g a) := by
      obtain ⟨z, hz⟩ := Standard.exists_algebraMap_eq_of_isAlgebraic p
        ((mem_algebraicClosure_iff.mp a.2).restrictScalars ℚ_[p])
      change _ = C.val a at hz
      exact (by rw [← hz, hτσ] : τ (C.val a) = σ (C.val a)).trans (hσ a)
    let τ' := τ.restrictScalars k
    have hcomp : E.val.comp (γ g) = τ'.toAlgHom.comp E.val :=
      AlgHom.ext fun a => (hτ a).symm
    apply A.map_injective E.val
    rw [← A.map_comp, hcomp, A.map_comp, hw]
    apply hfix τ'
    · intro z
      simp only [Standard.mem_padicComplexInt_iff, show τ' z = τ z by rfl, hτn z]
    · intro z hz
      exact τ.commutes (⟨z, hz⟩ : L)
  obtain ⟨w', hw'⟩ := SAV.spec_descent_of_fixed (X := A.sch) i γ
    (fun x hx => by
      obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (K := C) x).mpr hx
      exact ⟨a, ha⟩)
    (Additive.toMul w) (fun g => congrArg Additive.toMul (hg g))
  let wL : A.Point L := Additive.ofMul w'
  have he : A.map i wL = w := congrArg Additive.ofMul hw'
  refine ⟨wL, ?_⟩
  rw [← hi, A.map_comp, he, hw]

end SectionConjecture.SplitLocal
