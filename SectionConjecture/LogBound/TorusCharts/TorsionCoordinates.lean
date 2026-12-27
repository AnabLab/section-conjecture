import SectionConjecture.LogBound.AffinePackets.Lifting
import SectionConjecture.LogBound.TorusCharts.Principal
import SectionConjecture.LogBound.TorusCharts.TorsionPatch

/-!
# Prime-to-N points with a prescribed scalar denominator

Trperiod 398–408. In the affine coordinates furnished by the section,
any nonzero polynomial can be kept nonzero at the chosen torsion point.
This includes the product of the original scalar denominator and the
one needed to spread the marking data.
-/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory PrimeSpectrum OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts

open Vertical AV MvPolynomial

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k} {n N : ℕ}
  {C : Chart G}

private theorem specialize_nonzero {R : Type} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] {d : R} (hd : d ≠ 0) :
    ∃ a : R →ₐ[k] k, a d ≠ 0 := by
  let A := Localization.Away d
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have h : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∈ (basicOpen d : Set (PrimeSpectrum R)) :=
    (mem_basicOpen _ _).mpr fun he => hd (Ideal.mem_bot.mp he)
  rw [← localization_away_comap_range A d] at h
  obtain ⟨p, _⟩ := h
  obtain ⟨f, hf⟩ := AffinePackets.lift_of_image (S := A) (RingHom.id k)
    ⟨p, Subsingleton.elim ..⟩
  let a : A →ₐ[k] k := ⟨f, fun x => DFunLike.congr_fun hf x⟩
  exact ⟨a.comp (IsScalarTower.toAlgHom k R A),
    ((IsLocalization.Away.algebraMap_isUnit d (S := A)).map a).ne_zero⟩

private theorem chart_point [IsDomain C.R]
    {d : MvPolynomial (Fin n) C.R} (hd : d ≠ 0) :
    ∃ (b : C.R →ₐ[k] k) (z : Fin n → k), evaluate b z d ≠ 0 := by
  obtain ⟨a, ha⟩ := specialize_nonzero (k := k) hd
  let b := a.comp (IsScalarTower.toAlgHom k C.R (MvPolynomial (Fin n) C.R))
  let z := fun i => a (X i)
  have e : evaluate b z = a := by
    ext <;> simp [evaluate, b, z, algebraMap_eq]
  exact ⟨b, z, e.symm ▸ ha⟩

variable (V : Universal G n)

omit [IsAlgClosed k] in
private theorem project_patch {R : Type} [CommRing R] [Algebra k R]
    (i : spec k R ⟶ V.E.total.over) :
    Additive.ofMul (i ≫ V.E.p.asOver) = V.family.π R (V.E.total.evalOver (base k R) i) := by
  apply (points G R).injective
  change (model G).evalOver (base k R) (i ≫ V.E.p.asOver) =
    points G R ((points G R).symm (V.E.p.pt _ _))
  rw [AddEquiv.apply_symm_apply]
  exact AGp.evalOver_asOver _ _

omit [IsAlgClosed k] in
/-- Work on an affine patch of the extension lying above the
prescribed projected chart. Retain both the patch point and the
projected chart map over its full coordinate algebra. -/
private theorem above (T : V.family.B k) (b : C.R →ₐ[k] k)
    (hb : C.point b = V.family.π k T) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (i : spec k R ⟶ V.E.total.over),
      IsOpenImmersion i.left ∧ ∃ (a : R →ₐ[k] k) (c : C.R →ₐ[k] R),
      V.family.map a (V.E.total.evalOver (base k R) i) = T ∧
      G.map c (Additive.ofMul C.inclusion) =
        V.family.π R (V.E.total.evalOver (base k R) i) := by
  let p : V.E.total.over ⟶ G.sch := V.E.p.asOver
  let W := p.left ⁻¹ᵁ C.inclusion.left.opensRange
  have ht : (AGp.pt.val (G := V.E.total) (s := base k k) T).support ∈ W := by
    let y := Additive.toMul (V.family.π k T)
    have e : specMap b ≫ C.inclusion = y := congrArg Additive.toMul hb
    let j := (V.E.total.evalOver (base k k)).symm T
    have he : j ≫ p = y := congrArg Additive.toMul ((project_patch V j).trans
      (congrArg (V.family.π k) (Equiv.apply_symm_apply _ T)))
    change (j ≫ p).left (IsLocalRing.closedPoint k) ∈ Set.range C.inclusion.left
    rw [he, ← e]
    exact Set.mem_range_self _
  obtain ⟨R, r, alg, i, hi, hsub, a, ha⟩ := patchWithin V.E.total T W ht
  obtain ⟨c, hc⟩ := lift_spec_patch C.inclusion (i ≫ p) (by
    rintro _ ⟨x, rfl⟩
    exact hsub ⟨x, rfl⟩)
  refine ⟨R, r, alg, i, hi, a, c, ?_, ?_⟩
  · exact (congrArg (V.E.total.evalOver (base k k)) ha).trans (Equiv.apply_symm_apply _ _)
  · exact (congrArg Additive.ofMul hc).trans (project_patch V i)

/-- Choose the actual torsion centre with the prescribed denominator
nonzero. In particular one may use `N = 2 * p` and the denominator
of the finite spread. -/
theorem torsion_coordinates [IsDomain C.R] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (s : V.family.Section C) {d : MvPolynomial (Fin n) C.R} (hd : d ≠ 0) (hN : 0 < N) :
    ∃ (T : V.family.B k) (χ : C.R →ₐ[k] k) (m : ℕ),
      0 < m ∧ m.Coprime N ∧ m • T = 0 ∧ C.point χ = V.family.π k T ∧
      evaluate χ (s.values T) d ≠ 0 := by
  obtain ⟨b, z, hz⟩ := chart_point hd
  let T := V.family.map b s.val + V.family.ι k z
  have hp : C.point b = V.family.π k T := by
    unfold T
    rw [map_add, s.at_point, V.family.project_vector, add_zero]
  obtain ⟨R, r, alg, i, hi, a, c, ha, hc⟩ := above V T b hp
  let P : V.family.B R := V.E.total.evalOver (base k R) i
  obtain ⟨w, hw⟩ := (V.family.kernel (P - V.family.map c s.val)).mp
    (by rw [map_sub, V.family.project, s.proj, hc, sub_self])
  have eq (q : R →ₐ[k] k) :
      V.family.map (q.comp c) s.val + V.family.ι k (q ∘ w) = V.family.map q P := by
    rw [← V.family.comp, ← V.family.vector, hw, map_sub, add_sub_cancel]
  have hn : a (evaluate c w d) ≠ 0 := by
    obtain ⟨hb, he⟩ := unique_coordinates s ((eq a).trans ha)
    change (a.comp (evaluate c w)) d ≠ 0
    rwa [evaluate_comp, hb, he]
  obtain ⟨q, m, hm, hmN, ht, hq⟩ := torsionPatch V hN i a hn
  refine ⟨V.family.map q P, q.comp c, m, hm, hmN, ht, ?_, ?_⟩
  · rw [← eq, map_add, s.at_point, V.family.project_vector, add_zero]
  · rw [← eq, s.read, ← evaluate_comp]
    exact hq

end SectionConjecture.LogBound.TorusCharts
