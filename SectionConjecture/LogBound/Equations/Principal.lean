import SectionConjecture.LogBound.GraphPoint

/-!
# Spreading a finite list of rational coordinates on one principal open

For Lemma 12.2 (`lem:equations`). The input field is a field of
fractions. Specialization is defined on an algebra of finite type
containing the required entries. A single fixed denominator will
suffice for all large approximation indices and all polynomial
relations, without a separate threshold for each relation.
-/

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.Equations

noncomputable section

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type}

/-- A common denominator in the original algebra, including the
case of zero entries. -/
theorem common (k : Type) [Field k] [Algebra k L] {a : ι → L} (s : Finset L)
    (hs : ∀ z ∈ s, z ∈ IntermediateField.adjoin k (Set.range a)) :
    ∃ d : L, d ∈ Algebra.adjoin k (Set.range a) ∧ d ≠ 0 ∧
      ∀ z ∈ s, z * d ∈ Algebra.adjoin k (Set.range a) := by
  classical
  let R := Algebra.adjoin k (Set.range a)
  induction s using Finset.induction_on with
  | empty => exact ⟨1, R.one_mem, one_ne_zero, by simp⟩
  | @insert z s _ ih =>
    obtain ⟨d, hd, hd', he⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨b, hb, c, hc, hz⟩ := IntermediateField.mem_adjoin_iff_div.mp
      (hs z (Finset.mem_insert_self ..))
    by_cases h : c = 0
    · have hz' : z = 0 := by rw [hz, h, div_zero]
      refine ⟨d, hd, hd', ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [hz', zero_mul]
        exact R.zero_mem
      · exact he x hx
    refine ⟨c * d, R.mul_mem hc hd, mul_ne_zero h hd', ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [← mul_assoc, (eq_div_iff h).mp hz]
      exact R.mul_mem hb hd
    · rw [mul_comm c, ← mul_assoc]
      exact R.mul_mem (he x hx) hc

namespace Principal

variable {R : Subalgebra k L} (d : R) (hd : R.val d ≠ 0)

/-- Evaluation of the localization at the given local tuple. -/
def eval (hd : R.val d ≠ 0) : Localization.Away d →ₐ[k] L :=
  IsLocalization.Away.liftAlgHom d (f := R.val) (isUnit_iff_ne_zero.mpr hd)

include hd

theorem eval_map (x : R) : eval d hd (algebraMap R _ x) = R.val x :=
  IsLocalization.Away.lift_eq d (g := R.val.toRingHom) (isUnit_iff_ne_zero.mpr hd) x

theorem injective : Function.Injective (eval d hd) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)
    (eval d hd).toRingHom).mpr
  intro x y
  constructor
  · exact fun h => congrArg _ h
  · intro h
    change eval d hd (algebraMap R _ x) = eval d hd (algebraMap R _ y) at h
    rw [eval_map, eval_map] at h
    exact congrArg _ (Subtype.ext h)

theorem covers {x : L} (hx : x * R.val d ∈ R) : x ∈ (eval d hd).range := by
  let y : R := ⟨x * R.val d, hx⟩
  let v := IsLocalization.Away.invSelf (S := Localization.Away d) d
  have hv : algebraMap R (Localization.Away d) d * v = 1 :=
    IsLocalization.Away.mul_invSelf d
  refine ⟨algebraMap R _ y * v, ?_⟩
  have he := congrArg (eval d hd) hv
  rw [map_mul, eval_map, map_one] at he
  change eval d hd (algebraMap R _ y * v) = x
  rw [map_mul, eval_map, show R.val y = x * R.val d from rfl, mul_assoc, he, mul_one]

theorem base : R ≤ (eval d hd).range :=
  fun x hx => ⟨algebraMap R _ ⟨x, hx⟩, eval_map d hd _⟩

/-- Extend a specialization across the chosen localization, retaining
the values of every element of the original algebra. -/
theorem extend {S : Subalgebra k L} (h : S ≤ (eval d hd).range) (i : R ≤ S)
    {K : Type} [Field K] [Algebra k K] (f : R →ₐ[k] K) (hf : f d ≠ 0) :
    ∃ g : S →ₐ[k] K, ∀ x : R, g (Subalgebra.inclusion i x) = f x := by
  let e := AlgEquiv.ofInjective (eval d hd) (injective d hd)
  let v : Localization.Away d →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom d (f := f) (isUnit_iff_ne_zero.mpr hf)
  refine ⟨v.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion h)), ?_⟩
  intro x
  have hx : Subalgebra.inclusion h (Subalgebra.inclusion i x) =
      e (algebraMap R _ x) := Subtype.ext (eval_map d hd x).symm
  change v (e.symm (Subalgebra.inclusion h (Subalgebra.inclusion i x))) = f x
  rw [hx, AlgEquiv.symm_apply_apply]
  exact IsLocalization.Away.lift_eq d (g := f.toRingHom) (isUnit_iff_ne_zero.mpr hf) x

end Principal

/-- Every function on the larger fixed affine model is regular
after inverting a single element of the smaller one. -/
theorem spread_range {a : ι → L} {S : Subalgebra k L} (hS : S.FG)
    (hs : S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra) :
    ∃ (d : Algebra.adjoin k (Set.range a))
      (hd : (Algebra.adjoin k (Set.range a)).val d ≠ 0), S ≤ (Principal.eval d hd).range := by
  obtain ⟨s, he⟩ := hS
  obtain ⟨d, hd, hd', hp⟩ := common k (a := a) s (by
    intro z hz
    apply hs
    rw [← he]
    exact Algebra.subset_adjoin hz)
  let u : Algebra.adjoin k (Set.range a) := ⟨d, hd⟩
  have hr : S ≤ (Principal.eval u hd').range := by
    rw [← he]
    exact Algebra.adjoin_le fun x hx => Principal.covers u hd' (hp x hx)
  exact ⟨u, hd', hr⟩

/-- Fix the denominator before the specialization and even before the
choice of its target field. -/
theorem spread {a : ι → L} {S : Subalgebra k L} (hS : S.FG)
    (i : Algebra.adjoin k (Set.range a) ≤ S)
    (hs : S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra) :
    ∃ d : Algebra.adjoin k (Set.range a), d ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K]
        (f : Algebra.adjoin k (Set.range a) →ₐ[k] K), f d ≠ 0 →
        ∃ g : S →ₐ[k] K, ∀ x, g (Subalgebra.inclusion i x) = f x := by
  obtain ⟨u, hd', hr⟩ := spread_range hS hs
  exact ⟨u, fun h => hd' (congrArg Subtype.val h), fun _ _ _ => Principal.extend u hd' hr i⟩

end
end SectionConjecture.LogBound.Equations
