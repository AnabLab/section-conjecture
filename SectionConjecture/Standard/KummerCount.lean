import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import SectionConjecture.Standard.KummerFixing

/-!
# Power classes and the absolute Galois group

Let `Ω / k` be algebraic with `Ω` algebraically closed of characteristic `0`, and `L` an
intermediate field that contains the `m`-th roots of unity. By Kummer theory
(`KummerFixing.lean`), `Lˣ / m` is the group of continuous characters of the subgroup of
`Gal(Ω/k)` fixing `L` with values in the `m`-th roots of unity (`natCard_openCharacters`). So its
order depends only on that group: it is the same for fields that correspond to each other under an
isomorphism of absolute Galois groups (`index_range_pow_eq_of_galois_equiv`).
`exists_corresponding_field` constructs the corresponding field.
-/

namespace SectionConjecture.Standard

open IntermediateField KummerFixing

/-- Homomorphisms with open kernel from `G` to `T`. -/
def OpenCharacters (G T : Type*) [Group G] [TopologicalSpace G] [Group T] : Type _ :=
  {χ : G →* T // IsOpen (χ.ker : Set G)}

/-- Isomorphic topological groups have equally many open characters with values in isomorphic
groups. -/
theorem natCard_openCharacters_congr {G H A B : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [Group A] [Group B] (e : G ≃* H) (he : Continuous e)
    (he' : Continuous e.symm) (ε : A ≃* B) :
    Nat.card (OpenCharacters G A) = Nat.card (OpenCharacters H B) := by
  refine Nat.card_congr
    { toFun := fun χ ↦ ⟨(ε.toMonoidHom.comp χ.1).comp e.symm.toMonoidHom, ?_⟩
      invFun := fun χ ↦ ⟨(ε.symm.toMonoidHom.comp χ.1).comp e.toMonoidHom, ?_⟩
      left_inv := fun χ ↦ Subtype.ext (MonoidHom.ext fun x ↦ by simp)
      right_inv := fun χ ↦ Subtype.ext (MonoidHom.ext fun x ↦ by simp) }
  · convert χ.2.preimage he' using 1
    ext x
    change ε (χ.1 (e.symm x)) = 1 ↔ χ.1 (e.symm x) = 1
    exact map_eq_one_iff ε ε.injective
  · convert χ.2.preimage he using 1
    ext x
    change ε.symm (χ.1 (e x)) = 1 ↔ χ.1 (e x) = 1
    exact map_eq_one_iff ε.symm ε.symm.injective

/-- The groups of `m`-th roots of unity of two algebraically closed fields in which `m ≠ 0` are
isomorphic. -/
theorem nonempty_rootsOfUnity_mulEquiv (M N : Type*) [Field M] [Field N] [IsAlgClosed M]
    [IsAlgClosed N] (m : ℕ) [NeZero (m : M)] [NeZero (m : N)] :
    Nonempty (rootsOfUnity m M ≃* rootsOfUnity m N) := by
  have : NeZero m := NeZero.of_neZero_natCast M
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot M m
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot N m
  exact ⟨mulEquivOfCyclicCardEq (by
    rw [hζ.card_rootsOfUnity, hξ.card_rootsOfUnity])⟩

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsGalois k Ω]

/-- `Lˣ / m` has as many elements as there are continuous characters of the group fixing `L` with
values in the `m`-th roots of unity, if `L` contains these. -/
theorem natCard_openCharacters {L : IntermediateField k Ω} {m : ℕ} (hm : m ≠ 0)
    (hμ : ∀ ζ : Ω, ζ ^ m = 1 → ζ ∈ L) :
    (powMonoidHom (α := Lˣ) m).range.index =
      Nat.card (OpenCharacters L.fixingSubgroup (rootsOfUnity m Ω)) := by
  have hker : (kummerHom L hm hμ).ker = (powMonoidHom (α := Lˣ) m).range := by
    ext a
    exact kummerChar_eq_one_iff (hm := hm) (hμ := hμ) a
  rw [← hker, Subgroup.index_ker]
  refine Nat.card_congr
    { toFun := fun χ ↦ ⟨χ.1.codRestrict (rootsOfUnity m Ω) ?_, ?_⟩
      invFun := fun χ ↦ ⟨(rootsOfUnity m Ω).subtype.comp χ.1, ?_⟩
      left_inv := fun χ ↦ Subtype.ext (MonoidHom.ext fun x ↦ rfl)
      right_inv := fun χ ↦ Subtype.ext (MonoidHom.ext fun x ↦ rfl) }
  · obtain ⟨_, a, rfl⟩ := χ
    exact fun σ ↦ (mem_rootsOfUnity _ _).2 (kummerChar_pow_eq_one (hm := hm) (hμ := hμ) a σ)
  · obtain ⟨_, a, rfl⟩ := χ
    rw [MonoidHom.ker_codRestrict]
    exact isOpen_ker_kummerChar (hm := hm) (hμ := hμ) a
  · refine exists_kummerChar_eq (hm := hm) (hμ := hμ) _ ?_ fun σ ↦
      (mem_rootsOfUnity _ _).1 (χ.1 σ).2
    rw [MonoidHom.ker_comp_of_injective _ _ (Subgroup.subtype_injective _)]
    exact χ.2

section Equiv

variable {E M : Type*} [Field E] [Field M] [Algebra E M] [IsGalois E M]

omit [IsAlgClosed Ω] in
/-- Under an isomorphism of Galois groups, a finite extension `k'` of `k` corresponds to a finite
extension `E'` of `E` of the same degree. -/
theorem exists_corresponding_field (e : Gal(M/E) ≃* Gal(Ω/k)) (he : Continuous e)
    (k' : IntermediateField k Ω) [FiniteDimensional k k'] :
    ∃ E' : IntermediateField E M, FiniteDimensional E E' ∧
      Module.finrank E E' = Module.finrank k k' ∧
        E'.fixingSubgroup = k'.fixingSubgroup.comap e.toMonoidHom := by
  have ho : IsOpen (k'.fixingSubgroup.comap e.toMonoidHom : Set Gal(M/E)) :=
    (fixingSubgroup_isOpen k').preimage he
  let H : ClosedSubgroup Gal(M/E) :=
    ⟨k'.fixingSubgroup.comap e.toMonoidHom, Subgroup.isClosed_of_isOpen _ ho⟩
  have hH := InfiniteGalois.fixingSubgroup_fixedField H
  refine ⟨fixedField H.1, ?_, ?_, hH⟩
  · rw [← InfiniteGalois.isOpen_iff_finite, hH]
    exact ho
  · rw [finrank_eq_fixingSubgroup_index, hH, finrank_eq_fixingSubgroup_index]
    exact Subgroup.index_comap_of_surjective _ e.surjective

/-- Fields that correspond to each other under an isomorphism of absolute Galois groups have the
same number of `m`-th power classes, if both contain the `m`-th roots of unity. -/
theorem index_range_pow_eq_of_galois_equiv [IsAlgClosed M] (e : Gal(M/E) ≃* Gal(Ω/k))
    (he : Continuous e) (he' : Continuous e.symm) {k' : IntermediateField k Ω}
    {E' : IntermediateField E M} (h : E'.fixingSubgroup = k'.fixingSubgroup.comap e.toMonoidHom)
    {m : ℕ} [NeZero (m : M)] [NeZero (m : Ω)] (hk : ∀ ζ : Ω, ζ ^ m = 1 → ζ ∈ k')
    (hE : ∀ ζ : M, ζ ^ m = 1 → ζ ∈ E') :
    (powMonoidHom (α := E'ˣ) m).range.index = (powMonoidHom (α := k'ˣ) m).range.index := by
  have hm : m ≠ 0 := (NeZero.of_neZero_natCast M (n := m)).out
  rw [natCard_openCharacters hm hk, natCard_openCharacters hm hE]
  obtain ⟨ε⟩ := nonempty_rootsOfUnity_mulEquiv M Ω m
  have h1 (x : Gal(M/E)) : x ∈ E'.fixingSubgroup ↔ e x ∈ k'.fixingSubgroup := by
    rw [h]
    rfl
  let e' : E'.fixingSubgroup ≃* k'.fixingSubgroup :=
    { toFun := fun x ↦ ⟨e x, (h1 _).1 x.2⟩
      invFun := fun y ↦ ⟨e.symm y, (h1 _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e _ _) }
  exact natCard_openCharacters_congr e'
    (Continuous.subtype_mk (he.comp continuous_subtype_val) _)
    (Continuous.subtype_mk (he'.comp continuous_subtype_val) _) ε

end Equiv

end SectionConjecture.Standard
