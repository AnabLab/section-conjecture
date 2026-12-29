import SectionConjecture.LogBound.Extension.Regular
import SectionConjecture.LogBound.TorusCharts.Values

/-!
# The translated section over a principal neighbourhood

Proof-Displacement §§2, 6. Keep both the chart map and the actual
vector coordinates of the translated section. Over arbitrary algebras
these are determined by their equation in the extension.
-/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory PrimeSpectrum Topology

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open AV Vertical Vertical.Family Division

variable {k : Type} [Field k] {G : AbVar k} {C : Chart G}
  {O : OriginChart G} {n : ℕ} {V : Family G n}
  {R A : Type} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]

/-- Shrink once to the given chart of the projected centre. -/
theorem in_chart (Y : G.Point R) (a : R →ₐ[k] k) (χ : C.R →ₐ[k] k)
    (ha : G.map a Y = C.point χ) :
    ∃ d : R, a d ≠ 0 ∧ ∃ g : C.R →ₐ[k] Localization.Away d,
      G.map g (Additive.ofMul C.inclusion) =
        G.map (IsScalarTower.toAlgHom k R (Localization.Away d)) Y := by
  let F := Additive.toMul Y
  let z : PrimeSpectrum R := ⟨RingHom.ker a, RingHom.ker_isPrime a⟩
  have he : specMap a ≫ F = specMap χ ≫ C.inclusion := congrArg Additive.toMul ha
  have hs : (specMap a).left (default : PrimeSpectrum k) = z := by
    change PrimeSpectrum.comap a.toRingHom (default : PrimeSpectrum k) = _
    rw [show (default : PrimeSpectrum k) = ⟨⊥, inferInstance⟩ from Subsingleton.elim _ _]
    rfl
  have hm : F.left z ∈ Set.range C.inclusion.left := by
    rw [← hs]
    exact ⟨_, congrArg (fun f : spec k k ⟶ G.sch => f.left (default : PrimeSpectrum k)) he.symm⟩
  have ho : F.left ⁻¹' Set.range C.inclusion.left ∈ 𝓝 z :=
    ((IsOpenImmersion.isOpen_range C.inclusion.left).preimage F.left.continuous).mem_nhds hm
  obtain ⟨_, ⟨d, rfl⟩, hd, hsub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  let i := IsScalarTower.toAlgHom k R (Localization.Away d)
  obtain ⟨g, hg⟩ := SAV.lift_spec_patch C.inclusion (specMap i ≫ F) (by
    rintro _ ⟨t, rfl⟩
    apply hsub
    change PrimeSpectrum.comap (algebraMap R (Localization.Away d)) t ∈
      (basicOpen d : Set (PrimeSpectrum R))
    rw [← localization_away_comap_range (Localization.Away d) d]
    exact Set.mem_range_self _)
  exact ⟨d, (mem_basicOpen _ _).mp hd, g, congrArg Additive.ofMul hg⟩

/-- Both coordinates are unique over rings, with no assumption that
they are reduced, local or fields. -/
theorem unique_coordinates (s : V.Section C) {b b' : C.R →ₐ[k] R} {z z' : Fin n → R}
    (h : V.map b s.val + V.ι R z = V.map b' s.val + V.ι R z') :
    b = b' ∧ z = z' := by
  have hp := congrArg (V.π R) h
  rw [map_add, map_add, V.project, V.project, V.project_vector, V.project_vector,
    add_zero, add_zero, s.proj] at hp
  have he : b = b' := specMap_patch_injective C.inclusion (congrArg Additive.toMul hp)
  subst b'
  exact ⟨rfl, V.injective _ (add_left_cancel h)⟩

/-- The universal point on the fixed section translated by the
chosen centre. -/
def translate (s : V.Normalized O) (T : V.B k) : V.B O.R :=
  V.map (Algebra.ofId k O.R) T + s.val

theorem translate_at (s : V.Normalized O) (T : V.B k) (x : O.R →ₐ[k] R) :
    V.map x (translate s T) = V.map (Algebra.ofId k R) T + V.map x s.val := by
  have he : x.comp (Algebra.ofId k O.R) = Algebra.ofId k R := by ext
  rw [translate, map_add, V.comp, he]

theorem translate_zero (s : V.Normalized O) (T : V.B k) :
    V.map O.origin (translate s T) = T := by
  rw [translate_at, s.zero, add_zero]
  exact V.identity _

/-- A chart map and the vector coordinates of the universal translated
point. The kernel condition is used over the localization itself. -/
theorem coordinates (s : V.Normalized O) (T : V.B k) (t : V.Section C)
    (χ : C.R →ₐ[k] k) (hχ : C.point χ = V.π k T) :
    ∃ d : O.R, O.origin d ≠ 0 ∧
      ∃ (b : C.R →ₐ[k] Localization.Away d) (z : Fin n → Localization.Away d),
        V.map b t.val + V.ι _ z =
          V.map (IsScalarTower.toAlgHom k O.R (Localization.Away d)) (translate s T) := by
  obtain ⟨d, hd, b, hb⟩ := in_chart (V.π _ (translate s T)) O.origin χ (by
    rw [← V.project, translate_zero, hχ])
  let i := IsScalarTower.toAlgHom k O.R (Localization.Away d)
  obtain ⟨z, hz⟩ := (V.kernel (V.map i (translate s T) - V.map b t.val)).mp
    (by rw [map_sub, V.project, V.project, t.proj, hb, sub_self])
  exact ⟨d, hd, b, z, by rw [hz, add_sub_cancel]⟩

/-- Specialization of the coordinate equation, including to jet rings. -/
theorem specialize (s : V.Normalized O) (T : V.B k) (t : V.Section C)
    {d : O.R} {b : C.R →ₐ[k] Localization.Away d} {z : Fin n → Localization.Away d}
    (h : V.map b t.val + V.ι _ z =
      V.map (IsScalarTower.toAlgHom k O.R (Localization.Away d)) (translate s T))
    (x : O.R →ₐ[k] A) (hx : IsUnit (x d)) :
    let u := Fractions.lift d x hx
    V.map (u.comp b) t.val + V.ι A (u ∘ z) = V.map (Algebra.ofId k A) T + V.map x s.val := by
  have he := congrArg (V.map (Fractions.lift d x hx)) h
  rwa [map_add, V.comp, V.vector, V.comp, Fractions.lift_comp, translate_at] at he

end
end SectionConjecture.LogBound.TorusCharts
