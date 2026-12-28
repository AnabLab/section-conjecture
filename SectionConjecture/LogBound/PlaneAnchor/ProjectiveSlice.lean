import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import SectionConjecture.LogBound.PlaneAnchor.PlanePointLift
import OAI.NumberTheory.Transcendence.Geo.An.CP
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-!
# Projective slices of the actual pencil

Place each Cartesian fibre in the family of projective solutions. A
continuous family in this model lifts back to the given algebraic
family, with the original projective coordinates at both endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial Topology Set CategoryTheory
open PSpace (Rep)
open OAI.NumberTheory.Transcendence.Analytic

variable {B : Type} {d : ℕ}

/-- A family of projective loci in fixed coordinates over the parameter open. -/
def total (U : Set B) (c : B → Terms d → ℂ) : Set (B × CP (Fin 3)) :=
  {z | z.1 ∈ U ∧ z.2 ∈ (model (c z.1)).image (Sp.pt (RingHom.id ℂ))}

variable {U : Set B} {c : B → Terms d → ℂ}

/-- The same equation on the projective model and on its representatives. -/
theorem mem_total {s : B} {y : CP (Fin 3)} {v : Fin 3 → ℂ} (h : Rep y v) :
    (s, y) ∈ total U c ↔ s ∈ U ∧ eval v (form (c s)) = 0 := by
  change _ ∧ _ ↔ _
  rw [point_iff (c s) _ h, Sp.toRingHom_pt]
  rfl

variable {R : Type} [CommRing R] (a : Terms d → R) {b : B} {s : (Sp R).pt ℂ}

/-- Reading the coefficient vector suffices to identify the complete fibres. -/
theorem total_iff (hb : b ∈ U) (hc : s.toRingHom ∘ a = c b) (v : CP (Fin 3)) :
    (b, v) ∈ total U c ↔ v ∈ (model a).image s := by
  obtain ⟨w, hw⟩ := PSpace.exists_rep v
  rw [mem_total hw, point_iff a _ hw, eval₂_eq_eval_map, map_form, hc, and_iff_right hb]

variable [TopologicalSpace B] {T : Scheme.{0}} {f : T ⟶ Sp R} {W : SFT T}

/-- The embedding required by the exterior product on either Cartesian model.
Its second component is the prescribed map of the curve to the plane. -/
theorem projective_slice [T2Space B] (q : SFT.Cart f W (model a).sft)
    (s : T.pt ℂ) (hb : b ∈ U) (hc : (f.pt s).toRingHom ∘ a = c b) :
    ∃ i : C(W.pt s, total U c), IsEmbedding i ∧
      range i = {z | z.val.1 = b} ∧
      ∀ y, (i y).val = (b, (model a).j.pt (q.hom.pt y.val)) := by
  let j : W.pt s → CP (Fin 3) := fun y => (model a).incl (q.pt y)
  have cj : Continuous j :=
    ((model a).j.continuous_pt.comp q.hom.continuous_pt).comp continuous_subtype_val
  have hi : Function.Injective j :=
    ((model a).injective_incl _).comp q.pt_bijective.1
  have ok (y) : (b, j y) ∈ total U c :=
    (total_iff a hb hc _).mpr ⟨q.pt y, rfl⟩
  let i : C(W.pt s, total U c) :=
    ⟨fun y => ⟨_, ok y⟩, (continuous_const.prodMk cj).subtype_mk _⟩
  have : IsProper W.π :=
    MorphismProperty.of_isPullback (P := @IsProper) q.pb (inferInstanceAs (IsProper (model a).π))
  let := W.π.compactSpace_an s
  have inj : Function.Injective i :=
    fun _ _ h => hi (congrArg (fun z : total U c => z.val.2) h)
  refine ⟨i, (i.continuous.isClosedEmbedding inj).isEmbedding, ?_, fun _ => rfl⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    change x.val.1 = b at hx
    have mem : (b, x.val.2) ∈ total U c := by rw [← hx]; exact x.property
    obtain ⟨z, hz⟩ := (total_iff a hb hc _).mp mem
    obtain ⟨y, hy⟩ := (q.pt_bijective (s := s)).2 z
    exact ⟨y, Subtype.ext (Prod.ext hx.symm ((congrArg (model a).incl hy).trans hz))⟩

/-- Lift a sweep or a radial segment on the projective model. Pointwise
uniqueness fixes its values on the specified Cartesian fibres. -/
theorem lift_total {M : Type} [TopologicalSpace M]
    (q : SFT.Cart f W (model a).sft) (s : C(M, T.pt ℂ)) (x : C(M, total U c))
    (hc : ∀ t, (f.pt (s t)).toRingHom ∘ a = c (x t).val.1) :
    ∃ g : C(M, W.X.pt ℂ), (∀ t, W.π.pt (g t) = s t) ∧
      (∀ t, (model a).j.pt (q.hom.pt (g t)) = (x t).val.2) ∧
      ∀ t y, W.π.pt y = s t → (model a).j.pt (q.hom.pt y) = (x t).val.2 → g t = y := by
  let z : C(M, CP (Fin 3)) :=
    ⟨fun t => (x t).val.2, (continuous_subtype_val.comp x.continuous).snd⟩
  apply plane_point_lift_cart (model a) q s z
  intro t
  exact (total_iff a (x t).property.1 (hc t) _).mp (x t).property

/-- Lift the whole radial family through time zero. At either end of the
segment this agrees with the original Cartesian arrow on every point. -/
theorem lift_ambient {M : Type} [TopologicalSpace M] (s : C(M, (Sp R).pt ℂ))
    (x : C(M, total U c)) (hc : ∀ t, (s t).toRingHom ∘ a = c (x t).val.1) :
    ∃ g : C(M, (model a).X.pt ℂ), (∀ t, (model a).π.pt (g t) = s t) ∧
      (∀ t, (model a).j.pt (g t) = (x t).val.2) ∧
      ∀ {T : Scheme.{0}} {f : T ⟶ Sp R} {W : SFT T} (q : SFT.Cart f W (model a).sft)
        (t : M) (r : T.pt ℂ), f.pt r = s t →
        ∀ y : W.pt r, (model a).j.pt (q.hom.pt y.val) = (x t).val.2 →
          g t = q.hom.pt y.val := by
  let z : C(M, CP (Fin 3)) :=
    ⟨fun t => (x t).val.2, (continuous_subtype_val.comp x.continuous).snd⟩
  obtain ⟨g, proj, rep, unique⟩ := plane_point_lift (model a) s z
    (fun t => (total_iff a (x t).property.1 (hc t) _).mp (x t).property)
  exact ⟨g, proj, rep, fun q t r h y e => unique t _ ((q.pt y).property.trans h) e⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
