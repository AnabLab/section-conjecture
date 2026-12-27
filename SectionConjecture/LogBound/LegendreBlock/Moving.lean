import SectionConjecture.LogBound.LegendreBlock.Labels
import SectionConjecture.LogBound.LegendreBlock.Denominators

/-!
# Moving all marked sections at once

Lift the torus coordinates to the given neighbourhood. After inverting
the Legendre denominators, the lifted punctures have exactly the old
readings. Their labels are separated on the zero section. The resulting
moving line therefore uses the same central data as the marked routes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Sections

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open PeriodFlags TorusCharts.GenericData MarkedCharts MvPolynomial
open scoped Classical

variable {F Ω K A J B R : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K] [Algebra K Ω] [CommRing A] [CommRing B] [CommRing R]
    {h d r : ℕ} {S : FlagData F h}
    {T : FrameData S d r} {σ : F →+* Ω} {xb : J → Ω}
    {ρ : A →+* K} {base : A →+* B}
    {e : B →+* markingField K (entries T σ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J (Index h)) A)}
    (v : Reading ρ (entries T σ xb) base e τ)
    (sub : lineTests (listed h d r J A) 1 ⊆ τ)
    (q : R →+* B) (Y : Fin h → R) (eq : ∀ i, q (Y i) = coord v i)

omit [CharZero Ω] in
theorem central (p : Index h) : factor (coord v) p * hole v p = 2 := by
  apply v.ambient_injective
  rw [factor, map_mul, map_sub, map_mul, map_ofNat, map_natCast, coord_eq, hole_eq]
  simpa only [map_mul, map_sub, map_ofNat, map_natCast] using congrArg σ (equation S p)

include eq sub in
theorem restrict (z : Index h → R) (hz : ∀ p, factor Y p * z p = 2) :
    q ∘ z = hole v := by
  funext p
  apply (factor_unit (holes v sub) p).mul_left_cancel
  rw [Function.comp_apply, central, ← map_factor q Y eq, ← map_mul, hz, map_ofNat]

include eq in
theorem lift_sections [Nontrivial B] (z : Index h → R) (hz : ∀ p, factor Y p * z p = 2) :
    ∃ L : MovingSections q (line v sub), 0 ∈ L.holes ∧ L.aux = 1 ∧
      Holes L.line (L.ι ∘ Y) := by
  have rem : q ∘ value z = value (hole v) := by
    funext t
    rw [Function.comp_apply, map_value, restrict v sub q Y eq z hz]
  let U := Finset.univ.image (value z)
  have u : (U : Set R) = Set.range (value z) := by
    unfold U
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have init : q '' (U : Set R) = (line v sub).holes := by
    rw [u, ← Set.range_comp, rem, label_range v sub]
  have inj : Set.InjOn q (U : Set R) := by
    rw [u]
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
    change (q ∘ value z) a = (q ∘ value z) b at he
    rw [rem] at he
    exact congrArg _ (label_injective v he)
  have D := holes v sub
  let L : MovingSections q (line v sub) := ⟨U,1,init,inj,(map_one q).trans D.aux.symm⟩
  have hit (p : Tag h) : value z p ∈ L.holes :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  have mem (p : Tag h) : L.ι (value z p) ∈ L.line.holes := by
    change _ ∈ (L.line.holes : Set L.R)
    rw [L.line_holes]
    exact ⟨_, hit p, rfl⟩
  refine ⟨L, hit none, rfl, map_one L.ι, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [value, map_zero, PuncturedLineData.cusp] using mem none
  · simpa only [value, map_ofNat] using mem (some (.inl false))
  · simpa only [value, map_neg, map_ofNat] using mem (some (.inl true))
  · exact fun he => D.two (by simpa only [map_ofNat, map_zero] using congrArg L.ev he)
  intro i j hj
  let p : Index h := (i, ⟨j-1, by omega⟩)
  have ej : p.2.val + 1 = j := by change j - 1 + 1 = j; omega
  have ne (b : Bool) : L.ι (z p) ≠ L.ι (value z (some (.inl b))) := by
    intro e
    have u := congrArg L.ev e
    rw [L.ev_ι, L.ev_ι] at u
    have u' : (q ∘ value z) (some (.inr p)) = (q ∘ value z) (some (.inl b)) := u
    rw [rem] at u'
    cases label_injective v u'
  refine ⟨_, mem (some (.inr p)), ?_, ?_, ?_⟩
  · simpa only [value, map_ofNat] using ne false
  · simpa only [value, map_neg, map_ofNat] using ne true
  · simpa only [map_mul, factor, map_sub, map_ofNat, map_natCast, ej, Function.comp_apply, value]
      using! congrArg L.ι (hz p)

include eq in
/-- The only moving inputs are the lifts of the coordinates. -/
theorem moving [Nontrivial B] :
    ∃ L : MovingSections (read q Y (holes v sub) eq) (line v sub),
      0 ∈ L.holes ∧ L.aux = 1 ∧ Holes L.line (L.ι ∘ inc Y ∘ Y) := by
  obtain ⟨z,hz⟩ := exists_poles Y
  exact lift_sections v sub _ (inc Y ∘ Y)
    (fun i => (read_inc q Y eq (holes v sub) (Y i)).trans (eq i)) z hz

end
end SectionConjecture.LogBound.LegendreBlock.Sections
