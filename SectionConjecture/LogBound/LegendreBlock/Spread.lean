import SectionConjecture.LogBound.LegendreBlock.Sections
import SectionConjecture.LogBound.LegendreBlock.Holes

/-!
# The common Legendre line on the marking spread

Read all moving punctures and all coordinates from a single instance
of the generic list. The generic identities descend in the ring of
the spread before a lift or a complex embedding is chosen.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Sections

noncomputable section

open PeriodFlags TorusCharts.GenericData MarkedCharts MvPolynomial
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open scoped Classical

variable {F Ω K A J B : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K] [Algebra K Ω] [CommRing A] [CommRing B] {h d r : ℕ} {S : FlagData F h}
    {T : FrameData S d r} {σ : F →+* Ω} {xb : J → Ω}
    {ρ : A →+* K} {base : A →+* B}
    {e : B →+* markingField K (entries T σ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J (Index h)) A)}
    (v : Reading ρ (entries T σ xb) base e τ)
    (sub : lineTests (listed h d r J A) 1 ⊆ τ)

def line : PuncturedLineData B :=
  v.line _ _ (clear T σ xb ρ) sub

def coord (i : Fin h) : B := v.coord (.inl (.inl i))

def hole (p : Index h) : B := v.coord (.inr (.inr p))

omit [CharZero Ω] in
theorem coord_eq (i : Fin h) : Reading.ambient e (coord v i) = σ (S.y i) := by
  simpa only [eval₂Hom_X', generic] using! v.ambient_eval (X (.inl (.inl i)))

omit [CharZero Ω] in
theorem hole_eq (p : Index h) : Reading.ambient e (hole v p) = σ (pole S p) := by
  simpa only [eval₂Hom_X', generic] using! v.ambient_eval (X (.inr (.inr p)))

theorem hole_mem (p : Index h) : hole v p ∈ (line v sub).holes := by
  have hp : X p ∈ sections h A := by
    simp only [sections, Finset.mem_insert]
    exact .inr (.inr (.inr (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)))
  have hm : place h d r J A (X p) ∈ listed h d r J A :=
    Finset.mem_image.mpr ⟨_, hp, rfl⟩
  simpa only [place, rename_X, eval₂Hom_X'] using! v.line_mem _ _ (clear T σ xb ρ) sub hm

theorem holes : Holes (line v sub) (coord v) where
  aux := map_one (eval₂Hom base v.coord)
  cusp := by
    have hm : place h d r J A 0 ∈ listed h d r J A :=
      Finset.mem_image.mpr ⟨0, by simp [sections], rfl⟩
    simpa only [map_zero] using! v.line_mem _ _ (clear T σ xb ρ) sub hm
  pos := by
    have hm : place h d r J A 2 ∈ listed h d r J A :=
      Finset.mem_image.mpr ⟨2, by simp [sections], rfl⟩
    simpa only [map_ofNat] using! v.line_mem _ _ (clear T σ xb ρ) sub hm
  neg := by
    have hm : place h d r J A (-2) ∈ listed h d r J A :=
      Finset.mem_image.mpr ⟨-2, by simp [sections], rfl⟩
    simpa only [map_neg, map_ofNat] using! v.line_mem _ _ (clear T σ xb ρ) sub hm
  two := fun e₀ => by
    have hz := congrArg (Reading.ambient e) e₀
    rw [map_ofNat, map_zero] at hz
    norm_num at hz
  moving i j hj := by
    let p : Index h := (i, ⟨j-1, by omega⟩)
    have ej : p.2.val + 1 = j := by change j - 1 + 1 = j; omega
    refine ⟨hole v p, hole_mem v sub p, ?_, ?_, ?_⟩
    · intro eq
      apply (avoids S p).2.1
      apply σ.injective
      rw [← hole_eq v, eq, map_ofNat, map_ofNat]
    · intro eq
      apply (avoids S p).2.2
      apply σ.injective
      rw [← hole_eq v, eq, map_neg, map_neg, map_ofNat, map_ofNat]
    · apply v.ambient_injective
      rw [map_mul, map_sub, map_mul, map_ofNat, map_natCast, coord_eq, hole_eq]
      simpa only [map_mul, map_sub, map_ofNat, map_natCast, ej] using congrArg σ (equation S p)

/-- Apply this to the reading supplied by `Setup.marking_spread`.
A larger set of tests, for instance additional endpoint tests, is allowed. -/
theorem on_spread (E : IntermediateField ℚ ℂ) (tb : Set (MvPolynomial J A))
    (ht : genericTests d r tb (tests h A) ⊆ τ) :
    Common (line v ((included tb).trans ht)) ((2 : E)⁻¹) (coord v) :=
  (holes v _).common E

end
end SectionConjecture.LogBound.LegendreBlock.Sections
