import SectionConjecture.LogBound.AbelianPanel
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
import OAI.NumberTheory.Transcendence.MixedTate.AV.XCellBetti

/-!
# Constant absolute cohomology over a Hall

Use geometric base change for the constant family. Normalize the degree-zero
class on the point by the unit in de Rham cohomology of the ground field.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall}

private lemma compact_single (B : SchFT H.E) [Smooth B.π] [IsProjective B.π] :
    Compatible (single B) :=
  Compatible.single (SnPair.compact B)

/-- A constant smooth projective variety satisfies base change over the ground field. -/
lemma compact_coho {B : SchFT H.E} [Smooth B.π] [IsProjective B.π] (i : ℤ) :
    DRCoho (single B) i :=
  have := CohomologyFiberLaws.holds
  CohomologyFiberLaws.bundle (algebraMap H.E ℂ) (compact_single B) i

section

variable {K L : Type} [CommRing K] [CommRing L] {t : K →+* L}
    {X : Cell (SchFT K)} {Y : Cell (SchFT L)}
    {u : Along Y X (Sp.map t)} {ι : Type} {i : ℤ}

/-- A prescribed frame pulls back to a basis under cohomological base change. -/
lemma cartFrame (hu : u.IsCart) (h : DRCoho X i)
    (b : Basis ι K (X.HN i)) :
    ∃ d : Basis ι L (Y.HN i), ∀ j, d j = u.pullN i (b j) :=
  ⟨(h.bc hu).basis b, (h.bc hu).basis_apply b⟩

end

/-- A Betti basis over the number field fixes the rank over the entire Hall.
The nonzero shrinking element supplied by `local_basis` is already a unit. -/
lemma single_rank {B : SchFT H.E} [Smooth B.π] [IsProjective B.π]
    {Y : SchFT H.A} (c : SFT.Cart (Sp.map (algebraMap H.E H.A)) Y B) (i : ℤ) {ι : Type} [Fintype ι]
    (b : Basis ι ℚ ((single B).HB (base H) ℚ i)) :
    Nonempty (Basis ι H.A ((single Y).HN i)) := by
  have := CohomologyFiberLaws.holds
  obtain ⟨r, hr, h⟩ := (CohomologyFiberLaws.bundle (algebraMap H.E ℂ)
    (compact_single B) i).local_basis (algebraMap H.E ℂ) b
  exact h (Along.isCart_singleCart c)
    ((isUnit_iff_ne_zero.mpr (show r ≠ 0 by rintro rfl; simp at hr)).map _)

private lemma point_compatible (H : Hall) :
    Compatible (single (SFT.base (Sp H.E))) := by
  have : Smooth (SFT.base (Sp H.E)).π := by change Smooth (𝟙 _); infer_instance
  have : IsProjective (SFT.base (Sp H.E)).π := by change IsProjective (𝟙 _); infer_instance
  exact compact_single _

/-- Ground-field degree-zero frame whose image under the comparison with
the derived de Rham cohomology is the constant one. -/
def fieldUnit (H : Hall) : Basis Unit H.E ((single (SFT.base (Sp H.E))).HN 0) :=
  have := Geo.Comparison.assembled
  let h := fromN_bijective (single (SFT.base (Sp H.E))) (algebraMap H.E ℂ)
    (fun _ => by change Smooth (𝟙 _); infer_instance) 0
  ((Basis.singleton Unit H.E).map (LinearEquiv.ofBijective _
    (bijective_unitD (algebraMap H.E ℂ)))).map (LinearEquiv.ofBijective _ h).symm

lemma fieldUnit_value (H : Hall) :
    (single (SFT.base (Sp H.E))).fromN 0 (fieldUnit H ()) = unitD H.E 1 := by
  unfold fieldUnit
  simp only [Basis.map_apply, Basis.singleton_apply]
  have := Geo.Comparison.assembled
  let h := fromN_bijective (single (SFT.base (Sp H.E))) (algebraMap H.E ℂ)
    (fun _ => by change Smooth (𝟙 _); infer_instance) 0
  exact (LinearEquiv.ofBijective _ h).apply_symm_apply (unitD H.E 1)

/-- The point has no degree-one relative de Rham cohomology. -/
theorem point_one (H : Hall) :
    Subsingleton ((single (SFT.base (Sp H.A))).HN 1) := by
  have : Nonempty ((SFT.base (Sp H.E)).pt (base H)) := ⟨SFT.basePt _⟩
  have : Subsingleton (Betti.cohom ℚ ((SFT.base (Sp H.E)).pt (base H)) 1) :=
    Betti.cohom_subsingleton_contractible (by decide)
  have := (singleB (base H) ℚ 1 (SFT.base _)).injective.subsingleton
  have := CohomologyFiberLaws.holds
  obtain ⟨r, hr, h⟩ := (CohomologyFiberLaws.bundle (algebraMap H.E ℂ)
    (point_compatible H) 1).local_basis (algebraMap H.E ℂ) (Basis.empty _ (ι := Empty))
  obtain ⟨b⟩ := h (Along.isCart_singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A))))
    ((isUnit_iff_ne_zero.mpr (show r ≠ 0 by rintro rfl; simp at hr)).map _)
  exact b.equivFun.injective.subsingleton

/-- The degree-zero basis over the Hall is the pullback of the normalized unit. -/
theorem pointFrame (H : Hall) :
    ∃ d : Basis Unit H.A ((single (SFT.base (Sp H.A))).HN 0),
      ∀ j, d j = (Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0 (fieldUnit H j) :=
  cartFrame (t := algebraMap H.E H.A) (Along.isCart_singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A))))
    (have := CohomologyFiberLaws.holds
     CohomologyFiberLaws.bundle (algebraMap H.E ℂ) (point_compatible H) 0) (fieldUnit H)

/-- Geometric connectedness gives rank one in degree zero for the constant abelian family. -/
theorem abelian_zero (G : AGp (Sp H.E)) (h : G.AbVar) :
    Nonempty (Basis Unit H.A ((single (overHall G)).HN 0)) := by
  have := AGp.ExpTheory.assembled
  have := (h.toGood.exp_surjective (base H)).pathConnectedSpace (G.continuous_exp (base H))
  have := h.smooth
  have := h.projective
  let b := (Basis.singleton Unit ℚ).map
    (Betti.constEquiv (G.pt (base H)) ℚ ℚ ≪≫ₗ (G.singlePt (base H) ℚ 0).symm)
  exact single_rank (H := H) (B := G.alg) (G.alg.cart (Sp.map (algebraMap H.E H.A))) 0 b

end SectionConjecture.LogBound.AbelianPanel
