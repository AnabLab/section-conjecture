import SectionConjecture.Standard.GoodReductionDual
import SectionConjecture.Standard.JacobianUnique
import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.Standard.PicardZeroCurve

/-!
# Good reduction from the relative Picard scheme

The abelian scheme used in §4 (`splitlocal.tex`, lines 5–21) can be obtained
from the relative Picard scheme of a good model of the curve. Its generic
Pic⁰ has a dual with the Albanese property over every extension with a point.

* `SmoothProjCurve.HasGoodReduction.jacobian`: the Jacobian of a curve with good reduction has
  good reduction, because it is an Albanese variety of the curve over every extension with a
  point (`SmoothProjCurve.GoodModel.hasGoodReduction_of_forall_isAlbanese`). That result rests
  on the relative Jacobian over the valuation ring of the inertia field
  (`SmoothProjCurve.GoodModel.exists_relativeJacobian_of_henselian`) and descent of good
  reduction (`Standard.GoodReductionDescent.hasGoodReduction_of_inertiaField`).
-/

namespace SectionConjecture.JacobianExistence

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

variable {k : Type} [Field k] {O : ValuationSubring k} [IsDiscreteValuationRing O]
  {X : SmoothProjCurve k}

/-- **Standard result.** The generic fibre of the relative Pic⁰ of a smooth proper curve
over a DVR with geometrically connected fibres has good reduction. After any field extension
with a point on the curve, it represents the families of fibrewise algebraically trivial
line bundles based at that point. This supplies the Picard scheme for §4
(`splitlocal.tex`, lines 5–21).

The relative dimension of `𝒳` is locally constant by smoothness and equals one on the
generic fibre, which is dense by flatness. The relative Pic⁰ is an abelian scheme and
commutes with base change. Over `L`, normalization along `x` removes twists from the
parameter scheme and gives the Poincaré class `P`, with addition given by tensor product.
No point over `k` is required.

S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models* (1990), §9.3 and §9.4, Proposition 4,
and J. S. Milne, *Jacobian Varieties* (revised 2021), Theorem 8.1 and the discussion
following it on smooth families. Searched Mathlib, TauCeti, openai/math and the other
dependencies. `FunctionFieldBSD.PicardSchemes` and `exists_picZero_form` work over fields.
`Picard.ThetaConstruction` treats rigidified bundles on abelian schemes. The construction
of the relative Pic⁰ over a DVR needs further decomposition. -/
theorem exists_good_picZero [PerfectField (IsLocalRing.ResidueField O)] (𝒳 : X.GoodModel O) :
    ∃ (C : AGp (Sp k)) (hC : C.AbVar), (ofTC (asTC hC)).HasGoodReduction O ∧
      ∀ (L : Type) [Field L] [Algebra k L] (x : star L ⟶ X.sftBaseChange L),
        ∃ P, RepresentsZero (X.sftBaseChange L) x (C.baseChange (Sp.map (algebraMap k L))) P := by
  obtain ⟨C, hC, hpic⟩ := exists_picZero_abVar X
  exact ⟨C, hC, hasGoodReduction_of_representsZero 𝒳 hC hpic, hpic⟩

/-- If an abelian variety with good reduction represents Pic⁰ over every extension with
a point, its dual gives the chosen Jacobian a good model for §4 (`splitlocal.tex`, lines 5–21). -/
theorem hasGoodReduction_jacobian_of_picZero {C : AGp (Sp k)} (hC : C.AbVar)
    (hgood : (ofTC (asTC hC)).HasGoodReduction O)
    (hpic : ∀ (L : Type) [Field L] [Algebra k L] (x : star L ⟶ X.sftBaseChange L),
      ∃ P, RepresentsZero (X.sftBaseChange L) x (C.baseChange (Sp.map (algebraMap k L))) P) :
    X.jacobian.HasGoodReduction O := by
  obtain ⟨J, Q, q⟩ := DualTheory.exists_dual hC
  have hi : IsAbPart (𝟙 C) := by
    refine ⟨hC, ?_, ?_⟩ <;> rw [AGp.id_alg, SFT.id_hom] <;> infer_instance
  have key (L : Type) [Field L] [Algebra k L] (x₀ : X.Point L) :
      ∃ a : X.baseChange L ⟶ ((asTC q.right).baseChange L).toOver,
        AbelianVariety.IsAlbanese x₀ a := by
    let J' := (asTC q.right).baseChange L
    obtain ⟨g⟩ := exists_cart_baseChange q.right L
    let x : star L ⟶ X.sftBaseChange L := ⟨x₀.left, Over.w x₀⟩
    let u := Sp.map (algebraMap k L)
    obtain ⟨P, r⟩ := hpic L x
    obtain ⟨b, hb, hu⟩ :=
      pointed_albanese r (hi.base (C.cart u) (C.cart u)) (q.base (C.cart u) g)
    exact ⟨_, isAlbanese_of_pointed x₀ J' b hb hu⟩
  let D : JacobianData k X :=
    ⟨asTC q.right, fun L _ _ x ↦ (key L x).choose, fun L _ _ x ↦ (key L x).choose_spec⟩
  obtain ⟨e⟩ := Standard.nonempty_iso_jacobianData (Iso.refl X.toOver) D X.jacobianData
  obtain ⟨𝒜⟩ := hasGoodReduction_of_isDual q hgood
  exact ⟨SAV.AbVar.GoodModel.ofTCIso (J := D.J) 𝒜 e⟩

end SectionConjecture.JacobianExistence

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti

variable {k : Type} [Field k] {O : ValuationSubring k}

/-- **Standard result.** A curve with good reduction over a discrete valuation ring has a
Jacobian with good reduction: for a smooth proper model `𝒳` with geometrically connected
fibres, `Pic⁰_{𝒳/O}` is an abelian scheme whose generic fibre is the Jacobian.
S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.4, Proposition 4 (and
§9.3 for the representability of the relative Picard functor).
Proof: the Jacobian is an Albanese variety of the curve over every extension with a point
(`SmoothProjCurve.isAlbanese_abelJacobi`), so
`SmoothProjCurve.GoodModel.hasGoodReduction_of_forall_isAlbanese` applies; like that result, this
assumes that the residue field of `O` is perfect. -/
theorem _root_.SectionConjecture.SmoothProjCurve.HasGoodReduction.jacobian
    {X : SmoothProjCurve k} [IsDiscreteValuationRing O] [PerfectField (IsLocalRing.ResidueField O)]
    (h : X.HasGoodReduction O) :
    X.jacobian.HasGoodReduction O := by
  obtain ⟨𝒳⟩ := h
  exact 𝒳.hasGoodReduction_of_forall_isAlbanese (J := X.jacobian.toTC)
    fun L _ _ x ↦ ⟨_, X.isAlbanese_abelJacobi L x⟩

end SectionConjecture.Standard
