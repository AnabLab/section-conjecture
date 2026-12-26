import SectionConjecture.LogBound.LocalSplitting.PairPatch
import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback

/-!
# The corrected pair gives a lift of the prescribed division

Trperiod 982–1013. The two restrictions of the corrected reading
determine its image under addition. Restriction to the translated
cover therefore recovers a unique point of the division fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

open SAV AV Vertical Vertical.Family TorusCharts InverseChart Division
open OAI.NumberTheory.Transcendence

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {X I : Type} {d : O.R} {s : X → O.R} {δ : I → O.R} (P : PairPatch O d s δ)

/-- A pair with right component zero adds to its left component,
including as a point of the principal open. -/
theorem at_division (t : P.A →ₐ[k] k) (v : O.R →ₐ[k] k)
    (hl : t.comp P.left = v) (hr : t.comp P.right = O.origin) :
    ∃ hv : IsUnit (v d), t.comp P.plus = Fractions.lift d v hv := by
  let j := IsScalarTower.toAlgHom k O.R (Localization.Away d)
  have he : (t.comp P.plus).comp j = v := by
    apply O.toChart.point_injective
    change G.map _ (chartPoint O) = G.map _ (chartPoint O)
    rw [AlgHom.comp_assoc, G.map_comp, P.add, map_add, ← G.map_comp, ← G.map_comp, hl, hr,
      show G.map O.origin (chartPoint O) = 0 from O.point_origin, add_zero]
  have hu : IsUnit (v d) := by
    rw [← he]
    exact (IsLocalization.Away.algebraMap_isUnit d).map (t.comp P.plus)
  refine ⟨hu, IsLocalization.algHom_ext (Submonoid.powers d) ?_⟩
  exact he.trans (Fractions.lift_comp d v hu).symm

variable [CharZero k] [IsAlgClosed k] (E : Type) [CommRing E] [Algebra (Localization.Away d) E]

local notation "R" => Pullback.Cover P.plus.toRingHom E
local notation "inc" => algebraMap P.A R

/-- The actual corrected reading on the full pullback, restricted
to the translated cover, comes from a unique lift of the division. -/
theorem division_lift (v : O.R →ₐ[k] k) (χ : k →+* qbar) (qb : R →+* qbar)
    (hl : qb.comp ((inc).comp P.left.toRingHom) = χ.comp v.toRingHom)
    (hr : qb.comp ((inc).comp P.right.toRingHom) = χ.comp O.origin.toRingHom) :
    ∃ hv : IsUnit (v d), ∃! b : Sol (Fractions.lift d v hv).toRingHom E,
      qb.comp (Pullback.fromCover P.plus.toRingHom E) = χ.comp b.toRingHom := by
  have hχ : χ.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (algebraMap ℚ k) χ
    rw [show χ.comp (algebraMap ℚ k) = algebraMap ℚ qbar from Subsingleton.elim _ _]
    exact fun x => Algebra.IsIntegral.isIntegral x
  let e := RingEquiv.ofBijective χ (IsAlgClosed.ringHom_bijective_of_isIntegral _ hχ)
  let f := e.symm.toRingHom.comp qb
  have hf (x : R) : χ (f x) = qb x := e.apply_symm_apply _
  have h₁ (x : O.R) : f (inc (P.left x)) = v x :=
    χ.injective ((hf _).trans (RingHom.congr_fun hl x))
  have h₂ (x : O.R) : f (inc (P.right x)) = O.origin x :=
    χ.injective ((hf _).trans (RingHom.congr_fun hr x))
  let t : P.A →ₐ[k] k := ⟨f.comp inc, fun x => by
    have h := h₁ (algebraMap k O.R x)
    rw [P.left.commutes, v.commutes] at h
    exact h⟩
  obtain ⟨hv, hg⟩ := P.at_division t v (AlgHom.ext h₁) (AlgHom.ext h₂)
  let y := f.comp (Pullback.fromCover P.plus.toRingHom E)
  have hy (x : Localization.Away d) :
      y (algebraMap _ E x) = Fractions.lift d v hv x := by
    have hx : Pullback.fromCover P.plus.toRingHom E (algebraMap _ E x) = inc (P.plus x) := by
      let := P.plus.toRingHom.toAlgebra
      exact (Algebra.TensorProduct.algebraMap_apply' (A := P.A) (B := E) x).symm
    change f (Pullback.fromCover P.plus.toRingHom E (algebraMap _ E x)) = _
    rw [hx]
    exact DFunLike.congr_fun hg x
  refine ⟨hv, ⟨y, hy⟩, RingHom.ext (fun z => (hf _).symm), ?_⟩
  exact fun z hz => Sol.ext fun x => χ.injective ((RingHom.congr_fun hz x).symm.trans (hf _).symm)

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
