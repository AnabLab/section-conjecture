import SectionConjecture.LogBound.TraceCharts.RebasePoints
import SectionConjecture.LogBound.TraceCharts.BlockRooms

/-!
# One field of definition for the actual rooms

Trmark 95–119, 189–209. Include the localization in the change
of scalars. The chart of the zero section is of finite type over ℚ,
so one finite set of functions on the translated cover controls
all of its moving coordinates. The choice precedes the frame levels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open scoped Classical

/-- A finite set of functions determines maps from the rational chart. -/
theorem rational_tests {k E : Type} [Field k] [CharZero k] [CommRing E]
    {d : ℕ} {a : MvPolynomial (Fin d) k →+* E} (W : RationalChart a) :
    ∃ s : Finset W.R, ∀ {Z : Type} [CommRing Z] [Algebra ℚ Z] (x y : W.R →+* Z),
      (∀ a ∈ s, x a = y a) → x = y := by
  let A := MvPolynomial (Fin d) ℚ
  let : Algebra A W.R := W.chart.toAlgebra
  have : Algebra.Etale A W.R := W.etale
  let : Algebra ℚ W.R := (W.chart.comp (algebraMap ℚ A)).toAlgebra
  have : IsScalarTower ℚ A W.R := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType ℚ W.R := Algebra.FiniteType.trans (S := A)
    inferInstance inferInstance
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℚ) (A := W.R)
  refine ⟨s, fun {Z} _ _ x y h => ?_⟩
  have he : x.toRatAlgHom = y.toRatAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs (fun a ha => h a ha)
  exact congrArg AlgHom.toRingHom he

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

/-- At the origin we can keep even the lift in the translated
cover fixed. Only the frames above it may need to be permuted. -/
theorem origin_test :
    ∃ t : Finset k, ∀ g : k ≃+* k, (∀ a ∈ t, g a = a) →
      ∀ u : Sol C.P.zeroPoint N₁, g.toRingHom.comp (u.toRingHom.comp R.coverBase) =
        u.toRingHom.comp R.coverBase := by
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite (Sol C.P.zeroPoint N₁) := Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  let := Fintype.ofFinite (Sol C.P.zeroPoint N₁)
  let b := (C.P.fromSpread B.ring).comp R.M.A.incl
  obtain ⟨s, hs⟩ := rational_tests R.M.A
  let h (x : Sol C.P.zeroPoint N₁ × R.M.A.R) := x.1 (b x.2)
  refine ⟨(Finset.univ ×ˢ s).image h, fun g hg u => ?_⟩
  have hb : g.toRingHom.comp (u.toRingHom.comp b) = u.toRingHom.comp b :=
    hs _ _ fun a ha => hg (h (u, a))
      (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_univ u, ha⟩))
  exact congrArg (fun f : R.M.A.R →+* k => f.comp R.M.D.ev) hb

/-- The comparison is defined on the entire translated cover. It
leaves the rational moving chart fixed, so it can be precomposed
with a Taylor lift without changing its marking coordinates. -/
theorem cover_maps
    (s₀ : Finset O.R) :
    ∃ t : Finset k, ∀ g : k ≃+* k, (∀ a ∈ t, g a = a) →
      ∃ (f : R₁ ≃+* R₁) (j : N₁ ≃+* N₁),
        (∀ c, f (algebraMap k R₁ c) = algebraMap k R₁ (g.symm c)) ∧
        (∀ a ∈ s₀, f (algebraMap O.R R₁ a) = algebraMap O.R R₁ a) ∧
        j.toRingHom.comp ((C.P.fromSpread B.ring).comp R.M.A.incl) =
          (C.P.fromSpread B.ring).comp R.M.A.incl ∧
        j.toRingHom.comp R.coverBase = R.coverBase ∧
        ∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (f a) := by
  have : Algebra.FiniteType k R₁ := Algebra.FiniteType.trans (S := O.R) inferInstance inferInstance
  have := C.P.finite B.ring
  have : Algebra.FiniteType k N₁ := Algebra.FiniteType.trans (S := R₁) inferInstance inferInstance
  let b := (C.P.fromSpread B.ring).comp R.M.A.incl
  obtain ⟨s, hs⟩ := rational_tests R.M.A
  obtain ⟨t, ht⟩ := RebasePoints.diagram (k := k)
    (s₀.image (algebraMap O.R R₁)) (s.image b)
  refine ⟨t, fun g hg => ?_⟩
  obtain ⟨f, j, hf, hf', hj, he⟩ :=
    ht g.symm (fun a ha => g.symm_apply_eq.mpr (hg a ha).symm)
  let : Algebra ℚ N₁ := ((algebraMap k N₁).comp (algebraMap ℚ k)).toAlgebra
  have hb : j.toRingHom.comp b = b := hs _ _ fun a ha => hj _ (Finset.mem_image_of_mem _ ha)
  refine ⟨f, j, hf, fun a ha => hf' _ (Finset.mem_image_of_mem _ ha), hb, ?_, he⟩
  exact congrArg (fun f : R.M.A.R →+* N₁ => f.comp R.M.D.ev) hb

/-- Rebase a point of the original chart, and every lift, by the
same maps. The entire translated cover can thus be used in the
Taylor comparison at the new embedding. -/
theorem rebase_chart {g : k ≃+* k} {f : R₁ ≃+* R₁} {j : N₁ ≃+* N₁}
    (hf : ∀ c, f (algebraMap k R₁ c) = algebraMap k R₁ (g.symm c))
    {s₀ : Finset O.R} (hs : ∀ a ∈ s₀, f (algebraMap O.R R₁ a) = algebraMap O.R R₁ a)
    (hb : j.toRingHom.comp R.coverBase = R.coverBase)
    (hj : ∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (f a))
    (x : O.R →ₐ[k] k) (hx : IsUnit (x C.P.d)) :
    ∃ (y : O.R →ₐ[k] k) (hy : IsUnit (y C.P.d)),
      (∀ a ∈ s₀, y a = g (x a)) ∧
      ∃ e : Sol (Division.Fractions.lift C.P.d x hx).toRingHom N₁ ≃
        Sol (Division.Fractions.lift C.P.d y hy).toRingHom N₁, ∀ u,
        g.toRingHom.comp (u.toRingHom.comp R.coverBase) =
          (e u).toRingHom.comp R.coverBase ∧
        ∀ χ ψ : k →+* qbar, ψ.comp g.toRingHom = χ →
          (χ.comp u.toRingHom).comp j.toRingHom = ψ.comp (e u).toRingHom := by
  let z := Division.Fractions.lift C.P.d x hx
  let v : R₁ →ₐ[k] k :=
    ⟨g.toRingHom.comp (z.toRingHom.comp f.toRingHom), fun a => by
      change g (z (f (algebraMap k R₁ a))) = a
      rw [hf, z.commutes]
      exact g.apply_symm_apply _⟩
  let y := v.comp (IsScalarTower.toAlgHom k O.R R₁)
  have hy : IsUnit (y C.P.d) := (IsLocalization.Away.algebraMap_isUnit C.P.d).map v
  have hyy : v = Division.Fractions.lift C.P.d y hy :=
    IsLocalization.algHom_ext (Submonoid.powers C.P.d)
      (Division.Fractions.lift_comp C.P.d y hy).symm
  have he (a) : Division.Fractions.lift C.P.d y hy a = g (z (f a)) :=
    DFunLike.congr_fun hyy.symm a
  refine ⟨y, hy, fun a ha => ?_, RebasePoints.changeFibre (x := z.toRingHom)
    (y := (Division.Fractions.lift C.P.d y hy).toRingHom) g j f hj he, fun u => ⟨?_, ?_⟩⟩
  · change g (z (f (algebraMap O.R R₁ a))) = g (x a)
    rw [hs a ha]
    exact congrArg g (DFunLike.congr_fun (Division.Fractions.lift_comp C.P.d x hx) a)
  · exact RingHom.ext fun a => congrArg (fun b => g (u b)) (RingHom.congr_fun hb a).symm
  · exact fun χ ψ h => RingHom.ext fun a => (RingHom.congr_fun h (u (j a))).symm

end BlockModel
end SectionConjecture.LogBound.TraceCharts
