import SectionConjecture.LogBound.Extension.Regular
import SectionConjecture.LogBound.LocalSplitting.PairOpen
import SectionConjecture.LogBound.InverseChart.Chart
import SectionConjecture.LogBound.InverseChart.EtaleCoordinates
import SectionConjecture.LogBound.InverseChart.Quadratic
import SectionConjecture.LogBound.TorusCharts.Principal
import Mathlib.RingTheory.RingHom.Etale

/-!
# The pair of ordinary arguments of the receiver

Trperiod 779–795, 982–1013 and trmark 119–141. This chart comes
before base change of the finite cover. The first coordinates have
their original constants and the second are centred at zero.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open SAV AV Vertical Vertical.Family TorusCharts InverseChart

variable {k : Type} [Field k] {G : AbVar k} (O : OriginChart G) {X I : Type}

/-- A simultaneous étale chart in the designated and independent
coordinates mapping by addition to the principal origin chart. -/
structure PairPatch (d : O.R) (slot : X → O.R) (delta : I → O.R) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra k A]
  atOrigin : A →ₐ[k] k
  left : O.R →ₐ[k] A
  right : O.R →ₐ[k] A
  pointL : atOrigin.comp left = O.origin
  pointR : atOrigin.comp right = O.origin
  etale : (MvPolynomial.aeval (R := k)
    (Sum.elim (left ∘ slot) (right ∘ delta))).toRingHom.Etale
  plus : Localization.Away d →ₐ[k] A
  add : G.map (plus.comp (IsScalarTower.toAlgHom k O.R (Localization.Away d))) (chartPoint O) =
    G.map left (chartPoint O) + G.map right (chartPoint O)
  zero : ∀ a : O.R, atOrigin (plus (algebraMap O.R (Localization.Away d) a)) = O.origin a

variable {O} {σ τ : Type} {u : σ → O.R}
  {n : ℕ} {V : Family G n} {T : V.B k} {U : ScalarChart (V := V) T τ}
  {s : V.Normalized O}

open Division
open scoped TensorProduct
open Algebra.TensorProduct

/-- Near a pair of points at the origin, the sum of the two arguments factors through the
origin chart, and the factorization retains the origin. -/
theorem exists_sum {T : Type} [CommRing T] [Algebra k T] (q : T →ₐ[k] k) (l r : O.R →ₐ[k] T)
    (hl : q.comp l = O.origin) (hr : q.comp r = O.origin) :
    ∃ (e : T) (he : IsUnit (q e)) (g : O.R →ₐ[k] Localization.Away e),
      G.map g (chartPoint O) =
        G.map ((IsScalarTower.toAlgHom k T (Localization.Away e)).comp l) (chartPoint O) +
          G.map ((IsScalarTower.toAlgHom k T (Localization.Away e)).comp r) (chartPoint O) ∧
      (Fractions.lift e q he).comp g = O.origin := by
  let X : G.Point T := G.map l (chartPoint O) + G.map r (chartPoint O)
  have h0 : G.map O.origin (chartPoint O) = 0 := O.point_origin
  have hX : G.map q X = O.toChart.point O.origin := by
    rw [map_add, ← G.map_comp, ← G.map_comp, hl, hr, h0, add_zero]
    exact O.point_origin.symm
  obtain ⟨e, he, g, hg⟩ := in_chart (C := O.toChart) X q O.origin hX
  change G.map g (chartPoint O) = _ at hg
  refine ⟨e, isUnit_iff_ne_zero.mpr he, g, ?_, ?_⟩
  · rw [hg, map_add, G.map_comp, G.map_comp]
  · apply O.toChart.point_injective
    change G.map _ (chartPoint O) = _
    rw [← hX, G.map_comp, hg, ← G.map_comp, Fractions.lift_comp]

/-- Once the sum is defined on an étale chart at the pair origin, invert the pullback of the
denominator to obtain the patch. -/
private def patchOfSum {X I E : Type} [Finite X] [Finite I] {slot : X → O.R} {delta : I → O.R}
    [CommRing E] [Algebra k E] [Algebra.FinitePresentation k E] (q : E →ₐ[k] k)
    (l r g : O.R →ₐ[k] E) (hl : q.comp l = O.origin) (hr : q.comp r = O.origin)
    (hg : q.comp g = O.origin)
    (hs : G.map g (chartPoint O) = G.map l (chartPoint O) + G.map r (chartPoint O))
    (hE : (algebraMap k E).FormalChart (Sum.elim (l ∘ slot) (r ∘ delta)))
    (d : O.R) (hd : O.origin d ≠ 0) : PairPatch O d slot delta := by
  have hgd : IsUnit (q (g d)) :=
    isUnit_iff_ne_zero.mpr (by rwa [← DFunLike.congr_fun hg d] at hd)
  let m : E →ₐ[k] Localization.Away (g d) := IsScalarTower.toAlgHom k E _
  have hm : (Fractions.lift (g d) q hgd).comp m = q := Fractions.lift_comp (g d) q hgd
  have hu : IsUnit ((m.comp g) d) := IsLocalization.Away.algebraMap_isUnit (g d)
  have hA : (algebraMap k (Localization.Away (g d))).FormalChart
      (Sum.elim (m.comp l ∘ slot) (m.comp r ∘ delta)) := by
    have h := hE.postcomp (.localization (A := Localization.Away (g d)) (.powers (g d)))
    rw [← IsScalarTower.algebraMap_eq] at h
    convert h using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have : Algebra.FinitePresentation k (Localization.Away (g d)) := .trans k E _
  exact {
    A := Localization.Away (g d)
    atOrigin := Fractions.lift (g d) q hgd
    left := m.comp l
    right := m.comp r
    pointL := by rw [← AlgHom.comp_assoc, hm, hl]
    pointR := by rw [← AlgHom.comp_assoc, hm, hr]
    etale := etale_aeval hA
    plus := Fractions.lift d (m.comp g) hu
    add := by rw [Fractions.lift_comp, G.map_comp, hs, map_add, ← G.map_comp, ← G.map_comp]
    zero := fun a => by
      rw [Fractions.lift_apply]
      exact (DFunLike.congr_fun hm (g a)).trans (DFunLike.congr_fun hg a) }

/-- Invert the pullback of the denominator on the given chart. -/
theorem nonempty_of_sum {X I E : Type} [Finite X] [Finite I] {slot : X → O.R} {delta : I → O.R}
    [CommRing E] [Algebra k E] [Algebra.FinitePresentation k E] (q : E →ₐ[k] k)
    (l r g : O.R →ₐ[k] E) (hl : q.comp l = O.origin) (hr : q.comp r = O.origin)
    (hg : q.comp g = O.origin)
    (hs : G.map g (chartPoint O) = G.map l (chartPoint O) + G.map r (chartPoint O))
    (hE : (algebraMap k E).FormalChart (Sum.elim (l ∘ slot) (r ∘ delta)))
    (d : O.R) (hd : O.origin d ≠ 0) : Nonempty (PairPatch O d slot delta) :=
  ⟨patchOfSum q l r g hl hr hg hs hE d hd⟩

attribute [local instance] PairPatch.ring PairPatch.alg

open AlgebraicGeometry in
/-- Retain the original centred parameters and a second list
of parameters on the independent chart. -/
theorem exists_pairPatch_over (ν : Parameters O.origin u) (d : O.R) (hd : O.origin d ≠ 0)
    {B : Type} [CommRing B] [Algebra k B] [Algebra.FinitePresentation k B]
    (j : O.R →ₐ[k] B) [AlgebraicGeometry.IsOpenImmersion (Sp.map j.toRingHom)]
    (b : B →ₐ[k] k) (hb : b.comp j = O.origin) (δ : ν.J → B)
    (hδ : (algebraMap k B).FormalChart δ)
    (hν : (algebraMap k B).FormalChart (j ∘ ν.coord)) :
    ∃ P : PairPatch O d (u ∘ ν.index) ν.coord,
      AlgebraicGeometry.IsOpenImmersion (Pullback.pairMap O P.left P.right) ∧
      ∃ v : B →ₐ[k] P.A, v.comp j = P.right ∧ P.atOrigin.comp v = b ∧
        (MvPolynomial.aeval (R := k)
          (Sum.elim (P.left ∘ u ∘ ν.index) (v ∘ δ))).toRingHom.Etale := by
  have := smooth O
  obtain ⟨f, hf, hL⟩ := exists_formalChart (z := u ∘ ν.index) ν.basis ν.selected
  let i : O.R →ₐ[k] Localization.Away f := IsScalarTower.toAlgHom k O.R _
  let q := productMap (Fractions.lift f O.origin (isUnit_iff_ne_zero.mpr hf)) b
  have hl : q.comp (includeLeft.comp i) = O.origin := by
    rw [← AlgHom.comp_assoc, productMap_left, Fractions.lift_comp]
  have hr : q.comp (includeRight.comp j) = O.origin := by
    rw [← AlgHom.comp_assoc, productMap_right, hb]
  have hT := formalChart_tensor hL hν
  have : Algebra.FinitePresentation k (Localization.Away f) := .trans k O.R _
  have : Algebra.FinitePresentation k (Localization.Away f ⊗[k] B) :=
    .trans k (Localization.Away f) _
  obtain ⟨e, he, g, hs, hg⟩ := exists_sum q _ _ hl hr
  have hj := Fractions.lift_comp e q he
  have : Algebra.FinitePresentation k (Localization.Away e) :=
    .trans k (Localization.Away f ⊗[k] B) _
  have hE := hT.postcomp (.localization (A := Localization.Away e) (.powers e))
  rw [← IsScalarTower.algebraMap_eq] at hE
  refine ⟨patchOfSum (Fractions.lift e q he) _ _ g ?_ ?_ hg hs ?_ d hd, ?_, ?_⟩
  · rw [← AlgHom.comp_assoc, hj, hl]
  · rw [← AlgHom.comp_assoc, hj, hr]
  · convert hE using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · have : AlgebraicGeometry.IsOpenImmersion (Sp.map i.toRingHom) := by
      change AlgebraicGeometry.IsOpenImmersion (Sp.map (algebraMap O.R (Localization.Away f)))
      unfold Sp.map
      infer_instance
    exact Pullback.pairMap_away (Pullback.pairMap_away (Pullback.pairMap_tensor O i j) e) (g d)
  · let m := IsScalarTower.toAlgHom k (Localization.Away f ⊗[k] B) (Localization.Away e)
    let m' := IsScalarTower.toAlgHom k (Localization.Away e) (Localization.Away (g d))
    refine ⟨m'.comp (m.comp includeRight), rfl, ?_, ?_⟩
    · have hu : IsUnit (Fractions.lift e q he (g d)) :=
        isUnit_iff_ne_zero.mpr (by rwa [← DFunLike.congr_fun hg d] at hd)
      change (Fractions.lift (g d) (Fractions.lift e q he) hu).comp
        (m'.comp (m.comp includeRight)) = b
      rw [← AlgHom.comp_assoc, Fractions.lift_comp, ← AlgHom.comp_assoc,
        Fractions.lift_comp, productMap_right]
    · have h := (formalChart_tensor hL hδ).postcomp
        (.localization (A := Localization.Away e) (.powers e))
      rw [← IsScalarTower.algebraMap_eq] at h
      have h' := h.postcomp (.localization (A := Localization.Away (g d)) (.powers (g d)))
      rw [← IsScalarTower.algebraMap_eq] at h'
      have : Algebra.FinitePresentation k (Localization.Away (g d)) :=
        .trans k (Localization.Away e) _
      change (MvPolynomial.aeval (R := k) (Sum.elim
        (m' ∘ m ∘ (includeLeft : Localization.Away f →ₐ[k] Localization.Away f ⊗[k] B)
          ∘ i ∘ u ∘ ν.index)
        (m' ∘ m ∘ (includeRight : B →ₐ[k] Localization.Away f ⊗[k] B) ∘ δ))).toRingHom.Etale
      apply etale_aeval
      convert h' using 1
      exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)

/-- Retain the open immersion in the product for the compactness
argument and the principal étale chart of the independent variables
for the change of centre. -/
theorem exists_open_pairPatch (b : Parameters O.origin u) (d : O.R) (hd : O.origin d ≠ 0) :
    ∃ P : PairPatch O d (u ∘ b.index) b.coord,
      AlgebraicGeometry.IsOpenImmersion (Pullback.pairMap O P.left P.right) ∧
      ∃ h : O.R, IsUnit (P.right h) ∧
        (MvPolynomial.aeval (R := k)
          (algebraMap O.R (Localization.Away h) ∘ b.coord)).toRingHom.Etale := by
  have := smooth O
  obtain ⟨f, hf, h⟩ := exists_formalChart (z := b.coord) b.basis
    fun j => (b.linear_coord j).symm
  let i := IsScalarTower.toAlgHom k O.R (Localization.Away f)
  let q := Fractions.lift f O.origin (isUnit_iff_ne_zero.mpr hf)
  have : Algebra.FinitePresentation k (Localization.Away f) := .trans k O.R _
  have : AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Sp.map i.toRingHom) := by
    change AlgebraicGeometry.IsOpenImmersion
      (AlgebraicGeometry.Sp.map (algebraMap O.R (Localization.Away f)))
    unfold AlgebraicGeometry.Sp.map
    infer_instance
  obtain ⟨P, ho, v, hv, -, -⟩ := exists_pairPatch_over b d hd i q
    (Fractions.lift_comp f O.origin _) (i ∘ b.coord) h h
  refine ⟨P, ho, f, ?_, etale_aeval h⟩
  rw [← hv, AlgHom.comp_apply]
  exact (show IsUnit (i f) from IsLocalization.Away.algebraMap_isUnit f).map v

/-- The patch lands in any given principal neighbourhood of the origin of the chart. The
parameters are étale coordinates on a principal neighbourhood of the origin, and the sum of the
two arguments factors through the chart on a principal open of the product. -/
theorem exists_pairPatch_of_ne_zero (b : Parameters O.origin u) (d : O.R)
    (hd : O.origin d ≠ 0) : Nonempty (PairPatch O d (u ∘ b.index) b.coord) :=
  (exists_open_pairPatch b d hd).elim fun P _ => ⟨P⟩

-- The generation hypothesis is part of the interface: it is what makes the parameters exist.
set_option linter.unusedVariables false in
/-- **The étale chart of the two ordinary arguments** (Trperiod 779–795, 982–1013, trmark
119–141). For the parameters already selected at the origin, the raw coordinates of the
designated argument and the centred coordinates of the independent one are simultaneous étale
coordinates on a neighbourhood of the pair origin, on which the sum of the arguments lands in
the principal open of the translated section. -/
theorem exists_pairPatch [CharZero k] [Finite σ] (b : Parameters O.origin u) (P : U.Pullback s)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Nonempty (PairPatch O P.d (u ∘ b.index) b.coord) :=
  exists_pairPatch_of_ne_zero b P.d P.regular

end SectionConjecture.LogBound.LocalSplitting.Receiver
