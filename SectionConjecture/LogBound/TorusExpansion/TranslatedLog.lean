import Mathlib.RingTheory.MvPowerSeries.Substitution
import SectionConjecture.LogBound.TorusCharts.FormalLifts
import SectionConjecture.LogBound.RegularForms.Entries

/-!
# The logarithm of the inverse on the translated chart

Trperiod 950–969. After removing the torsion translate, pulling the
inverse back along the section gives the section itself. This specifies
the logarithm in the horizontal and vertical coordinates used in the tape.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension.Primitive

noncomputable section

open SAV AV Vertical InverseChart MvPowerSeries

variable {k σ ρ : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r h : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} (P : Primitive s e)
  (z : ρ → O.R) (p : Fin r → MvPowerSeries (Fin h) k)

/-- Logarithm in the displayed Lie coordinates, at the formal inverse
with the torsion point already subtracted. -/
def chartLog : ρ ⊕ Fin n → MvPowerSeries (Fin h) k :=
  Sum.elim (fun l => ∑ j, b.slope (z l) j • subst p (P.ℓ (e (.inl j))))
    (fun l => subst p (P.ℓ (e (.inr l))))

/-- It suffices to check the inverse as an equality of formal points.
This is independent of the digit rule and of the scale. -/
theorem chartLog_section {f : O.R →ₐ[k] b.Series} (hf : b.IsInverse f)
    {Y : V.B (MvPowerSeries (Fin h) k)} (hp : Presents s e p Y)
    {t : Fin h → b.Series} (ht : ∀ i, constantCoeff (t i) = 0)
    (hY : V.map (substAlgHom (hasSubst_of_constantCoeff_zero ht)) Y = V.map f s.val)
    (i : ρ ⊕ Fin n) : subst t (P.chartLog z p i) = RegularForms.entries P z i := by
  have hs : Presents s e (pack e (f ∘ b.coord) 0) (split s f 0) :=
    .of_split hf.origin (fun _ => map_zero _)
  rw [show f ∘ b.coord = X from funext hf.parameter, split, map_zero, add_zero] at hs
  have hi := hp.substitute ht
  rw [hY] at hi
  have hs₀ := hasSubst_of_constantCoeff_zero ht
  have h (j : Fin r) : subst t (subst p (P.ℓ j)) = P.series j := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hp.centered) hs₀, hi.inj hs]
    rfl
  cases i with
  | inl l =>
    simp only [chartLog, RegularForms.entries, Sum.elim_inl]
    rw [← substAlgHom_apply hs₀, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, substAlgHom_apply, h]
  | inr l => exact h _

end
end SectionConjecture.LogBound.FormalExtension.Primitive

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Vertical Vertical.Family Division InverseChart FormalExtension MvPowerSeries

variable {k : Type} [Field k] {E : Type} [CommRing E] [Algebra k E]
  {h : ℕ} {J : Type} [Fintype J]

/-- Invert the scalar étale coordinates at the given origin and
recover any formal point above it by substitution. -/
theorem chart_inverse (z : Fin h → E) (χ : E →ₐ[k] k)
    (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (g : E →ₐ[k] MvPowerSeries J k) (hg : centre.comp g = χ) :
    let t := fun i => g (z i) - C (χ (z i))
    ∃ f : E →ₐ[k] MvPowerSeries (Fin h) k,
      centre.comp f = χ ∧ (∀ i, f (z i) = C (χ (z i)) + X i) ∧
      ∃ ht : ∀ i, constantCoeff (t i) = 0, (substAlgHom
        (hasSubst_of_constantCoeff_zero ht)).comp f = g := by
  intro t
  let L := MvPolynomial (Fin h) k
  let ι := MvPolynomial.eval₂Hom (algebraMap k E) z
  let : Algebra L E := ι.toAlgebra
  have : Algebra.Etale L E := RingHom.etale_algebraMap.mp het
  let u := MvPolynomial.eval₂Hom (C : k →+* MvPowerSeries (Fin h) k)
    (fun i => C (χ (z i)) + X i)
  have hχ : χ.toRingHom.comp (algebraMap L E) = constantCoeff.comp u := by
    change χ.toRingHom.comp ι = _
    ext x <;> simp [ι, u]
  obtain ⟨f, hf, _⟩ := Expansion.existsUnique u χ.toRingHom hχ
  have hfι : f.comp ι = u := hf.1
  let f₀ : E →ₐ[k] MvPowerSeries (Fin h) k :=
    { f with
      commutes' := fun a => by
        have h := RingHom.congr_fun hfι (MvPolynomial.C a)
        simpa [ι, u, MvPowerSeries.algebraMap_apply] using h }
  have ht (i) : constantCoeff (t i) = 0 := by
    have h : constantCoeff (g (z i)) = χ (z i) := DFunLike.congr_fun hg (z i)
    dsimp only [t]
    rw [map_sub, h, constantCoeff_C, sub_self]
  refine ⟨f₀, AlgHom.ext fun x => RingHom.congr_fun hf.2 x, fun i => ?_, ht, ?_⟩
  · have h := RingHom.congr_fun hfι (MvPolynomial.X i)
    simpa [ι, u] using! h
  let hs := hasSubst_of_constantCoeff_zero ht
  let b := (substAlgHom (R := k) hs).toRingHom
  have hb : constantCoeff.comp b = (RingHom.id k).comp constantCoeff :=
    RingHom.ext fun p => by
      change constantCoeff (substAlgHom hs p) = constantCoeff p
      rw [substAlgHom_apply, closed_point ht]
  have hgg : Expansion.Through (b.comp u) ((RingHom.id k).comp χ.toRingHom) g.toRingHom := by
    refine ⟨?_, RingHom.ext fun x => DFunLike.congr_fun hg x⟩
    change g.toRingHom.comp ι = _
    ext i : 1
    · simp [ι, b, u]
      exact RingHom.ext fun x => ((substAlgHom (R := k) hs).commutes x).symm
    · simp [ι, b, u, subst_add hs, subst_X hs, t]
  let := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  exact AlgHom.ext fun x => RingHom.congr_fun (hf.compatible b (RingHom.id k) hb hgg) x

variable {G : AbVar k} {n r : ℕ} {V : Family G n} {O : OriginChart G}
  {σ τ : Type} {u : σ → O.R} {b : Parameters O.origin u} {s : V.Normalized O}

omit [Fintype J] in
theorem presents_of_zero (e : b.J ⊕ Fin n ≃ Fin r) {Y : V.B (MvPowerSeries J k)}
    (hY : V.map centre Y = 0) : ∃ p, Presents s e p Y := by
  obtain ⟨d, hd, f, hf⟩ := in_chart (V.π _ Y) centre O.origin (by
    rw [← V.project, hY, map_zero, O.point_origin])
  let i := IsScalarTower.toAlgHom k (MvPowerSeries J k) (Localization.Away d)
  obtain ⟨z, hz⟩ := (V.kernel (V.map i Y - V.map f s.val)).mp
    (by rw [map_sub, V.project, V.project, s.proj, hf, sub_self])
  have hu : IsUnit d := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd)
  let a := Fractions.lift d (AlgHom.id k _) hu
  have hi : a.comp i = AlgHom.id k _ := Fractions.lift_comp _ _ hu
  have h : split s (a.comp f) (a ∘ z) = Y := by
    rw [split, ← V.comp, ← V.vector, hz, ← map_add, add_sub_cancel, V.comp, hi, V.identity]
  rw [← h] at hY ⊢
  exact exists_presents e hY

namespace ScalarChart

variable {T : V.B k} (U : ScalarChart (V := V) T τ)

/-- The point over the coordinate ring of the entire scalar chart. -/
def fullPoint : V.B (Localization.Away U.h) :=
  V.map (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) U.C.R) (Localization.Away U.h))
    (V.map (IsScalarTower.toAlgHom k U.C.R (MvPolynomial (Fin n) U.C.R)) U.t.val +
      V.ι _ MvPolynomial.X)

theorem fullPoint_at {A : Type} [CommRing A] [Algebra k A]
    (x : U.C.R →ₐ[k] A) (z : Fin n → A) (hu : IsUnit (evaluate x z U.h)) :
    V.map (Fractions.lift U.h (evaluate x z) hu) U.fullPoint =
      V.map x U.t.val + V.ι _ z := by
  have h : (evaluate x z).comp (IsScalarTower.toAlgHom k U.C.R (MvPolynomial (Fin n) U.C.R)) =
      x := by
    apply AlgHom.ext
    intro a
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hz : (evaluate x z) ∘ MvPolynomial.X = z := by
    funext i
    simp [evaluate]
  rw [fullPoint, V.comp, Fractions.lift_comp, map_add, V.comp, h, V.vector, hz]

theorem fullPoint_centre : V.map U.centre U.fullPoint = T := by
  rw [centre, fullPoint_at]
  exact U.t.decompose T U.χ U.point

theorem fullPoint_pullback (P : U.Pullback s) :
    V.map P.ψ U.fullPoint = V.map
      (IsScalarTower.toAlgHom k O.R (Localization.Away P.d)) (translate s T) := by
  rw [Pullback.ψ, fullPoint_at, P.equation]

end ScalarChart

/-- On the scalar chart subtract the torsion translate, then take the logarithm
of the resulting formal point in the given basis. Its pullback to the
unscaled inverse is exactly the list of primitives in the arc. -/
theorem ScalarChart.Pullback.section_log {T : V.B k} {U : ScalarChart (V := V) T τ}
    (P : U.Pullback s) (tor : Fin h ↪ τ)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun i => (U.y (tor i)).val)).Etale) {f : O.R →ₐ[k] b.Series}
    (hf : b.IsInverse f) (hd : IsUnit (f P.d)) {e : b.J ⊕ Fin n ≃ Fin r}
    (R : Primitive s e) {ρ : Type} (z : ρ → O.R) :
    ∃ log : ρ ⊕ Fin n → MvPowerSeries (Fin h) k, ∀ j,
      subst (fun i => P.values.atPoint f hd (tor i) -
        MvPowerSeries.C (P.values.atOrigin (tor i))) (log j) =
        RegularForms.entries R z j := by
  let g := (Fractions.lift P.d f hd).comp P.ψ
  have hg : FormalExtension.centre.comp g = U.centre := by
    dsimp only [g]
    rw [← AlgHom.comp_assoc, TorusCharts.lift_comp]
    simp only [show FormalExtension.centre.comp f = O.origin from AlgHom.ext hf.origin]
    exact P.centre
  obtain ⟨F, hF, _, ht, hFg⟩ := chart_inverse (fun i => (U.y (tor i)).val) U.centre het g hg
  let Y := V.map F U.fullPoint - V.map (Algebra.ofId k (MvPowerSeries (Fin h) k)) T
  have hY : V.map FormalExtension.centre Y = 0 := by
    dsimp only [Y]
    rw [map_sub, V.comp, hF, U.fullPoint_centre, V.comp,
      show FormalExtension.centre.comp (Algebra.ofId k (MvPowerSeries (Fin h) k)) =
        AlgHom.id k k from AlgHom.ext fun x => constantCoeff_C (σ := Fin h) x, V.identity, sub_self]
  obtain ⟨p, hp⟩ := presents_of_zero (s := s) e hY
  have hZ : V.map (substAlgHom (hasSubst_of_constantCoeff_zero ht)) Y = V.map f s.val := by
    let a := substAlgHom (R := k) (hasSubst_of_constantCoeff_zero ht)
    have ha : a.comp (Algebra.ofId k (MvPowerSeries (Fin h) k)) = Algebra.ofId k b.Series :=
      AlgHom.ext a.commutes
    dsimp only [Y]
    rw [map_sub, V.comp, hFg, V.comp, ha]
    dsimp only [g]
    rw [← V.comp, U.fullPoint_pullback P, V.comp, Fractions.lift_comp,
      translate_at, add_sub_cancel_left]
  refine ⟨R.chartLog z p, fun j => ?_⟩
  simp_rw [P.atOrigin]
  exact R.chartLog_section z p hf hp ht hZ j

end
end SectionConjecture.LogBound.TorusCharts
