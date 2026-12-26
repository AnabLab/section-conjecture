import SectionConjecture.LogBound.FormalExtension.Blocks
import SectionConjecture.LogBound.RegularForms.Germs
import SectionConjecture.LogBound.TorusCharts.Translated

/-!
# Regular coordinates of a point specializing to zero

Trperiod 950–969. Split the translated point over a principal open
of the original chart before expanding it. This makes all the base
functions and the vertical coordinates regular germs in the same
expansion, including the functions outside the chosen parameter list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Vertical Vertical.Family Division InverseChart FormalExtension MvPowerSeries

variable {k E J : Type} [Field k] [CommRing E] [Algebra k E]
  {G : AbVar k} {O : OriginChart G} {n r : ℕ} {V : Family G n}
  {χ : E →ₐ[k] k} {Z : V.B E} {F : E →ₐ[k] MvPowerSeries J k}

/-- The projection lands in the origin chart on a neighbourhood of χ.
Exactness over that same localization gives the vertical coordinates. -/
theorem split_on_open (s : V.Normalized O) (hZ : V.map χ Z = 0) :
    ∃ d : E, χ d ≠ 0 ∧
      ∃ (x : O.R →ₐ[k] Localization.Away d) (v : Fin n → Localization.Away d),
        split s x v = V.map (IsScalarTower.toAlgHom k E (Localization.Away d)) Z := by
  obtain ⟨d, hd, x, hx⟩ := in_chart (V.π _ Z) χ O.origin (by
    rw [← V.project, hZ, map_zero, O.point_origin])
  let i := IsScalarTower.toAlgHom k E (Localization.Away d)
  obtain ⟨v, hv⟩ := (V.kernel (V.map i Z - V.map x s.val)).mp
    (by rw [map_sub, V.project, V.project, s.proj, hx, sub_self])
  exact ⟨d, hd, x, v, by rw [split, hv, add_sub_cancel]⟩

/-- Every function on this principal open expands to a regular germ. -/
theorem lift_mem_germs {d : E} (hd : χ d ≠ 0) (hu : IsUnit (F d))
    (a : Localization.Away d) : Fractions.lift d F hu a ∈ RegularForms.germs χ F := by
  obtain ⟨m, c, hc⟩ := IsLocalization.Away.surj d a
  refine ⟨⟨c, d ^ m, by rw [map_pow]; exact pow_ne_zero m hd⟩, ?_⟩
  have he := congrArg (Fractions.lift d F hu) hc
  rw [map_mul, map_pow, Fractions.lift_apply, Fractions.lift_apply, mul_comm] at he
  change F (d ^ m) * Fractions.lift d F hu a = F c
  rwa [map_pow]

/-- The entire expansion of the base chart is regular. This also covers
numerators and denominators of the logarithmic differentials. -/
theorem split_germs (s : V.Normalized O) (hF : centre.comp F = χ) (hZ : V.map χ Z = 0) :
    ∃ (x : O.R →ₐ[k] MvPowerSeries J k) (v : Fin n → MvPowerSeries J k),
      (∀ a, constantCoeff (x a) = O.origin a) ∧ (∀ j, constantCoeff (v j) = 0) ∧
      (∀ a, x a ∈ RegularForms.germs χ F) ∧ (∀ j, v j ∈ RegularForms.germs χ F) ∧
      split s x v = V.map F Z := by
  obtain ⟨d, hd, x, v, h⟩ := split_on_open s hZ
  have hu : IsUnit (F d) := by
    have hc : constantCoeff (F d) = χ d := DFunLike.congr_fun hF d
    rwa [isUnit_iff_constantCoeff, hc, isUnit_iff_ne_zero]
  let a := Fractions.lift d F hu
  have hs : split s (a.comp x) (a ∘ v) = V.map F Z := by
    rw [← map_split, h, V.comp, Fractions.lift_comp]
  have hz : V.map centre (split s (a.comp x) (a ∘ v)) = 0 := by
    rw [hs, V.comp, hF, hZ]
  rw [map_split, ← split_zero s] at hz
  obtain ⟨hx, hv⟩ := split_inj s hz
  exact ⟨a.comp x, a ∘ v, DFunLike.congr_fun hx, congrFun hv,
    fun t => lift_mem_germs hd hu (x t), fun j => lift_mem_germs hd hu (v j), hs⟩

variable {σ : Type} {u : σ → O.R} {b : Parameters O.origin u} {s : V.Normalized O}

/-- The coordinates in the given order present the expanded point and
are all regular germs of the original chart. -/
theorem presents_germs (e : b.J ⊕ Fin n ≃ Fin r) (hF : centre.comp F = χ)
    (hZ : V.map χ Z = 0) :
    ∃ p, Presents s e p (V.map F Z) ∧ ∀ i, p i ∈ RegularForms.germs χ F := by
  obtain ⟨x, v, hx, hv, hx', hv', hs⟩ := split_germs s hF hZ
  refine ⟨pack e (x ∘ b.coord) v, ?_, fun i => ?_⟩
  · rw [← hs]
    exact .of_split hx hv
  · obtain ⟨i | j, rfl⟩ := e.surjective i
    · rw [pack_base]
      exact hx' _
    · rw [pack_vector]
      exact hv' _

end
end SectionConjecture.LogBound.TorusCharts
