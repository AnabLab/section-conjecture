import SectionConjecture.LogBound.Extension.Differential

/-!
# Reading logarithms of algebraic families of multiples

An R-valued point together with maps from R producing the factorial
multiples in the local field is enough to read both logarithms. At
the limiting map the point must be the identity. Only a principal
neighborhood of the limiting map is needed.
-/

open Filter Topology SAV

namespace SectionConjecture.LogBound.Vertical.Along

open AV AV.Local Family

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {S : Submodule k L} {R : Type} [CommRing R] [Algebra k R]
  {u : ℕ → R →ₐ[k] L} {o : R →ₐ[k] L}
  {G : AbVar k} {n : ℕ} {V : Family G n} {O : OriginChart G}

/-- Reading the horizontal logarithm in a fixed linear span. -/
theorem base (h : Along S u o) (O : OriginChart G) (X : G.Point R) (Y : G.Point L)
    (ho : G.map o X = 0) (hm : ∀ᶠ j in atTop, G.map (u j) X = j.factorial • Y) :
    ∃ z, O.HasLog Y z ∧ ∀ a, z a ∈ S := by
  obtain ⟨d, hd, g, hg⟩ := factor O X o ho
  let i := IsScalarTower.toAlgHom k R (Localization.Away d)
  obtain ⟨v, hv, he⟩ := h.localize d hd
  have hp (x : Localization.Away d →ₐ[k] L) :
      O.toChart.point (x.comp g) = G.map (x.comp i) X := by
    change G.map (x.comp g) (chartPoint O) = _
    rw [G.map_comp, hg, G.map_comp]
  have hi : (away o d hd).comp i = o := AlgHom.ext fun r => away_apply _ _ hd r
  have h0 : (away o d hd).comp g = O.atZero L := by
    apply O.toChart.point_injective
    rw [hp, hi, ho, O.point_atZero]
  have ht (a : O.R) : First S (fun j => (v j).comp g a) (O.atZero L a) := by
    rw [← h0]
    exact hv (g a)
  choose z hz hl using fun a => (ht a).slope
  refine ⟨z, ⟨fun j => (v j).comp g, ?_, fun a => ⟨(ht a).value, hl a⟩⟩, hz⟩
  filter_upwards [he, hm] with j hj hmj
  change (v j).comp i = u j at hj
  rw [hp, hj, hmj]

/-- Reading the vertical logarithm. Express the vertical difference
in the kernel at the generic point first, so its entries belong to
the localized coordinate ring. -/
theorem vertical (h : Along S u o) (s : V.Normalized O)
    (X : V.B R) (Y : V.B L) (ho : V.map o X = 0)
    (hm : ∀ᶠ j in atTop, V.map (u j) X = j.factorial • Y) :
    ∃ w : Fin n → L, (∀ a, HasLimit (fun Q => s.values Q a) Y (w a)) ∧ ∀ a, w a ∈ S := by
  obtain ⟨d, hd, g, hg⟩ := factor O (V.π R X) o (by rw [← V.project, ho, map_zero])
  let i := IsScalarTower.toAlgHom k R (Localization.Away d)
  obtain ⟨v, hv, he⟩ := h.localize d hd
  have hk : V.π _ (V.map i X - V.map g s.val) = 0 := by
    rw [map_sub, V.project, V.project, s.proj]
    exact sub_eq_zero.mpr hg.symm
  obtain ⟨w, hw⟩ := (V.kernel _).mp hk
  have hp (x : Localization.Away d →ₐ[k] L) :
      s.values (V.map (x.comp i) X) = x ∘ w := by
    have hr : V.map (x.comp i) X = V.map (x.comp g) s.val + V.ι L (x ∘ w) := by
      rw [← V.comp, ← V.comp, ← V.vector, ← map_add, hw, add_sub_cancel]
    rw [hr, s.read]
  have hi : (away o d hd).comp i = o := AlgHom.ext fun r => away_apply _ _ hd r
  have h0 := hp (away o d hd)
  rw [hi, ho, s.values_zero] at h0
  have ht (a : Fin n) : First S (fun j => s.values (j.factorial • Y) a) 0 := by
    have hf := hv (w a)
    rw [show away o d hd (w a) = 0 from congrFun h0.symm a] at hf
    apply hf.congr
    filter_upwards [he, hm] with j hj hmj
    change (v j).comp i = u j at hj
    have hr := hp (v j)
    rw [hj, hmj] at hr
    exact congrFun hr.symm a
  choose z hz hl using fun a => (ht a).slope
  refine ⟨z, fun a => ?_, hz⟩
  unfold HasLimit divided
  simpa only [sub_zero] using hl a

end
end SectionConjecture.LogBound.Vertical.Along
