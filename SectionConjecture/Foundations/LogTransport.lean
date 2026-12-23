import SectionConjecture.AbelianVarieties.Local.ChangeChart

/-!
# Transport of local logarithms

Two transport steps for the logarithms of §§5–7, used to compare the defect `δ_p(B/ℚ)` of
§5 (splitglobal.tex l.58–64) with the rank condition in Proposition 7.4 (`prop:omit`).

* `HasLog.map`: a continuous homomorphism of coefficient fields carries a logarithm to a
  logarithm. This passes from `ℚ_p` to `ℚ̄_p` and to `ℂ_p`.
* `HasLog.exists_of_chart`: if a point has a logarithm in one origin chart, it has one in
  every origin chart. No completeness of the coefficient field is needed: on a principal open
  at the origin each coordinate of the second chart is a fraction in the first one.
-/

open Filter Topology SAV

namespace SectionConjecture.AV.OriginChart

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

section Map

variable {L M : Type} [Field L] [Algebra k L] [Field M] [Algebra k M]

theorem atZero_comp (C : OriginChart G) (e : L →ₐ[k] M) :
    e.comp (C.atZero L) = C.atZero M := by
  ext a
  simp [atZero]

variable [TopologicalSpace L] [TopologicalSpace M]

/-- A continuous homomorphism of coefficient fields carries logarithms to logarithms
(§5, `δ_p`; Prop 7.4, `prop:omit`). -/
theorem HasLog.map {C : OriginChart G} {y : G.Point L} {z : C.R → L} (h : C.HasLog y z)
    (e : L →ₐ[k] M) (he : Continuous e) : C.HasLog (G.map e y) (e ∘ z) := by
  obtain ⟨u, hu, hz⟩ := h
  have h0 (a : C.R) : e (C.atZero L a) = C.atZero M a := by
    rw [← atZero_comp C e]
    rfl
  refine ⟨fun n => e.comp (u n), ?_, fun a => ⟨?_, ?_⟩⟩
  · filter_upwards [hu] with n hn
    rw [← Chart.map_point, hn, map_nsmul]
  · have := (he.tendsto _).comp (hz a).1
    rw [h0] at this
    exact this
  · have := (he.tendsto _).comp (hz a).2
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, AlgHom.comp_apply, map_div₀, map_sub, map_natCast, h0]

end Map

section Chart

variable {L : Type} [NormedField L] [Algebra k L]

/-- A logarithm in one origin chart gives a logarithm in every other origin chart
(§5, `δ_p`; Prop 7.4, `prop:omit`). -/
theorem HasLog.exists_of_chart {C : OriginChart G} {y : G.Point L} {z : C.R → L}
    (h : C.HasLog y z) (D : OriginChart G) : ∃ w, D.HasLog y w := by
  obtain ⟨u, hu, hz⟩ := h
  have h0 := congrArg Additive.toMul (C.point_atZero (L := L))
  obtain ⟨c⟩ := Local.readout D C.inclusion (C.atZero L) h0
  have hden : ∀ᶠ n in atTop, u n c.den ≠ 0 :=
    (hz c.den).1.eventually (eventually_ne_nhds c.nonzero)
  have hget : c.get (C.atZero L) = D.atZero L := by
    apply D.toChart.point_injective
    rw [D.point_atZero]
    exact (congrArg Additive.ofMul (c.point _ c.nonzero)).trans C.point_atZero
  have hlim (t : D.R) : ∃ b : L, Tendsto
      (fun n => (c.get (u n) t - D.atZero L t) / (n.factorial : L)) atTop (𝓝 b) := by
    obtain ⟨s, m, hs⟩ := c.repr t
    let a := s - algebraMap k C.R (D.origin t) * c.den ^ m
    have ha (x : C.R →ₐ[k] L) (hx : x c.den ≠ 0) :
        x a = (c.get x t - D.atZero L t) * x c.den ^ m := by
      rw [sub_mul, (eq_div_iff (pow_ne_zero m hx)).mp (hs x hx)]
      simp only [a, map_sub, map_mul, map_pow, AlgHom.commutes]
      rfl
    have ha0 : C.atZero L a = 0 := by
      rw [ha _ c.nonzero, hget, sub_self, zero_mul]
    refine ⟨z a / C.atZero L c.den ^ m,
      ((hz a).2.div ((hz c.den).1.pow m) (pow_ne_zero m c.nonzero)).congr' ?_⟩
    filter_upwards [hden] with n hn
    change (u n a - C.atZero L a) / _ / u n c.den ^ m = _
    rw [ha _ hn, ha0, sub_zero, mul_div_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero m hn)]
  choose w hw using hlim
  refine ⟨w, fun n => c.get (u n), ?_, fun t => ⟨?_, hw t⟩⟩
  · filter_upwards [hu, hden] with n hun hn
    exact (congrArg Additive.ofMul (c.point _ hn)).trans hun
  · rw [← hget]
    exact c.tendsto (fun r => (hz r).1) t

end Chart

end

end SectionConjecture.AV.OriginChart
