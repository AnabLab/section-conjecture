import SectionConjecture.Foundations.LogTransport

/-!
# Logarithms along homomorphisms of abelian varieties

A homomorphism `h : A → A'` of abelian varieties carries logarithms to logarithms, and in
origin charts each coordinate of the image logarithm is a fixed nonzero multiple of a
coordinate of the original one. This is the functoriality of the simultaneous logarithm
behind the isogeny invariance of `δ_p` (§5, splitglobal.tex l.58–64) and the comparison
`δ_p(Res_{K/ℚ} F) = δ_p(F/K)` (`eq:big`). It extends `HasLog.exists_of_chart` and
`exists_log_coordinate`, which are the case `h = 𝟙`.
-/

open CategoryTheory Filter Topology SAV
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A A' : AbVar k} (h : A.sch ⟶ A'.sch) [IsMonHom h]

/-- The map on points induced by a homomorphism of abelian varieties. -/
def homPoint (L : Type) [CommRing L] [Algebra k L] : A.Point L →+ A'.Point L where
  toFun y := Additive.ofMul (Additive.toMul y ≫ h)
  map_zero' := MonObj.one_comp h
  map_add' _ _ := MonObj.mul_comp _ _ h

theorem homPoint_map {L M : Type} [CommRing L] [Algebra k L] [CommRing M] [Algebra k M]
    (e : L →ₐ[k] M) (y : A.Point L) :
    homPoint h M (A.map e y) = A'.map e (homPoint h L y) := by
  change Additive.ofMul ((specMap e ≫ Additive.toMul y) ≫ h) =
    Additive.ofMul (specMap e ≫ Additive.toMul y ≫ h)
  rw [Category.assoc]

namespace OriginChart

variable {L : Type} [NormedField L] [Algebra k L] (C : OriginChart A) (D : OriginChart A')

/-- A readout of the chart `D` on the image of the origin of `C`. -/
theorem exists_readout :
    ∃ c : Local.Readout D (C.inclusion ≫ h) (C.atZero L),
      (∀ x, x c.den ≠ 0 → D.toChart.point (c.get x) = homPoint h L (C.toChart.point x)) ∧
        c.get (C.atZero L) = D.atZero L := by
  have hpt (c : Local.Readout D (C.inclusion ≫ h) (C.atZero L)) (x : C.R →ₐ[k] L)
      (hx : x c.den ≠ 0) : D.toChart.point (c.get x) = homPoint h L (C.toChart.point x) := by
    apply Additive.toMul.injective
    rw [c.point x hx]
    change _ = (specMap x ≫ C.inclusion) ≫ h
    rw [Category.assoc]
  have h0 : specMap (C.atZero L) ≫ C.inclusion ≫ h = Additive.toMul (0 : A'.Point L) := by
    have := congrArg (homPoint h L) (C.point_atZero (L := L))
    rw [map_zero] at this
    rw [← Category.assoc]
    exact congrArg Additive.toMul this
  obtain ⟨c⟩ := Local.readout D (C.inclusion ≫ h) (C.atZero L) h0
  refine ⟨c, hpt c, D.toChart.point_injective ?_⟩
  rw [hpt c _ c.nonzero, C.point_atZero, map_zero, D.point_atZero]

/-- Each coordinate of a logarithm in `D` of an image point is a fixed nonzero multiple of a
coordinate of the logarithm in `C` (§5, `δ_p`; `eq:big`). -/
theorem exists_log_coordinate_of_hom (t : D.R) :
    ∃ (a : C.R) (d : L), d ≠ 0 ∧ ∀ {P : A.Point L} {z : C.R → L} {w : D.R → L},
      C.HasLog P z → D.HasLog (homPoint h L P) w → z a = w t * d := by
  obtain ⟨c, hpt, hget⟩ := exists_readout h (L := L) C D
  obtain ⟨s, m, hs⟩ := c.repr t
  let a := s - algebraMap k C.R (D.origin t) * c.den ^ m
  have ha (x : C.R →ₐ[k] L) (hx : x c.den ≠ 0) :
      x a = (c.get x t - D.atZero L t) * x c.den ^ m := by
    rw [sub_mul, (eq_div_iff (pow_ne_zero m hx)).mp (hs x hx)]
    simp only [a, map_sub, map_mul, map_pow, AlgHom.commutes]
    rfl
  have ha0 : C.atZero L a = 0 := by
    rw [ha _ c.nonzero, hget, sub_self, zero_mul]
  refine ⟨a, C.atZero L c.den ^ m, pow_ne_zero m c.nonzero, ?_⟩
  rintro P z w ⟨u, hu, hz⟩ ⟨v, hv, hw⟩
  refine tendsto_nhds_unique_of_eventuallyEq (hz a).2
    ((hw t).2.mul ((hz c.den).1.pow m)) ?_
  filter_upwards [hu, hv, (hz c.den).1.eventually (eventually_ne_nhds c.nonzero)]
    with n hun hvn hn
  have he : c.get (u n) = v n := by
    apply D.toChart.point_injective
    rw [hpt _ hn, hun, map_nsmul, hvn]
  rw [ha _ hn, he, ha0, sub_zero, div_mul_eq_mul_div]

/-- A homomorphism carries a logarithm in one origin chart to a logarithm in any origin chart
of the target (§5, `δ_p`; `eq:big`). -/
theorem HasLog.exists_of_hom {C : OriginChart A} {y : A.Point L} {z : C.R → L}
    (hy : C.HasLog y z) (D : OriginChart A') : ∃ w, D.HasLog (homPoint h L y) w := by
  obtain ⟨u, hu, hz⟩ := hy
  obtain ⟨c, hpt, hget⟩ := exists_readout h (L := L) C D
  have hden : ∀ᶠ n in atTop, u n c.den ≠ 0 :=
    (hz c.den).1.eventually (eventually_ne_nhds c.nonzero)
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
    rw [hpt _ hn, hun, map_nsmul]
  · rw [← hget]
    exact c.tendsto (fun r => (hz r).1) t

end OriginChart

end

end SectionConjecture.AV
