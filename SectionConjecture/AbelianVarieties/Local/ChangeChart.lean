import SectionConjecture.AbelianVarieties.Local.Pair
import SectionConjecture.AbelianVarieties.MordellWeil

/-!
# Changing the origin chart of the logarithm

On a principal open at the origin, a coordinate of the second chart
minus its value at zero is a fraction in the first chart. Its numerator
vanishes at zero, so only the value of the denominator at zero enters
the logarithm. This compares the simultaneous maps in §§5–6 for each
fixed element of the Mordell–Weil tensor product.
-/

open Filter Topology SAV

namespace SectionConjecture.AV.OriginChart

variable {K : Type} [Field K] {A : AbVar K} {C D : OriginChart A}

/-- In the factorial limit defining the logarithm, each coordinate in `D`
is a fixed nonzero multiple of a coordinate in `C`, uniformly in the point. -/
theorem exists_log_coordinate (C D : OriginChart A) (L : Type) [NormedField L] [Algebra K L]
    (t : D.R) :
    ∃ (a : C.R) (d : L), d ≠ 0 ∧ ∀ {P : A.Point L} {z : C.R → L} {w : D.R → L},
      C.HasLog P z → D.HasLog P w → z a = w t * d := by
  have h0 := congrArg Additive.toMul (C.point_atZero (L := L))
  obtain ⟨c⟩ := Local.readout D C.inclusion (C.atZero L) h0
  obtain ⟨s, m, hs⟩ := c.repr t
  let a := s - algebraMap K C.R (D.origin t) * c.den ^ m
  have ha (x : C.R →ₐ[K] L) (hx : x c.den ≠ 0) :
      x a = (c.get x t - D.atZero L t) * x c.den ^ m := by
    rw [sub_mul, (eq_div_iff (pow_ne_zero m hx)).mp (hs x hx)]
    simp only [a, map_sub, map_mul, map_pow, AlgHom.commutes]
    rfl
  have ha0 : C.atZero L a = 0 := by
    rw [ha _ c.nonzero, c.at_center h0, sub_self, zero_mul]
  refine ⟨a, C.atZero L c.den ^ m, pow_ne_zero m c.nonzero, ?_⟩
  rintro P z w ⟨u, hu, hz⟩ ⟨v, hv, hw⟩
  refine tendsto_nhds_unique_of_eventuallyEq (hz a).2
    ((hw t).2.mul ((hz c.den).1.pow m)) ?_
  filter_upwards [hu, hv, (hz c.den).1.eventually (eventually_ne_nhds c.nonzero)]
    with n hun hvn hn
  have he : c.get (u n) = v n := by
    apply D.toChart.point_injective
    exact (congrArg Additive.ofMul (c.point _ hn)).trans (hun.trans hvn.symm)
  rw [ha _ hn, he, ha0, sub_zero, div_mul_eq_mul_div]

variable {ι : Type} {L : ι → Type} [∀ i, NormedField (L i)] [∀ i, Algebra K (L i)]
  (u : ∀ i, C.Logarithm (L i)) (v : ∀ i, D.Logarithm (L i))
  (p : ℕ) [Fact p.Prime] [∀ i, Algebra ℚ_[p] (L i)]

private theorem extend_logTuple_eq_of_chart (x : MordellWeil A p) (y : ∀ i, A.Point (L i))
    (h : MordellWeil.extend p (logTuple u) x = fun i => (u i).log (y i)) :
    MordellWeil.extend p (logTuple v) x = fun i => (v i).log (y i) := by
  funext i t
  obtain ⟨a, d, hd, he⟩ := exists_log_coordinate C D (L i) t
  have hcoord (P : A.Point (L i)) : (u i).log P a = (v i).log P t * d :=
    he ((u i).spec P) ((v i).spec P)
  have hlin (m : MordellWeil A p) :
      MordellWeil.extend p (logTuple u) m i a = MordellWeil.extend p (logTuple v) m i t * d := by
    induction m using TensorProduct.inductionOn with
    | tmul r P =>
      simp only [MordellWeil.extend_tmul, Pi.smul_apply, smul_mul_assoc]
      exact congrArg (r • ·) (hcoord (A.map (Algebra.ofId K (L i)) P))
    | add m n hm hn =>
      simp only [map_add, Pi.add_apply, hm, hn, add_mul]
  apply mul_right_cancel₀ hd
  rw [← hlin, h]
  exact hcoord (y i)

/-- The simultaneous logarithm test (6.1), `eq:mv`, is independent of the
origin chart. The same Mordell–Weil tensor witnesses both tests. -/
theorem passes_iff_of_chart (y : ∀ i, A.Point (L i)) :
    passes u p y ↔ passes v p y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, extend_logTuple_eq_of_chart u v p x y hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, extend_logTuple_eq_of_chart v u p x y hx⟩

/-- Changing the origin chart preserves the dimension used in the defect of §5. -/
theorem finrank_logSpace_eq :
    Module.finrank ℚ_[p] (logSpace u p) = Module.finrank ℚ_[p] (logSpace v p) := by
  have hk : LinearMap.ker (MordellWeil.extend p (logTuple u)) =
      LinearMap.ker (MordellWeil.extend p (logTuple v)) := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · simpa only [map_zero, Pi.zero_def] using
        extend_logTuple_eq_of_chart u v p x (fun _ => 0)
    · simpa only [map_zero, Pi.zero_def] using
        extend_logTuple_eq_of_chart v u p x (fun _ => 0)
  unfold logSpace
  rw [← (MordellWeil.extend p (logTuple u)).quotKerEquivRange.finrank_eq,
    ← (MordellWeil.extend p (logTuple v)).quotKerEquivRange.finrank_eq, hk]

end SectionConjecture.AV.OriginChart
