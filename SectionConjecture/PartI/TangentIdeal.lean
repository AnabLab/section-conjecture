import SectionConjecture.AbelianVarieties.Logarithm
import SectionConjecture.AbelianVarieties.Locus
import SectionConjecture.AbelianVarieties.Cosets

/-!
# Logarithms of points of an abelian subvariety

In Proposition 7.4 (`prop:omit`) the tuple `P` lies in the connected cyclic
closure `H`, and the draft uses `log P ∈ Lie H` at every prime. Here is the
chart form of this fact. A function on an origin chart that vanishes on `H`
has zero logarithm coordinate, because the multiples `n! • P` stay in `H`.
-/

open SAV Filter Topology PrimeSpectrum

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}
variable {L : Type} [Field L] [Algebra k L]

namespace Chart

/-- The functions on a chart that vanish on a set of the group. -/
def vanishing (C : Chart G) (Z : Set G.sch.left) : Ideal C.R :=
  vanishingIdeal (C.inclusion.left ⁻¹' Z)

theorem apply_eq_zero_of_mem_vanishing {C : Chart G} {Z : Set G.sch.left}
    (f : C.R →ₐ[k] L) (hf : image (C.point f) ∈ Z) {a : C.R} (ha : a ∈ C.vanishing Z) :
    f a = 0 := by
  rw [point_image] at hf
  exact (mem_vanishingIdeal _ _).1 ha (support f) hf

end Chart

namespace OriginChart

variable [TopologicalSpace L] [T2Space L]

/-- If the origin and eventually all factorial multiples of `y` lie in `Z`, then
the logarithm of `y` kills every chart function vanishing on `Z`. -/
theorem HasLog.eq_zero_of_mem_vanishing {O : OriginChart G} {y : G.Point L} {z : O.R → L}
    (h : O.HasLog y z) {Z : Set G.sch.left} (h0 : image (0 : G.Point k) ∈ Z)
    (hy : ∀ᶠ n : ℕ in atTop, image (n.factorial • y) ∈ Z) {a : O.R}
    (ha : a ∈ O.toChart.vanishing Z) : z a = 0 := by
  obtain ⟨u, hu, hz⟩ := h
  have horig : O.origin a = 0 :=
    Chart.apply_eq_zero_of_mem_vanishing O.origin (by rw [O.point_origin]; exact h0) ha
  have hzero : O.atZero L a = 0 := by
    simp [atZero, horig]
  have hev : (fun n => (u n a - O.atZero L a) / (n.factorial : L)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hu, hy] with n hn hn'
    rw [Chart.apply_eq_zero_of_mem_vanishing (u n) (by rw [hn]; exact hn') ha, hzero,
      sub_zero, zero_div]
  exact tendsto_nhds_unique (hz a).2 (tendsto_const_nhds.congr' hev.symm)

/-- Proposition 7.4: for an algebraic point `P` of an abelian subvariety `A`,
the logarithm of its image over `L` kills every chart function vanishing on `A`. -/
theorem HasLog.eq_zero_of_mem_subvariety {O : OriginChart G} {A : Subvariety G}
    {P : G.Point k} (hP : P ∈ A.points) {z : O.R → L}
    (h : O.HasLog (G.map (Algebra.ofId k L) P) z) {a : O.R}
    (ha : a ∈ O.toChart.vanishing A.carrier) : z a = 0 := by
  refine HasLog.eq_zero_of_mem_vanishing h A.zero (Eventually.of_forall fun n => ?_) ha
  rw [← map_nsmul, image_map]
  exact A.points.nsmul_mem hP _

end OriginChart

end

end SectionConjecture.AV
