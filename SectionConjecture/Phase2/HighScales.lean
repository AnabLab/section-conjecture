import SectionConjecture.Phase2.HeightQuotient
import SectionConjecture.Phase2.GenericSequence
import SectionConjecture.AbelianVarieties.Represented

/-!
# Height scales on a single abelian variety

In §2 of *The Abelian Zilber–Pink Conjecture* (24 September 2026), compose
the isogeny to the product with an isogeny back. The scaled coordinate
projections become integral endomorphisms summing to multiplication by
a positive integer. Work with their images inside the original variety.
The scale here is the square root of the scale in the paper, rounded up.
-/

open CategoryTheory Limits AlgebraicGeometry SAV Filter OAI.NumberTheory.Transcendence
open scoped Topology

noncomputable section

namespace SectionConjecture.Phase2

open AV

variable {k : Type} [Field k] {G : AbVar k}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Comparison with an ample Weil height. On points the square of the norm of
an additive map is homogeneous of degree two. Thus the additive errors in
this comparison disappear on taking the canonical height limit (§2,
real homomorphism calculus). -/
def IsHeightNorm [CharZero k] (h : G.Point k →+ V) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (L : G.sch.left.Line) (s : σ → G.sch.left.Raw)
    (hs : L.Generates s), IsImmersion (prod.lift G.sch.hom hs.hom) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x : G.Point k,
      ‖h x‖ ^ 2 ≤ c * (1 + weilHeight s x) ∧ weilHeight s x ≤ c * (1 + ‖h x‖ ^ 2)

/-- The all-high alternative of §2, `lemma:height-decomposition`. The summands
are projections up to a common denominator. The upper and lower bounds on a
fixed endomorphism are allowed to depend on that endomorphism. -/
structure HighScales (x : ℕ → G.Point k) (h : G.Point k →+ V) where
  s : ℕ
  nonempty : 0 < s
  e : Fin s → (G.Point k →+ G.Point k)
  represented : ∀ l, Represented (e l)
  ne : ∀ l, e l ≠ 0
  m : ℕ
  pos : 0 < m
  sum : ∑ l, e l = m • AddMonoidHom.id _
  square : ∀ l, (e l).comp (e l) = m • e l
  disjoint : ∀ j l, j ≠ l → (e j).comp (e l) = 0
  R : ℕ → Fin s → ℕ
  one : ∀ i l, 0 < R i l
  grows : ∀ l, Tendsto (fun i => R i l) atTop atTop
  separated : ∀ j l, j < l → Tendsto (fun i => (R i j : ℝ) / R i l) atTop (𝓝 0)
  bounded : ∀ g : G.Point k →+ G.Point k, Represented g →
    ∃ C : ℝ, ∀ i l, ‖(R i l : ℝ)⁻¹ • h (g (e l (x i)))‖ ≤ C
  lower : ∀ (l) (g : G.Point k →+ G.Point k), Represented g → g.comp (e l) ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l : ℝ)⁻¹ • h (g (e l (x i)))‖

/-- Clear the denominators of the normalized height vector in
`eq:initial-limit-projector` by one integral endomorphism. -/
theorem clear_scale_denominators {ι : Type*} [Fintype ι]
    (R : ι → ℕ) (hR : ∀ l, 0 < R l) (e : ι → G.Point k →+ G.Point k)
    (h : G.Point k →+ V) (x : G.Point k) (g : G.Point k →+ G.Point k) :
    (∑ l, (R l : ℝ)⁻¹ • h (g (e l x))) =
      ((∏ l, R l : ℕ) : ℝ)⁻¹ • h (g ((∑ l, ((∏ j, R j) / R l) • e l) x)) := by
  let D := ∏ l, R l
  change _ = (D : ℝ)⁻¹ • h (g ((∑ l, (D / R l) • e l) x))
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, map_sum, map_nsmul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hd : R l ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
  have he : ((D / R l : ℕ) : ℝ) * (R l : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have ha : (R l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hR l).ne'
  have hb : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun l _ ↦ hR l).ne'
  field_simp
  nlinarith [he]

namespace HighScales

variable {x : ℕ → G.Point k} {h : G.Point k →+ V} (S : HighScales x h)

/-- The initial normalized vector of §2, `eq:initial-limit-projector`,
after applying an integral endomorphism. -/
def normalized (i : ℕ) (g : G.Point k →+ G.Point k) : V :=
  ∑ l, (S.R i l : ℝ)⁻¹ • h (g (S.e l (x i)))

/-- A common denominator for the rational diagonal rescaling. -/
def denom (i : ℕ) : ℕ := ∏ l, S.R i l

/-- Clear denominators in the rescaling. -/
def scale (i : ℕ) : G.Point k →+ G.Point k :=
  ∑ l, (S.denom i / S.R i l) • S.e l

theorem represented_scale (i : ℕ) : Represented (S.scale i) :=
  Represented.sum _ fun l _ => (S.represented l).nsmul _

theorem denom_pos (i : ℕ) : 0 < S.denom i :=
  Finset.prod_pos fun l _ => S.one i l

/-- Clearing denominators commutes with the action of every endomorphism
on the normalized point. -/
theorem normalized_eq (i : ℕ) (g : G.Point k →+ G.Point k) :
    S.normalized i g = (S.denom i : ℝ)⁻¹ • h (g (S.scale i (x i))) :=
  clear_scale_denominators (S.R i) (S.one i) S.e h (x i) g

/-- The projections and all height-scale estimates persist along a subsequence
in §2, `lemma:height-decomposition`. -/
def comp (a : ℕ → ℕ) (ha : StrictMono a) : HighScales (x ∘ a) h where
  s := S.s
  nonempty := S.nonempty
  e := S.e
  represented := S.represented
  ne := S.ne
  m := S.m
  pos := S.pos
  sum := S.sum
  square := S.square
  disjoint := S.disjoint
  R := S.R ∘ a
  one i l := S.one (a i) l
  grows l := (S.grows l).comp ha.tendsto_atTop
  separated j l hjl := (S.separated j l hjl).comp ha.tendsto_atTop
  bounded g hg := by
    obtain ⟨C, hC⟩ := S.bounded g hg
    exact ⟨C, fun i l ↦ hC (a i) l⟩
  lower l g hg hne := by
    obtain ⟨c, hc, hlow⟩ := S.lower l g hg hne
    exact ⟨c, hc, ha.tendsto_atTop.eventually hlow⟩

/-- Normalization commutes with passage to the subsequence. -/
@[simp] theorem normalized_comp (a : ℕ → ℕ) (ha : StrictMono a) (i : ℕ)
    (g : G.Point k →+ G.Point k) :
    (S.comp a ha).normalized i g = S.normalized (a i) g := rfl

/-- A slower coordinate is negligible at the faster scale after applying any
fixed represented endomorphism, as in §2, `prop:sequence-implies-nondensity`. -/
theorem tendsto_slower_component {j l : Fin S.s} (hj : j < l)
    (g : G.Point k →+ G.Point k) (hg : Represented g) :
    Tendsto (fun i ↦ (S.R i l : ℝ)⁻¹ • h (g (S.e j (x i)))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := S.bounded g hg
  have hn (i : ℕ) : ‖(S.R i l : ℝ)⁻¹ • h (g (S.e j (x i)))‖ ≤
      ((S.R i j : ℝ) / S.R i l) * C := by
    have hj0 : (S.R i j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (S.one i j).ne'
    have hratio : 0 ≤ (S.R i j : ℝ) / S.R i l := by positivity
    have he : (S.R i l : ℝ)⁻¹ = ((S.R i j : ℝ) / S.R i l) * (S.R i j : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hj0, one_mul]
    calc
      _ = ((S.R i j : ℝ) / S.R i l) * ‖(S.R i j : ℝ)⁻¹ • h (g (S.e j (x i)))‖ := by
        rw [he, ← smul_smul, norm_smul, Real.norm_of_nonneg hratio]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC i j) hratio
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hn ?_)
  simpa only [zero_mul] using (S.separated j l hj).mul_const C

/-- The sum of the copied slower coordinates tends to zero at the last scale.
Each coordinate may be postcomposed by its own fixed represented endomorphism. -/
theorem tendsto_sum_slower (l : Fin S.s) (g : Fin S.s → G.Point k →+ G.Point k)
    (hg : ∀ j, j < l → Represented (g j)) :
    Tendsto (fun i ↦ ∑ j ∈ Finset.Iio l, (S.R i l : ℝ)⁻¹ • h (g j (S.e j (x i))))
      atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (Finset.Iio l) fun j hj ↦
      S.tendsto_slower_component (Finset.mem_Iio.mp hj) (g j) (hg j (Finset.mem_Iio.mp hj)))

/-- The total contribution of slower coordinates in the enlarged product
of §2, `prop:sequence-implies-nondensity`, tends to zero. -/
theorem tendsto_sum_sum_slower (g : Fin S.s → Fin S.s → G.Point k →+ G.Point k)
    (hg : ∀ l j, j < l → Represented (g l j)) :
    Tendsto (fun i ↦ ∑ l, ∑ j ∈ Finset.Iio l, (S.R i l : ℝ)⁻¹ • h (g l j (S.e j (x i))))
      atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun l _ ↦ S.tendsto_sum_slower l (g l) (hg l))

/-- The last component gives a positive eventual lower bound for each prefix
at its last scale, as in §2, `eq:sequence-nondegenerate`. -/
theorem lower_prefix (l : Fin S.s) (g : Fin S.s → G.Point k →+ G.Point k)
    (hg : ∀ j, j ≤ l → Represented (g j)) (hne : (g l).comp (S.e l) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ ‖∑ j ∈ Finset.Iic l, (S.R i l : ℝ)⁻¹ • h (g j (S.e j (x i)))‖ := by
  obtain ⟨c, hc, hlast⟩ := S.lower l (g l) (hg l le_rfl) hne
  have ht := S.tendsto_sum_slower l g fun j hj ↦ hg j hj.le
  have hs := (tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually (gt_mem_nhds (half_pos hc))
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [hlast, hs] with i hli hsi
  let v (j : Fin S.s) := (S.R i l : ℝ)⁻¹ • h (g j (S.e j (x i)))
  have ht' : ‖v l‖ ≤ ‖∑ j ∈ Finset.Iic l, v j‖ + ‖∑ j ∈ Finset.Iio l, v j‖ := by
    rw [← Finset.add_sum_Iio_eq_sum_Iic (f := v) l]
    have hn := norm_add_le (v l + ∑ j ∈ Finset.Iio l, v j) (-(∑ j ∈ Finset.Iio l, v j))
    rwa [norm_neg, add_neg_cancel_right] at hn
  change c ≤ ‖v l‖ at hli
  change ‖∑ j ∈ Finset.Iio l, v j‖ < c / 2 at hsi
  change c / 2 ≤ ‖∑ j ∈ Finset.Iic l, v j‖
  linarith

end HighScales
end SectionConjecture.Phase2
