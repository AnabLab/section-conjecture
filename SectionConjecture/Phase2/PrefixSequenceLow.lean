import SectionConjecture.Phase2.PrefixSequence
import SectionConjecture.Phase2.LowScales

/-!
# The sequence theorem with a low factor for prefix data

The low-factor case of `prop:sequence-implies-nondensity` in §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026). The prefix data and their fiber bounds are those of
`SectionConjecture.Phase2.PrefixSequence`. The first factor of the height decomposition is
bounded. It becomes the low factor of `def:sequence-data`, with scale one and eventual
avoidance of the proper torsion cosets of its image.

The sequence theorem with a low factor itself, `thm:sequence` proved in §5–§8, is stated on
one ambient variety as `no_forbidden_sequence_low`. The rest is proved here: the bounds of the
prefix points from those of the height decomposition, the rounding of the scales, the choice
of a low parent inside the image of the low projection, and the enlargement of the limit
projector.
-/

open SAV
open Filter (Tendsto atTop)
open scoped Topology

namespace SectionConjecture.Phase2

open AV

section Rounded

variable {k : Type} [Field k] {G : AbVar k} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {x : ℕ → G.Point k} {h : G.Point k →+ V}

/-- A slower coordinate of a height decomposition vanishes at the rounded scale of a faster
one, by the upper bounds and the separation of the scales in §2,
`lemma:height-decomposition` (`02-sequences.tex`, lines 188–237). -/
theorem HeightDecomposition.tendsto_rounded_slower (D : HeightDecomposition x h)
    {g : G.Point k →+ G.Point k} (hg : Represented g) {j l : Fin D.s} (hjl : j < l) :
    Tendsto (fun i => (⌈D.r i l⌉₊ : ℝ)⁻¹ • h (g (D.e j (x i)))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := D.bounded g hg
  refine squeeze_zero_norm (a := fun i => C * (D.r i j / D.r i l)) (fun i => ?_)
    (by simpa using (D.separated j l hjl).const_mul C)
  have hj : 0 < D.r i j := zero_lt_one.trans_le (D.one_le i j)
  have hl : 0 < D.r i l := zero_lt_one.trans_le (D.one_le i l)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ← div_eq_inv_mul]
  calc ‖h (g (D.e j (x i)))‖ / ⌈D.r i l⌉₊ ≤ ‖h (g (D.e j (x i)))‖ / D.r i l :=
        div_le_div_of_nonneg_left (norm_nonneg _) hl (Nat.le_ceil _)
    _ = ‖h (g (D.e j (x i)))‖ / D.r i j * (D.r i j / D.r i l) :=
        (div_mul_div_cancel₀ hj.ne').symm
    _ ≤ C * (D.r i j / D.r i l) :=
        mul_le_mul_of_nonneg_right (hC i j) (div_nonneg hj.le hl.le)

/-- The coordinates slower than `l` vanish together at the rounded scale of `l`. -/
theorem HeightDecomposition.tendsto_rounded_sum_slower (D : HeightDecomposition x h)
    {g : G.Point k →+ G.Point k} (hg : Represented g) (l : Fin D.s) :
    Tendsto (fun i => ∑ j ∈ Finset.Iio l, (⌈D.r i l⌉₊ : ℝ)⁻¹ • h (g (D.e j (x i))))
      atTop (𝓝 0) := by
  have := tendsto_finsetSum (Finset.Iio l) fun j (hj : j ∈ Finset.Iio l) =>
    D.tendsto_rounded_slower hg (Finset.mem_Iio.mp hj)
  rwa [Finset.sum_const_zero] at this

end Rounded

section Low

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **The sequence theorem with a low factor on one ambient variety**, §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`): `def:sequence-data` and
`thm:sequence` (lines 120–178) for data with a low factor, which §5–§8 prove:
`lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311), `prop:product-cut` (`08-cut.tex`,
lines 286–330) and the completion of the proof (`08-cut.tex`, lines 332–346).

The low index `l₀` comes first. Its ambient variety and its distinguished subgroup are both
`W l₀`, the image of the projection `e l₀`, which contains the parent `Y l₀`. Its scale is
one, and its points eventually avoid the proper torsion cosets of `W l₀`. Every other index
`l` is high, with ambient variety `G`, distinguished subgroup `W l`, parent `Y l`, integer
`μ l`, marked points `y i l` and scale `R i l ^ 2`. The hypotheses are `eq:sequence-fibers`,
after discarding finitely many terms, the conditions on the scales, and
`eq:sequence-nondegenerate` for endomorphisms; other targets reduce to these by composing
with a homomorphism back, by Poincaré reducibility. As in `no_forbidden_sequence_allHigh`,
the map `j` sending `p` to `(e l p)_l` is an isogeny onto `∏ W l`, with left inverse
`ρ = n⁻² ∑ l, e l ∘ pr_l`. The limit `P = ∑ a, z a • E a` of rational projectors is
idempotent and has complex Lie rank at most `d`, by continuity of minors. Hence
`V = j (im P)` is the image of the idempotent `j P ρ` and has codimension greater than
`∑ l, μ l` in `Lie (∏ W l)`. The last hypothesis says that `n ^ 2` times the complementary
idempotent `1 - j P ρ`, whose kernel is `V`, sends the normalized points `(y i l / R i l)_l`
to zero. By `lemma:real-calculus` so does the orthogonal projector with kernel `V`. This is
`eq:forbidden-sequence`. This needs further decomposition. -/
theorem no_forbidden_sequence_low (G : AbVar k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    {s : ℕ} (e : Fin s → (G.Point k →+ G.Point k)) (he : ∀ l, Represented (e l))
    (hne : ∀ l, e l ≠ 0) {n : ℕ} (hn : 0 < n) (hsum : ∑ l, e l = n • AddMonoidHom.id _)
    (hsquare : ∀ l, (e l).comp (e l) = n • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l p, p ∈ (W l).points ↔ ∃ t, e l t = p)
    (l₀ : Fin s) (hfirst : ∀ l, l₀ ≤ l)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (hYW : Y l₀ ⊆ (W l₀).carrier)
    (μ : Fin s → ℕ) (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (havoid : ∀ C : TorsionCoset G, C.B.dim < (W l₀).dim →
      ∀ᶠ i in atTop, y i l₀ ∉ C.points)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l) (hR₀ : ∀ i, R i l₀ = 1)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (y i l)).left ⁻¹' (W l).carrier) (image (y i l)) (μ l))
    (hbound : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ l, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, l ≠ l₀ → Tendsto (fun i => R i l) atTop atTop)
    (hnd : ∀ l, l ≠ l₀ → ∀ g : G.Point k →+ G.Point k, Represented g → g.comp (e l) ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (g (y i l))‖)
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hΦ : ∀ l, Tendsto (fun i => ((n : ℝ) ^ 2 * (R i l)⁻¹) • h (y i l) -
      ∑ a, ∑ l', (z a * (R i l')⁻¹) • h (e l (E a (e l' (y i l'))))) atTop (𝓝 0)) :
    False := by
  sorry

/-- **Prefix data with a low factor whose parent lies in its subgroup**, §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`): the enlargement in the proof
of `prop:sequence-implies-nondensity` (lines 301–335), from `no_forbidden_sequence_low`. The
marked points are the prefix sums, with the scales `D.r` rounded up. Their bounds follow
from those of `lemma:height-decomposition` (lines 188–237), since the slower coordinates
vanish at each scale. The projection identities and `lemma:real-calculus` (lines 32–63) turn
`eq:initial-limit-projector` into `eq:forbidden-sequence`. -/
theorem no_forbidden_prefix_sequence_low_of_subset (G : AbVar k) (x : ℕ → G.Point k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (D : HeightDecomposition x h)
    (l : Fin D.s) (hl : D.low = some l)
    (W : Fin D.s → Subvariety G) (hW : ∀ j y, y ∈ (W j).points ↔ ∃ t, D.e j t = y)
    (ha : ∀ C : TorsionCoset G, C.B.dim < (W l).dim →
      ∀ᶠ i in atTop, D.e l (x i) ∉ C.points)
    (Y : Fin D.s → Set G.sch.left) (hYc : ∀ j, IsClosed (Y j)) (hYi : ∀ j, IsIrreducible (Y j))
    (hYW : Y l ⊆ (W l).carrier)
    (hxY : ∀ i j, image (∑ t ∈ Finset.Iic j, D.e t (x i)) ∈ Y j) (μ : Fin D.s → ℕ)
    (hfib : ∀ᶠ i in atTop, ∀ j,
      LocalDimLE (Y j ∩ (shift (∑ t ∈ Finset.Iic j, D.e t (x i))).left ⁻¹' (W j).carrier)
        (image (∑ t ∈ Finset.Iic j, D.e t (x i))) (μ j))
    (d : ℕ) (hd : ((d + ∑ j, μ j : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hlm : Tendsto (fun n => D.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • D.normalized n (E a)) atTop (𝓝 0)) : False := by
  have hl0 : l.val = 0 := D.low_first l hl
  have hfirst (j : Fin D.s) : l ≤ j :=
    Fin.le_iff_val_le_val.mpr (by rw [hl0]; exact Nat.zero_le _)
  have hlow (j : Fin D.s) (hj : j ≠ l) : D.low ≠ some j := by
    rw [hl]
    exact fun h' => hj (Option.some.inj h').symm
  have hpre (i : ℕ) : ∑ t ∈ Finset.Iic l, D.e t (x i) = D.e l (x i) :=
    Finset.sum_eq_single l (fun t ht htl => absurd (Fin.ext (by
      have := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp ht)
      omega)) htl) fun h' => absurd (Finset.mem_Iic.mpr le_rfl) h'
  have hpos (i : ℕ) (j : Fin D.s) : 0 < D.r i j := zero_lt_one.trans_le (D.one_le i j)
  have hsq (i : ℕ) (j : Fin D.s) : D.e j (D.e j (x i)) = D.m • D.e j (x i) := by
    simpa [AddMonoidHom.smul_apply] using DFunLike.congr_fun (D.square j) (x i)
  have hoff (i : ℕ) (j t : Fin D.s) (ht : t ≠ j) : D.e j (D.e t (x i)) = 0 := by
    simpa using DFunLike.congr_fun (D.disjoint j t (Ne.symm ht)) (x i)
  have hey (i : ℕ) (j : Fin D.s) :
      D.e j (∑ t ∈ Finset.Iic j, D.e t (x i)) = D.m • D.e j (x i) := by
    rw [map_sum, Finset.sum_eq_single j (fun t _ ht => hoff i j t ht)
      (fun hj => absurd (Finset.mem_Iic.mpr le_rfl) hj), hsq]
  have hslow (j : Fin D.s) : Tendsto (fun i =>
      ∑ t ∈ Finset.Iio j, (⌈D.r i j⌉₊ : ℝ)⁻¹ • h (D.e t (x i))) atTop (𝓝 0) := by
    simpa only [AddMonoidHom.id_apply] using D.tendsto_rounded_sum_slower Represented.id j
  have tri (u v : V) : ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
    simpa using norm_sub_norm_le u (-v)
  refine no_forbidden_sequence_low G h hh D.e D.represented D.ne D.pos D.sum D.square
    D.disjoint W hW l hfirst Y hYc hYi hYW μ (fun i j => ∑ t ∈ Finset.Iic j, D.e t (x i)) hxY
    (fun C hC => by simpa only [hpre] using ha C hC) (fun i j => (⌈D.r i j⌉₊ : ℝ))
    (fun i j => Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (hpos i j)))
    (fun i => by simp [D.low_scale l hl i]) hfib ?_ ?_
    (fun j hj => Filter.tendsto_atTop_mono (fun i => Nat.le_ceil _) (D.grows j (hlow j hj)))
    ?_ d hd E hE z hz ?_
  · obtain ⟨M, hM⟩ := D.rounded_bounded (AddMonoidHom.id _) Represented.id
    refine ⟨M + 1, Filter.eventually_all.mpr fun j => ?_⟩
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (hslow j)).eventually
      (gt_mem_nhds one_pos)] with i hi
    rw [← Finset.add_sum_Iio_eq_sum_Iic, map_add, smul_add, map_sum, Finset.smul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ hi.le)
    simpa using hM i j
  · intro j j' hjj'
    have hlim : Tendsto (fun i => 2 * (D.r i j / D.r i j')) atTop (𝓝 0) := by
      simpa using (D.separated j j' hjj').const_mul 2
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hlim
    have hj := hpos i j
    have hj' := hpos i j'
    have h1 : (⌈D.r i j⌉₊ : ℝ) ≤ 2 * D.r i j := by
      linarith [Nat.ceil_lt_add_one hj.le, D.one_le i j]
    have h2 : D.r i j' ≤ ⌈D.r i j'⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (hj'.trans_le h2)]
    calc (⌈D.r i j⌉₊ : ℝ) ≤ 2 * D.r i j := h1
      _ = 2 * (D.r i j / D.r i j') * D.r i j' := by
        rw [mul_assoc, div_mul_cancel₀ _ hj'.ne']
      _ ≤ 2 * (D.r i j / D.r i j') * ⌈D.r i j'⌉₊ :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (div_nonneg hj.le hj'.le))
  · intro j hj g hg hne
    obtain ⟨c, hc, hev⟩ := D.lower j (hlow j hj) g hg hne
    refine ⟨c / 4, by positivity, ?_⟩
    filter_upwards [hev, (tendsto_zero_iff_norm_tendsto_zero.mp
      (D.tendsto_rounded_sum_slower hg j)).eventually
        (gt_mem_nhds (show (0 : ℝ) < c / 4 by positivity))] with i hi hi'
    have hr := hpos i j
    have hceil : (⌈D.r i j⌉₊ : ℝ) ≤ 2 * D.r i j := by
      linarith [Nat.ceil_lt_add_one hr.le, D.one_le i j]
    have hcpos : (0 : ℝ) < ⌈D.r i j⌉₊ := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hr)
    have h1 : c / 2 ≤ ‖(⌈D.r i j⌉₊ : ℝ)⁻¹ • h (g (D.e j (x i)))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ← div_eq_inv_mul]
      calc c / 2 ≤ ‖h (g (D.e j (x i)))‖ / D.r i j / 2 := by linarith
        _ = ‖h (g (D.e j (x i)))‖ / (2 * D.r i j) := by ring
        _ ≤ ‖h (g (D.e j (x i)))‖ / ⌈D.r i j⌉₊ :=
          div_le_div_of_nonneg_left (norm_nonneg _) hcpos hceil
    rw [map_sum, map_sum, Finset.smul_sum, ← Finset.add_sum_Iio_eq_sum_Iic]
    refine le_trans ?_ (tri _ _)
    linarith
  · intro j
    obtain ⟨C, hC⟩ := hh.exists_norm_sum_smul_map_le hh (D.represented j)
    have hw : Tendsto (fun i => ∑ l', (⌈D.r i l'⌉₊ : ℝ)⁻¹ • h (D.e j (D.e l' (x i))) -
        ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) • h (D.e j (E a (D.e l' (x i)))))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i => C * ‖D.normalized i (AddMonoidHom.id _) -
        ∑ a, z a • D.normalized i (E a)‖) (fun i => ?_) (by simpa using hlm.norm.const_mul C)
      let c : Fin D.s ⊕ (Fin m × Fin D.s) → ℝ :=
        Sum.elim (fun l' => (⌈D.r i l'⌉₊ : ℝ)⁻¹) fun q => -(z q.1 * (⌈D.r i q.2⌉₊ : ℝ)⁻¹)
      let p : Fin D.s ⊕ (Fin m × Fin D.s) → G.Point k :=
        Sum.elim (fun l' => D.e l' (x i)) fun q => E q.1 (D.e q.2 (x i))
      have h1 : ∑ t, c t • h (D.e j (p t)) =
          ∑ l', (⌈D.r i l'⌉₊ : ℝ)⁻¹ • h (D.e j (D.e l' (x i))) -
            ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) • h (D.e j (E a (D.e l' (x i)))) := by
        simp only [c, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_prod_type, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      have h2 : ∑ t, c t • h (p t) =
          D.normalized i (AddMonoidHom.id _) - ∑ a, z a • D.normalized i (E a) := by
        simp only [c, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_prod_type, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
          HeightDecomposition.normalized, AddMonoidHom.id_apply, Finset.smul_sum, smul_smul]
      have := hC Finset.univ c p
      rwa [h1, h2] at this
    have key (i : ℕ) :
        ((D.m : ℝ) ^ 2) • ∑ t ∈ Finset.Iio j, (⌈D.r i j⌉₊ : ℝ)⁻¹ • h (D.e t (x i)) +
          (D.m : ℝ) • (∑ l', (⌈D.r i l'⌉₊ : ℝ)⁻¹ • h (D.e j (D.e l' (x i))) -
            ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) • h (D.e j (E a (D.e l' (x i))))) =
        ((D.m : ℝ) ^ 2 * (⌈D.r i j⌉₊ : ℝ)⁻¹) • h (∑ t ∈ Finset.Iic j, D.e t (x i)) -
          ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) •
            h (D.e j (E a (D.e l' (∑ t ∈ Finset.Iic l', D.e t (x i))))) := by
      have hdiag : ∑ l', (⌈D.r i l'⌉₊ : ℝ)⁻¹ • h (D.e j (D.e l' (x i))) =
          (D.m : ℝ) • ((⌈D.r i j⌉₊ : ℝ)⁻¹ • h (D.e j (x i))) := by
        rw [Finset.sum_eq_single j (fun t _ ht => by rw [hoff i j t ht, map_zero, smul_zero])
          (by simp), hsq, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm]
      have hsplit : h (∑ t ∈ Finset.Iic j, D.e t (x i)) =
          h (D.e j (x i)) + ∑ t ∈ Finset.Iio j, h (D.e t (x i)) := by
        rw [← Finset.add_sum_Iio_eq_sum_Iic, map_add, map_sum]
      have hcopy : ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) •
            h (D.e j (E a (D.e l' (∑ t ∈ Finset.Iic l', D.e t (x i))))) =
          (D.m : ℝ) • ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) •
            h (D.e j (E a (D.e l' (x i)))) := by
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [hey, map_nsmul, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm]
      rw [hdiag, hsplit, hcopy, ← Finset.smul_sum]
      module
    have := ((hslow j).const_smul ((D.m : ℝ) ^ 2)).add (hw.const_smul (D.m : ℝ))
    rw [smul_zero, smul_zero, add_zero] at this
    refine this.congr fun i => ?_
    exact key i

/-- **The sequence theorem with a low factor for prefix data**, §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`): `def:sequence-data` and
`thm:sequence` (lines 120–178) and the enlargement in the proof of
`prop:sequence-implies-nondensity` (lines 301–335), with the low-factor case of
`thm:sequence` proved in §5–§8: `lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311),
`prop:product-cut` (`08-cut.tex`, lines 286–330) and the completion of the proof
(`08-cut.tex`, lines 332–346).

The low index `l` comes first. Its ambient variety and its distinguished subgroup are both
`W l`, the image of `D.e l`, which contains the points `D.e l (x i)`. Its scale is one, and
its points eventually avoid the proper torsion cosets of `W l`. At these points the fiber
bound for `l` bounds the local dimension of `Y l ∩ W l`. After extraction, an irreducible
component of `Y l ∩ W l` through the points serves as the low parent. Every other index `j`
has the ambient variety `G`, the distinguished subgroup `W j`, the parent `Y j`, the prefix
point `∑ t ∈ Finset.Iic j, D.e t (x i)` and the scale `⌈D.r i j⌉₊ ^ 2`.
Nondegeneracy and the decay of the slower coordinates, the low one included, follow from
the bounds of `D`. As in `no_forbidden_prefix_sequence_allHigh`, the limit of the rational
projectors has complex Lie rank at most `d` by continuity of minors. Inserting its image
into the distinguished factors gives a subspace of codimension greater than `∑ j, μ j`,
and the complementary projector of the enlarged normalized points tends to zero. This is
`eq:forbidden-sequence` for data with a low factor, which `thm:sequence` excludes. This
needs further decomposition. -/
theorem no_forbidden_prefix_sequence_low (G : AbVar k) (x : ℕ → G.Point k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (D : HeightDecomposition x h)
    (l : Fin D.s) (hl : D.low = some l)
    (W : Fin D.s → Subvariety G) (hW : ∀ j y, y ∈ (W j).points ↔ ∃ t, D.e j t = y)
    (ha : ∀ C : TorsionCoset G, C.B.dim < (W l).dim →
      ∀ᶠ i in atTop, D.e l (x i) ∉ C.points)
    (Y : Fin D.s → Set G.sch.left) (hYc : ∀ j, IsClosed (Y j)) (hYi : ∀ j, IsIrreducible (Y j))
    (hxY : ∀ i j, image (∑ t ∈ Finset.Iic j, D.e t (x i)) ∈ Y j) (μ : Fin D.s → ℕ)
    (hfib : ∀ᶠ i in atTop, ∀ j,
      LocalDimLE (Y j ∩ (shift (∑ t ∈ Finset.Iic j, D.e t (x i))).left ⁻¹' (W j).carrier)
        (image (∑ t ∈ Finset.Iic j, D.e t (x i))) (μ j))
    (d : ℕ) (hd : ((d + ∑ j, μ j : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hlm : Tendsto (fun n => D.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • D.normalized n (E a)) atTop (𝓝 0)) : False := by
  have : CompactSpace G.sch.left :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace G.sch.hom
  have : AlgebraicGeometry.IsNoetherian G.sch.left :=
    { __ := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian G.sch.hom }
  have hl0 : l.val = 0 := D.low_first l hl
  have hpre (i : ℕ) : ∑ t ∈ Finset.Iic l, D.e t (x i) = D.e l (x i) :=
    Finset.sum_eq_single l (fun t ht htl => absurd (Fin.ext (by
      have := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp ht)
      omega)) htl) fun h' => absurd (Finset.mem_Iic.mpr le_rfl) h'
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      ((hYc l).inter (W l).closed)
  have hmem (i : ℕ) : image (∑ t ∈ Finset.Iic l, D.e t (x i)) ∈ ⋃₀ S := by
    rw [← hSU]
    refine ⟨hxY i l, ?_⟩
    rw [hpre]
    exact ((W l).mem_points _).mp ((hW l _).mpr ⟨x i, rfl⟩)
  obtain ⟨K, hKS, hK⟩ :
      ∃ K ∈ S, ∃ᶠ i in atTop, image (∑ t ∈ Finset.Iic l, D.e t (x i)) ∈ K := by
    by_contra hne
    simp only [not_exists, not_and, Filter.not_frequently] at hne
    obtain ⟨i, hi⟩ := ((Filter.eventually_all_finite hSf).mpr hne).exists
    obtain ⟨K, hKS, hiK⟩ := Set.mem_sUnion.mp (hmem i)
    exact hi K hKS hiK
  obtain ⟨φ, hφ, hφK⟩ := Filter.extraction_of_frequently_atTop hK
  have hKY : K ⊆ Y l ∩ (W l).carrier := hSU ▸ Set.subset_sUnion_of_mem hKS
  have hY'c (j : Fin D.s) : IsClosed (Function.update Y l K j) := by
    rw [Function.update_apply]
    split_ifs
    exacts [hSc K hKS, hYc j]
  have hY'i (j : Fin D.s) : IsIrreducible (Function.update Y l K j) := by
    rw [Function.update_apply]
    split_ifs
    exacts [hSi K hKS, hYi j]
  have hY'W : Function.update Y l K l ⊆ (W l).carrier := by
    rw [Function.update_self]
    exact hKY.trans Set.inter_subset_right
  have hY'x (i : ℕ) (j : Fin D.s) :
      image (∑ t ∈ Finset.Iic j, D.e t (x (φ i))) ∈ Function.update Y l K j := by
    rw [Function.update_apply]
    split_ifs with hj
    · rw [hj]
      exact hφK i
    · exact hxY (φ i) j
  have hY'f : ∀ᶠ i in atTop, ∀ j, LocalDimLE (Function.update Y l K j ∩
      (shift (∑ t ∈ Finset.Iic j, D.e t (x (φ i)))).left ⁻¹' (W j).carrier)
      (image (∑ t ∈ Finset.Iic j, D.e t (x (φ i)))) (μ j) := by
    filter_upwards [hφ.tendsto_atTop.eventually hfib] with i hi j
    rw [Function.update_apply]
    split_ifs with hj
    · rw [hj]
      exact LocalDimLE.mono (Set.inter_subset_inter_left _ (hKY.trans Set.inter_subset_left))
        (hi l)
    · exact hi j
  exact no_forbidden_prefix_sequence_low_of_subset G (x ∘ φ) h hh (D.comp φ hφ) l hl W hW
    (fun C hC => hφ.tendsto_atTop.eventually (ha C hC))
    (Function.update Y l K : Fin D.s → Set G.sch.left) hY'c hY'i hY'W hY'x μ hY'f d hd E hE z hz
    (hlm.comp hφ.tendsto_atTop)

end Low

end SectionConjecture.Phase2
