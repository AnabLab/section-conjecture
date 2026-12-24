import SectionConjecture.PartI.LocalPointTopology
import SectionConjecture.AbelianVarieties.Local.Existence
import SectionConjecture.AbelianVarieties.Local.Proper

/-!
# Compactness of local points and division prime to the residue characteristic

For draft Theorem 7.5 (`thm:cutoff`, "The twists"): "At a fixed place the point set is compact
and the point section modulo any finite abelian level is locally constant up to conjugation,
by the local Kummer description".

Let `L` be a proper ultrametric normed field. The chart topology on `G(L)` is compact
(`compactSpace_chartTopology`): along an ultrafilter the coordinates converge in some affine
chart (`Local.compact`), and a readout of subtraction near the limit shows convergence in the
chart topology.

Let `p` be a prime with `‖p‖ < 1` and `n` prime to `p`. Every point of a small symmetric
chart ball is divisible by `n` (`symBall_subset_range_nsmul`), so `n • G(L)` is open
(`isOpen_range_nsmul`). Multiplication by `p ^ j` shrinks the ball by `‖p‖ ^ j`
(`Law.scaled`). With `a n + b p ^ j = 1`, the point `a • y` solves `n • x = y` modulo the
ball of radius `‖p‖ ^ j t`. These conditions are closed and nested, and compactness gives a
common solution. The ball radii tend to zero and the topology is Hausdorff, so it is exact.
-/

open Filter Topology SAV AlgebraicGeometry CategoryTheory
open scoped Pointwise TensorProduct

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {s : Finset O.R}
  {L : Type} [NormedField L] [IsUltrametricDist L] [Algebra k L]

omit [IsUltrametricDist L] in
/-- Two families of affine points converging to the same point have small chart
differences eventually. A readout of subtraction at the limit (draft Theorem 7.5,
`thm:cutoff`). -/
private lemma eventually_sub_mem_chartBall {I : Type} {u : Filter I} {S : Type} [CommRing S]
    [Algebra k S] (f : spec k S ⟶ G.sch) (b : S →ₐ[k] L) (x₁ x₂ : I → S →ₐ[k] L)
    (h₁ : ∀ r, Tendsto (fun i => x₁ i r) u (𝓝 (b r)))
    (h₂ : ∀ r, Tendsto (fun i => x₂ i r) u (𝓝 (b r))) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in u, (show G.Point L from Additive.ofMul (specMap (x₁ i) ≫ f)) -
      (show G.Point L from Additive.ofMul (specMap (x₂ i) ≫ f)) ∈ chartBall O s L t := by
  have hF : specMap (pair b b) ≫ subPlot (G := G) f = Additive.toMul (0 : G.Point L) := by
    rw [subPlot_at]
    exact congrArg Additive.toMul (sub_self (show G.Point L from Additive.ofMul (specMap b ≫ f)))
  obtain ⟨c⟩ := readout O (subPlot f) (pair b b) hF
  let w : I → (S ⊗[k] S) →ₐ[k] L := fun i => pair (x₁ i) (x₂ i)
  have hw (r) : Tendsto (fun i => w i r) u (𝓝 (pair b b r)) := pair_tendsto h₁ h₂ r
  have hn : ∀ᶠ i in u, w i c.den ≠ 0 := (hw c.den).eventually (eventually_ne_nhds c.nonzero)
  have hs : ∀ᶠ i in u, ∀ a ∈ s, ‖c.get (w i) a - O.atZero L a‖ < t := by
    apply (eventually_all_finset s).mpr
    intro a _
    have h := c.tendsto (x := w) hw a
    rw [c.at_center hF] at h
    simpa only [Metric.mem_ball, dist_eq_norm_sub] using h.eventually (Metric.ball_mem_nhds _ ht)
  filter_upwards [hn, hs] with i hne hsmall
  refine ⟨c.get (w i), ?_, fun a ha => (hsmall a ha).le⟩
  have he := c.point _ hne
  dsimp only [w] at he
  rw [subPlot_at] at he
  exact congrArg Additive.ofMul he

variable (hs : Algebra.adjoin k (s : Set O.R) = ⊤)

include hs in
/-- **The local points are compact** (draft Theorem 7.5, `thm:cutoff`, "At a fixed place the
point set is compact"): `G(L)` is compact in the chart topology over a proper field. -/
theorem compactSpace_chartTopology [ProperSpace L] :
    @CompactSpace (G.Point L) (chartTopology O s L hs) := by
  let _ := chartTopology O s L hs
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun 𝒰 _ => ?_⟩
  obtain ⟨S, _, _, f, x, b, hb, hv⟩ := compact 𝒰 (id : G.Point L → G.Point L)
  let P : G.Point L := Additive.ofMul (specMap b ≫ f)
  refine ⟨P, trivial, ?_⟩
  rw [(hasBasis_nhds hs P).ge_iff]
  intro t ht
  have hc : ∀ r, Tendsto (fun _ : G.Point L => b r) (𝒰 : Filter (G.Point L)) (𝓝 (b r)) :=
    fun _ => tendsto_const_nhds
  filter_upwards [hv, eventually_sub_mem_chartBall (O := O) (s := s) f b x _ hb hc ht.1,
    eventually_sub_mem_chartBall (O := O) (s := s) f b _ x hc hb ht.1] with Q hQ h₁ h₂
  have hQ' : (show G.Point L from Additive.ofMul (specMap (x Q) ≫ f)) = Q :=
    congrArg Additive.ofMul hQ
  rw [hQ'] at h₁ h₂
  refine ⟨Q - P, ⟨h₁, ?_⟩, add_sub_cancel P Q⟩
  rwa [neg_sub]

variable {p : ℕ}

include hs in
/-- **Division prime to the residue characteristic** (draft Theorem 7.5, `thm:cutoff`, "The
twists"): if `‖p‖ < 1` and `p ∤ n`, every point of a small symmetric chart ball is an `n`-th
multiple. -/
theorem symBall_subset_range_nsmul [ProperSpace L] [CharZero L] (hp : p.Prime) (hv : ‖(p : L)‖ < 1)
    {n : ℕ} (hn : ¬ p ∣ n) :
    ∃ t, SmallRadius O s L t ∧ symBall O s L t ⊆ Set.range fun x : G.Point L => n • x := by
  let _ := chartTopology O s L hs
  have := isTopologicalAddGroup_chartTopology (L := L) hs
  have := compactSpace_chartTopology (L := L) hs
  have := t2Space_chartTopology (L := L) hs
  obtain ⟨F₀⟩ := law O L hs
  have hp0 : 0 < ‖(p : L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  let F : ScaledLaw O L s := ⟨F₀, p, hp, hv, F₀.K / ‖(p : L)‖ + 1,
    by have := F₀.nonneg; positivity, by
      rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul]
      exact le_add_of_nonneg_right hp0.le⟩
  obtain ⟨r, hr, hrr, hrd⟩ := F.small_radius
  have hK : F.K ≤ F.D := F.bound.trans (mul_le_of_le_one_right F.positive.le F.hv.le)
  have hr' : SmallRadius O s L r :=
    ⟨hr, F.toLaw, hrr, (mul_le_mul_of_nonneg_right hK hr.le).trans hrd⟩
  let ρ : ℕ → ℝ := fun j => ‖(p : L)‖ ^ j * r
  have hρle : ∀ j, ρ j ≤ r := fun j =>
    mul_le_of_le_one_left hr.le (pow_le_one₀ hp0.le hv.le)
  have hρ : ∀ j, SmallRadius O s L (ρ j) := fun j =>
    hr'.mono (mul_pos (pow_pos hp0 j) hr) (hρle j)
  let U : ℕ → AddSubgroup (G.Point L) := fun j => symBallSubgroup O s L (hρ j)
  have hshrink : ∀ j {P : G.Point L}, P ∈ chartBall O s L r →
      (p ^ j) • P ∈ chartBall O s L (ρ j) := by
    rintro j _ ⟨x, rfl, hx⟩
    obtain ⟨y, hy, hny, -⟩ := F.toLaw.scaled hp hv F.positive.le F.bound hr.le hrr hrd hx (p ^ j)
    refine ⟨y, hy, ?_⟩
    simpa only [ρ, Nat.cast_pow, norm_pow] using hny
  refine ⟨r, hr', fun y hy => ?_⟩
  let T : ℕ → Set (G.Point L) := fun j => (fun x => n • x - y) ⁻¹' (U j : Set (G.Point L))
  have hcont : Continuous fun x : G.Point L => n • x - y :=
    (continuous_id.nsmul n).sub continuous_const
  have hU : ∀ j, IsOpen (U j : Set (G.Point L)) := fun j => isOpen_symBall hs (hρ j)
  have hTc : ∀ j, IsClosed (T j) := fun j =>
    ((U j).isClosed_of_isOpen (hU j)).preimage hcont
  have hTd : ∀ j, T (j + 1) ⊆ T j := fun j _ hx =>
    symBall_mono (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hp0.le hv.le (Nat.le_succ j)) hr.le) hx
  have hTn : ∀ j, (T j).Nonempty := by
    intro j
    have hcop : IsCoprime (n : ℤ) ((p ^ j : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr
        (Nat.Coprime.pow_right j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).symm)
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨a • y, ?_⟩
    have hy' : (p ^ j) • y ∈ U j := ⟨hshrink j hy.1, by
      rw [← smul_neg]
      exact hshrink j hy.2⟩
    have h1 : (n : ℤ) * a - 1 = -(b * ((p ^ j : ℕ) : ℤ)) := by linear_combination hab
    have he : (n • (a • y) - y : G.Point L) = -(b • ((p ^ j) • y)) := by
      calc (n • (a • y) - y : G.Point L) = ((n : ℤ) * a - 1) • y := by
            rw [sub_zsmul, one_zsmul, mul_smul, natCast_zsmul, sub_eq_add_neg]
        _ = -(b • ((p ^ j) • y)) := by rw [h1, neg_zsmul, mul_smul, natCast_zsmul]
    change n • (a • y) - y ∈ U j
    rw [he]
    exact neg_mem (zsmul_mem hy' b)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hTd hTn
    (hTc 0).isCompact hTc
  rw [Set.mem_iInter] at hx
  refine ⟨x, ?_⟩
  by_contra hne
  have hz : n • x - y ≠ 0 := sub_ne_zero.mpr hne
  have hmem : ({n • x - y}ᶜ : Set (G.Point L)) ∈ 𝓝 0 :=
    isOpen_compl_singleton.mem_nhds (Ne.symm hz)
  obtain ⟨t', ht', hsub⟩ := (hasBasis_nhds hs 0).mem_iff.mp hmem
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos ht'.1 hr) hv
  have hjt : ρ j ≤ t' := by
    have := (lt_div_iff₀ hr).mp hj
    exact this.le
  have hin : n • x - y ∈ symBall O s L t' := symBall_mono hjt (hx j)
  exact hsub ⟨_, hin, zero_add _⟩ rfl

include hs in
/-- **`n • G(L)` is open for `n` prime to the residue characteristic** (draft Theorem 7.5,
`thm:cutoff`, the local Kummer description away from the residue characteristic). -/
theorem isOpen_range_nsmul [ProperSpace L] [CharZero L] (hp : p.Prime) (hv : ‖(p : L)‖ < 1) {n : ℕ}
    (hn : ¬ p ∣ n) :
    IsOpen[chartTopology O s L hs] (Set.range fun x : G.Point L => n • x) := by
  let _ := chartTopology O s L hs
  have := isTopologicalAddGroup_chartTopology (L := L) hs
  obtain ⟨t, ht, hsub⟩ := symBall_subset_range_nsmul hs hp hv hn
  let H : AddSubgroup (G.Point L) := (nsmulAddMonoidHom (α := G.Point L) n).range
  have hH : (H : Set (G.Point L)) = Set.range fun x : G.Point L => n • x := rfl
  rw [← hH]
  exact H.isOpen_of_mem_nhds (Filter.mem_of_superset (symBall_mem_nhds hs ht) hsub)

end

end SectionConjecture.AV.Local
