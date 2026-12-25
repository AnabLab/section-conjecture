import SectionConjecture.AbelianVarieties.Local.ChangeChart
import SectionConjecture.PartI.DefectTangent
import SectionConjecture.PartI.LocalLogDivision

/-!
# Logarithm coordinates and the span of their values
-/

open SAV Filter Topology Module
noncomputable section

namespace SectionConjecture.Standard.Mattuck

open AV AV.Local

variable {k : Type} [Field k] {A : AbVar k} {O : OriginChart A}
  {L : Type} [NormedField L] [Algebra k L]

/-- Record the logarithm in a tuple of regular functions. -/
def logCoords (u : O.Logarithm L) (a : Fin A.dimNat → O.R) :
    A.Point L →+ (Fin A.dimNat → L) :=
  AddMonoidHom.pi fun i ↦ (Pi.evalAddMonoidHom (fun _ : O.R ↦ L) (a i)).comp u.log

/-- If the logarithms in the chosen coordinates span the entire target over `ℚ_p`,
then they detect the entire logarithm. Indeed the dimension of the space of
derivations at zero over `L` is at most `g` by the cotangent calculation in §5. -/
theorem log_eq_zero_of_coords_eq_zero (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (u : O.Logarithm L) (a : Fin A.dimNat → O.R)
    (hs : Submodule.span ℚ_[p] (Set.range (logCoords u a)) = ⊤)
    (P : A.Point L) (hz : logCoords u a P = 0) : u.log P = 0 := by
  let V : Submodule L (O.R →ₗ[k] L) :=
    { carrier := {z | ∀ r s, z (r * s) = z r * O.atZero L s + O.atZero L r * z s}
      zero_mem' := by intro r s; simp
      add_mem' := by
        intro z w hz hw r s
        simp only [LinearMap.add_apply, hz r s, hw r s]
        ring
      smul_mem' := by
        intro c z h r s
        simp only [LinearMap.smul_apply, smul_eq_mul, h r s]
        ring }
  let ev (b : Fin A.dimNat → O.R) : V →ₗ[L] (Fin A.dimNat → L) :=
    { toFun := fun z i ↦ z.val (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨b, hb⟩ := O.exists_tangent_coordinates
  have hi : Function.Injective (ev b) := by
    intro x y he
    apply sub_eq_zero.mp
    have hz : ev b (x - y) = 0 := funext fun i ↦ sub_eq_zero.mpr (congrFun he i)
    exact Subtype.ext (hb (x - y).val (x - y).property fun i ↦ congrFun hz i)
  have : FiniteDimensional L V := FiniteDimensional.of_injective _ hi
  let w (Q : A.Point L) : V := ⟨(u.spec Q).linear, (u.spec Q).mul⟩
  have hsurj : Function.Surjective (ev a) := by
    have hle : Submodule.span ℚ_[p] (Set.range (logCoords u a)) ≤
        (LinearMap.range (ev a)).restrictScalars ℚ_[p] := by
      apply Submodule.span_le.mpr
      rintro _ ⟨Q, rfl⟩
      exact ⟨w Q, rfl⟩
    rw [hs] at hle
    exact fun y ↦ hle (Submodule.mem_top : y ∈ (⊤ : Submodule ℚ_[p] (Fin A.dimNat → L)))
  have hd := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    (LinearMap.finrank_le_finrank_of_surjective hsurj)
  have hinj : Function.Injective (ev a) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := L) (V := ↥V)
      (V₂ := Fin A.dimNat → L) (f := ev a) hd).mpr hsurj
  have hzero : w P = 0 := hinj (hz.trans (map_zero (ev a)).symm)
  exact funext fun r ↦ congrArg (fun z : V ↦ z.val r) hzero

section Continuity

variable [IsUltrametricDist L] [CharZero L] {p : ℕ}

/-- The logarithm on every regular function is continuous, by the Leibniz rule
and continuity on generators. -/
theorem continuous_log_apply {s : Finset O.R} (hs : Algebra.adjoin k (s : Set O.R) = ⊤)
    (hp : p.Prime) (hv : ‖(p : L)‖ < 1) (u : O.Logarithm L) (r : O.R) :
    Continuous[chartTopology O s L hs, inferInstance] (fun P ↦ u.log P r) := by
  let _ := chartTopology O s L hs
  have hr : r ∈ Algebra.adjoin k (s : Set O.R) := by simp [hs]
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    exact (continuous_apply (⟨r, hr⟩ : s)).comp (continuous_logOn hs hp hv u)
  | algebraMap c =>
    simp_rw [fun P ↦ (u.spec P).on_scalars c]
    exact continuous_const
  | add r t _ _ ih ih' =>
    simp_rw [fun P ↦ (u.spec P).add r t]
    exact ih.add ih'
  | mul r t _ _ ih ih' =>
    simp_rw [fun P ↦ (u.spec P).mul r t]
    exact (ih.mul continuous_const).add (continuous_const.mul ih')

/-- The coordinate tuple in an arbitrary origin chart is continuous for the
fixed topology on points. Its kernel is trivial on a small open subgroup if
the tuple spans the expected number of dimensions. -/
theorem exists_injective_restriction (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    [ProperSpace L] (hv : ‖(p : L)‖ < 1) (u : O.Logarithm L) (a : Fin A.dimNat → O.R)
    (hs : Submodule.span ℚ_[p] (Set.range (logCoords u a)) = ⊤) :
    Continuous[pointTopology A L, inferInstance] (logCoords u a) ∧
    ∃ H : AddSubgroup (A.Point L), IsOpen[pointTopology A L] (H : Set (A.Point L)) ∧
      ∀ P ∈ H, logCoords u a P = 0 → P = 0 := by
  let _ := pointTopology A L
  have hp : p.Prime := Fact.out
  obtain ⟨v⟩ := (pointChart A).exists_logarithm hp hv
  have ht := adjoin_pointGens A
  constructor
  · apply continuous_pi
    intro i
    obtain ⟨b, d, hd, he⟩ := OriginChart.exists_log_coordinate (pointChart A) O L (a i)
    have h (P : A.Point L) : logCoords u a P i = v.log P b / d :=
      (eq_div_iff hd).mpr (he (v.spec P) (u.spec P)).symm
    simp_rw [h]
    exact (continuous_log_apply ht hp hv v b).div_const d
  · obtain ⟨r, hr, hker⟩ := exists_symBall_eq_zero_of_logOn_eq_zero ht hp hv v
    refine ⟨symBallSubgroup _ _ _ hr, isOpen_symBall ht hr, fun P hP hz ↦ hker P hP ?_⟩
    have hu := log_eq_zero_of_coords_eq_zero p u a hs P hz
    funext i
    obtain ⟨b, d, hd, he⟩ := OriginChart.exists_log_coordinate O (pointChart A) L i.val
    have h := he (u.spec P) (v.spec P)
    rw [hu, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hd

end Continuity

/-- Along an affine arc with prescribed linear part, dividing the logarithms by
the parameter recovers the direction vector. We use `ℚ_p`-valued parameters
so the limit belongs to the `ℚ_p`-span. -/
theorem mem_span_of_arc (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    [CharZero L] [IsUltrametricDist L] (hv : ‖(p : L)‖ < 1)
    (u : O.Logarithm L) (a : Fin A.dimNat → O.R) (v : Fin A.dimNat → L)
    (y : L → (O.R →ₐ[k] L))
    (hbound : ∀ r : O.R, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝 (0 : L), ‖y t r - O.atZero L r‖ ≤ C * ‖t‖)
    (hd : ∀ᶠ t in 𝓝 (0 : L), ∀ i, y t (a i) - O.atZero L (a i) = t * v i)
    [FiniteDimensional ℚ_[p] L] :
    v ∈ Submodule.span ℚ_[p] (Set.range (logCoords u a)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  let s := s₀ ∪ Finset.univ.image a
  have hs : Algebra.adjoin k (s : Set O.R) = ⊤ := by
    refine eq_top_iff.mpr (hs₀ ▸ Algebra.adjoin_mono (R := k) ?_)
    exact fun r hr ↦ Finset.mem_union_left _ hr
  obtain ⟨F⟩ := scaledLaw O (Fact.out : p.Prime) hv hs
  choose B hB hb using hbound
  let C := ∑ r ∈ s, B r
  have hc : 0 ≤ C := Finset.sum_nonneg fun r _ ↦ (hB r).le
  have hn : ∀ᶠ t in 𝓝 (0 : L), Near s (O.atZero L) (y t) (C * ‖t‖) := by
    apply (eventually_all_finset s).mpr
    intro r hr
    filter_upwards [hb r] with t ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := B) (fun b _ ↦ (hB b).le) hr) (norm_nonneg t))
  let l := 𝓝[≠] (0 : ℚ_[p])
  let j := algebraMap ℚ_[p] L
  let P (t : ℚ_[p]) := O.toChart.point (y (j t))
  have hj : Tendsto j l (𝓝 0) := by
    have h := (continuous_algebraMap ℚ_[p] L).continuousAt (x := 0)
    rw [ContinuousAt, map_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℚ_[p] ↦ ‖t‖) l (𝓝 0) := by
    have h : Tendsto (fun t : ℚ_[p] ↦ t) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.norm
  have hsmall : Tendsto (fun t : ℚ_[p] ↦ C * ‖t‖) l (𝓝 0) := by
    simpa using ht.const_mul C
  have hlim : Tendsto (fun t ↦ t⁻¹ • logCoords u a (P t)) l (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using ht.const_mul (F.D * C ^ 2) :
        Tendsto (fun t : ℚ_[p] ↦ F.D * C ^ 2 * ‖t‖) l (𝓝 0))
    obtain ⟨r, hr, hrr, hdr⟩ := F.small_radius
    have hne : ∀ᶠ t in l, t ≠ 0 := eventually_mem_nhdsWithin
    filter_upwards [hne, hj.eventually hn, hj.eventually hd,
      hsmall.eventually (gt_mem_nhds hr)] with t h0 hx he hlt
    have hle : C * ‖t‖ ≤ r := le_of_lt hlt
    rw [show ‖j t‖ = ‖t‖ from norm_algebraMap' L t] at hx
    have h := F.norm_log_sub_le_of_near (mul_nonneg hc (norm_nonneg t))
      (hle.trans hrr) ((mul_le_mul_of_nonneg_left hle F.positive.le).trans hdr)
      hx (u.spec _) (show a i ∈ s from Finset.mem_union_right _ (Finset.mem_image_of_mem a
        (Finset.mem_univ _)))
    rw [he i, show j t * v i = t • v i from (Algebra.smul_def t (v i)).symm] at h
    change ‖t⁻¹ • u.log (P t) (a i) - v i‖ ≤ _
    rw [← inv_smul_smul₀ h0 (v i), ← smul_sub, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr h0)]
    exact h.trans_eq (by ring)
  exact (Submodule.span ℚ_[p] (Set.range (logCoords u a))).closed_of_finiteDimensional.mem_of_tendsto
    hlim (Eventually.of_forall fun t ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨P t, rfl⟩))

end SectionConjecture.Standard.Mattuck
