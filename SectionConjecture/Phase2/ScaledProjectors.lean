import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SectionConjecture.Phase2.HighScales
import SectionConjecture.Phase2.ScaleMap

/-!
# Compactness for scaled subgroup projections

Use rational coordinates and clear the denominators at each individual
step of §2, `prop:sequence-implies-nondensity`, of the abelian Zilber–Pink
preprint. Orthogonality in a single faithful realization gives the common
bound needed to take real limits of the coordinates.
-/

open Filter SAV
open scoped Topology

noncomputable section

namespace SectionConjecture.Phase2

open AV

variable {k : Type} [Field k] {G : AbVar k} {m : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A rational projector onto a specified abelian subvariety, in coordinates
relative to a finite family of integral endomorphisms. Clear denominators in
both defining properties of the projector. See §2, `lemma:real-calculus`. -/
def ProjectsOnto (E : Fin m → (G.Point k →+ G.Point k))
    (z : Fin m → ℝ) (B : Subvariety G) : Prop :=
  ∃ (N : ℕ) (u : Fin m → ℤ), 0 < N ∧ (∀ a, z a = (u a : ℝ) / N) ∧
    (∀ y : G.Point k, ∑ a, u a • E a y ∈ B.points) ∧
    ∀ y ∈ B.points, ∑ a, u a • E a y = N • y

/-- Rational projectors with bounded image dimension. Taking the closure of
this set allows real projectors in `eq:initial-limit-projector`. -/
def projectorCoefficients (E : Fin m → (G.Point k →+ G.Point k)) (d : ℕ) : Set (Fin m → ℝ) :=
  {z | ∃ B : Subvariety G, B.dim ≤ d ∧ ProjectsOnto E z B}

/-- In height space a rational projector fixes points in the division hull,
since torsion is killed. -/
theorem ProjectsOnto.fixed {E : Fin m → (G.Point k →+ G.Point k)}
    {z : Fin m → ℝ} {B : Subvariety G} (hz : ProjectsOnto E z B)
    (h : G.Point k →+ V) {y : G.Point k} (hy : B.inDivisionHull y) :
    h y = ∑ a, z a • h (E a y) := by
  obtain ⟨N, u, hN, hz, -, he⟩ := hz
  let f : G.Point k →+ G.Point k := ∑ a, u a • E a
  have hf (x : G.Point k) : f x = ∑ a, u a • E a x := by
    simp only [f, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
  have hfix := B.eq_of_inDivisionHull (h.comp f) (N • h) (by
    intro x hx
    rw [AddMonoidHom.comp_apply, hf, he x hx, map_nsmul, AddMonoidHom.smul_apply]) hy
  rw [AddMonoidHom.comp_apply, hf, map_sum, AddMonoidHom.smul_apply] at hfix
  apply smul_right_injective V (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)
  change (N : ℝ) • h y = (N : ℝ) • ∑ a, z a • h (E a y)
  rw [Nat.cast_smul_eq_nsmul, ← hfix, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, hz, smul_smul, mul_div_cancel₀ _ (by exact_mod_cast hN.ne'),
    Int.cast_smul_eq_zsmul]

/-- Preimages of orthogonal projections under a fixed injective linear map
have uniformly bounded coordinates. -/
theorem exists_coordinate_bound_of_starProjection {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : (Fin m → ℝ) →ₗ[ℝ] (W →L[ℝ] W)) (hL : Function.Injective L) :
    ∃ A : ℝ, ∀ z : Fin m → ℝ, IsStarProjection (L z) → ∀ a, |z a| ≤ A := by
  obtain ⟨K, _, hK⟩ := L.injective_iff_antilipschitz.mp hL
  refine ⟨K, fun z hz a ↦ ?_⟩
  have hb : ‖z‖ ≤ (K : ℝ) * ‖L z‖ := ZeroHomClass.bound_of_antilipschitz L hK z
  calc
    |z a| = ‖z a‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖z‖ := norm_le_pi_norm z a
    _ ≤ (K : ℝ) * ‖L z‖ := hb
    _ ≤ K := mul_le_of_le_one_right K.coe_nonneg (hz.norm_le _)

/-- The rational projectors onto all subvarieties have one coefficient bound
if their realizations are orthogonal. This supplies bounded coefficients
for the limit projector in `eq:initial-limit-projector`. -/
theorem exists_bounded_projector_coefficients {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (E : Fin m → (G.Point k →+ G.Point k))
    (L : (Fin m → ℝ) →ₗ[ℝ] (W →L[ℝ] W)) (hL : Function.Injective L)
    (h : ∀ B : Subvariety G, ∃ z, ProjectsOnto E z B ∧ IsStarProjection (L z)) :
    ∃ A : ℝ, ∀ B : Subvariety G, ∃ z, ProjectsOnto E z B ∧ ∀ a, |z a| ≤ A := by
  obtain ⟨A, hA⟩ := exists_coordinate_bound_of_starProjection L hL
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice h
  exact ⟨A, fun B ↦ ⟨z B, (hz B).1, hA (z B) (hz B).2⟩⟩

open scoped Topology in
/-- Compactness of coefficient vectors, for §2, `prop:sequence-implies-nondensity`
(passage to a limit projector, display `eq:initial-limit-projector`). If
`w n = ∑ a, ∑ b, z n a • v n a b` with uniformly bounded coefficient vectors `z n ∈ S` and
uniformly bounded vectors `v n a b`, then along a subsequence the coefficients can be replaced
by one limit `z₀ ∈ closure S`, with an error that tends to zero. -/
theorem exists_subseq_tendsto_sub_sum_smul
    {α β H : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Set (α → ℝ)) (z : ℕ → α → ℝ) (hzS : ∀ n, z n ∈ S)
    (hzb : ∃ C, ∀ n a, |z n a| ≤ C)
    (v : ℕ → α → β → H) (hvb : ∃ M, ∀ n a b, ‖v n a b‖ ≤ M)
    (w : ℕ → H) (hw : ∀ n, w n = ∑ a, ∑ b, z n a • v n a b) :
    ∃ z₀ ∈ closure S, ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n => w (u n) - ∑ a, ∑ b, z₀ a • v (u n) a b) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hzb
  obtain ⟨M, hM⟩ := hvb
  -- Bolzano–Weierstrass in the proper space `α → ℝ`. `max C 0` covers `α` empty.
  have hbdd : Bornology.IsBounded (S ∩ Metric.closedBall (0 : α → ℝ) (max C 0)) :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hmem : ∀ n, z n ∈ S ∩ Metric.closedBall (0 : α → ℝ) (max C 0) := by
    intro n
    refine ⟨hzS n, mem_closedBall_zero_iff.2 ?_⟩
    refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).2 fun a => ?_
    rw [Real.norm_eq_abs]
    exact le_max_of_le_left (hC n a)
  obtain ⟨z₀, hz₀, u, hu, hlim⟩ := tendsto_subseq_of_bounded hbdd hmem
  refine ⟨z₀, closure_mono Set.inter_subset_left hz₀, u, hu, ?_⟩
  -- Coordinatewise convergence of the coefficients.
  have hcoord : ∀ a, Tendsto (fun n => z (u n) a - z₀ a) atTop (𝓝 0) := fun a =>
    tendsto_sub_nhds_zero_iff.2 (tendsto_pi_nhds.1 hlim a)
  -- The error is a finite sum of (small scalar) • (bounded vector).
  have hdiff : ∀ n, ∑ a, ∑ b, (z (u n) a - z₀ a) • v (u n) a b
      = w (u n) - ∑ a, ∑ b, z₀ a • v (u n) a b := by
    intro n
    simp only [hw, sub_smul, Finset.sum_sub_distrib]
  have hbound : ∀ n, ‖∑ a, ∑ b, (z (u n) a - z₀ a) • v (u n) a b‖
      ≤ ∑ a, ∑ _b : β, ‖z (u n) a - z₀ a‖ * M := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM (u n) a b) (norm_nonneg _)
  have hterm : ∀ a, Tendsto (fun n => ∑ _b : β, ‖z (u n) a - z₀ a‖ * M) atTop (𝓝 0) := by
    intro a
    have h := tendsto_finsetSum (Finset.univ : Finset β)
      fun (_b : β) _ => (hcoord a).norm.mul_const M
    simpa only [norm_zero, zero_mul, Finset.sum_const_zero] using h
  have hR : Tendsto (fun n => ∑ a, ∑ _b : β, ‖z (u n) a - z₀ a‖ * M) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset α) fun a _ => hterm a
    simpa only [Finset.sum_const_zero] using h
  exact (squeeze_zero_norm hbound hR).congr hdiff

/-- A rational projector for the rescaled image fixes the normalized height
vector, for any positive integral scales. This is the finite-stage projection in
§2, `prop:sequence-implies-nondensity`. -/
theorem exists_fixed_projector_of_scales [IsAlgClosed k] {ι : Type} [Fintype ι]
    (R : ι → ℕ) (hR : ∀ l, 0 < R l) (e : ι → G.Point k →+ G.Point k)
    (he : ∀ l, Represented (e l)) (h : G.Point k →+ V)
    {d : ℕ} (E : Fin m → G.Point k →+ G.Point k) (A : ℝ)
    (hproj : ∀ B : Subvariety G, B.dim ≤ d → ∃ z, ProjectsOnto E z B ∧ ∀ a, |z a| ≤ A)
    (C : TorsionCoset G) {x : G.Point k} (hx : x ∈ C.points) (hd : C.B.dim ≤ d) :
    ∃ z ∈ projectorCoefficients E d, (∀ a, |z a| ≤ A) ∧
      (∑ l, (R l : ℝ)⁻¹ • h (e l x)) =
        ∑ a, z a • ∑ l, (R l : ℝ)⁻¹ • h (E a (e l x)) := by
  let D := ∏ l, R l
  let s : G.Point k →+ G.Point k := ∑ l, (D / R l) • e l
  have hs : Represented s :=
    Represented.sum Finset.univ (f := fun l : ι ↦ (D / R l) • e l) fun l _ ↦ (he l).nsmul _
  obtain ⟨B, hB, hy⟩ := C.exists_image_of_represented hs hd hx
  obtain ⟨z, hz, hA⟩ := hproj B hB
  refine ⟨z, ⟨B, hB, hz⟩, hA, ?_⟩
  have hleft := clear_scale_denominators R hR e h x (AddMonoidHom.id _)
  have hright (a : Fin m) := clear_scale_denominators R hR e h x (E a)
  rw [show (∑ l, (R l : ℝ)⁻¹ • h (e l x)) = (D : ℝ)⁻¹ • h (s x) from hleft]
  simp only [hright]
  change (D : ℝ)⁻¹ • h (s x) = ∑ a, z a • ((D : ℝ)⁻¹ • h (E a (s x)))
  rw [hz.fixed h hy, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _

/-- Boundedness of the normalized components suffices to take one fixed limit
projector on a subsequence in §2, `eq:initial-limit-projector`. This form applies
both with a low factor and when every scale diverges. -/
theorem exists_limit_projector_of_scales [IsAlgClosed k] {ι : Type} [Fintype ι]
    (x : ℕ → G.Point k) (h : G.Point k →+ V) (R : ℕ → ι → ℕ)
    (hR : ∀ i l, 0 < R i l) (e : ι → G.Point k →+ G.Point k) (he : ∀ l, Represented (e l))
    {d : ℕ} (E : Fin m → G.Point k →+ G.Point k) (A : ℝ)
    (hproj : ∀ B : Subvariety G, B.dim ≤ d → ∃ z, ProjectsOnto E z B ∧ ∀ a, |z a| ≤ A)
    (C : ℕ → TorsionCoset G) (hx : ∀ i, x i ∈ (C i).points) (hd : ∀ i, (C i).B.dim ≤ d)
    (hb : ∀ a, ∃ M : ℝ, ∀ i l, ‖(R i l : ℝ)⁻¹ • h (E a (e l (x i)))‖ ≤ M) :
    ∃ z ∈ closure (projectorCoefficients E d), ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n ↦ (∑ l, (R (u n) l : ℝ)⁻¹ • h (e l (x (u n)))) -
        ∑ a, z a • ∑ l, (R (u n) l : ℝ)⁻¹ • h (E a (e l (x (u n)))))
        atTop (𝓝 0) := by
  choose z hz hzA hef using fun i ↦
    exists_fixed_projector_of_scales (R i) (hR i) e he h E A hproj (C i) (hx i) (hd i)
  choose M hM using hb
  have hbound : ∃ L, ∀ i a l, ‖(R i l : ℝ)⁻¹ • h (E a (e l (x i)))‖ ≤ L := by
    obtain ⟨L, hL⟩ := (Set.finite_range M).bddAbove
    exact ⟨L, fun i a l ↦ (hM a i l).trans (hL (Set.mem_range_self a))⟩
  simp only [Finset.smul_sum] at hef ⊢
  exact exists_subseq_tendsto_sub_sum_smul _ z hz ⟨A, hzA⟩
    (fun i a l ↦ (R i l : ℝ)⁻¹ • h (E a (e l (x i)))) hbound
    (fun i ↦ ∑ l, (R i l : ℝ)⁻¹ • h (e l (x i))) hef

/-- The rational projector for the rescaled image acts exactly on the
normalized height vector (§2, `prop:sequence-implies-nondensity`). -/
theorem HighScales.exists_fixed_projector [IsAlgClosed k]
    {x : ℕ → G.Point k} {h : G.Point k →+ V} (S : HighScales x h)
    {d : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (A : ℝ)
    (hproj : ∀ B : Subvariety G, B.dim ≤ d → ∃ z, ProjectsOnto E z B ∧ ∀ a, |z a| ≤ A)
    (i : ℕ) (C : TorsionCoset G) (hx : x i ∈ C.points) (hd : C.B.dim ≤ d) :
    ∃ z ∈ projectorCoefficients E d, (∀ a, |z a| ≤ A) ∧
      S.normalized i (AddMonoidHom.id _) = ∑ a, z a • S.normalized i (E a) := by
  simpa only [HighScales.normalized, AddMonoidHom.id_apply] using
    exists_fixed_projector_of_scales (S.R i) (S.one i) S.e S.represented h E A hproj C hx hd

/-- Take one fixed real projector along a subsequence in the all-high case
of §2, `eq:initial-limit-projector`. Upper height bounds are needed only
for the finitely many endomorphisms used to express the projectors. -/
theorem HighScales.exists_limit_projector [IsAlgClosed k]
    {x : ℕ → G.Point k} {h : G.Point k →+ V} (S : HighScales x h)
    {d : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (A : ℝ)
    (hproj : ∀ B : Subvariety G, B.dim ≤ d → ∃ z, ProjectsOnto E z B ∧ ∀ a, |z a| ≤ A)
    (C : ℕ → TorsionCoset G) (hx : ∀ i, x i ∈ (C i).points) (hd : ∀ i, (C i).B.dim ≤ d) :
    ∃ z ∈ closure (projectorCoefficients E d), ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n => S.normalized (u n) (AddMonoidHom.id _) -
        ∑ a, z a • S.normalized (u n) (E a)) atTop (𝓝 0) := by
  simpa only [HighScales.normalized, AddMonoidHom.id_apply] using
    exists_limit_projector_of_scales x h S.R S.one S.e S.represented E A hproj C hx hd
      (fun a ↦ S.bounded (E a) (hE a))

end SectionConjecture.Phase2
