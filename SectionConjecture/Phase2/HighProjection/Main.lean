import Mathlib.Analysis.Normed.Module.FiniteDimension
import SectionConjecture.Phase2.HighProjection.Matrix
import SectionConjecture.Phase2.HighProjection.Step
import SectionConjecture.Phase2.ScaledProjectors

/-!
# The projection reduction

`lemma:projection` in §3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026). The
initial state of the quotient construction comes from the limiting projector: its rank is at
most the common bound for the rational projectors, since rank is lower semicontinuous. In the
final state discard the factors on which the distinguished subgroup has become trivial, and take
the complementary matrix of the projected limiting projector.
-/

open SAV CategoryTheory AlgebraicGeometry Filter
open scoped Topology

namespace SectionConjecture.Phase2.HighProjection

open AV

noncomputable section

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A bound for the rank of a linear combination persists on the closure. -/
theorem finrank_range_le_of_mem_closure {m d : ℕ} (T : Fin m → Module.End ℂ V)
    {S : Set (Fin m → ℝ)}
    (hS : ∀ z ∈ S, Module.finrank ℂ (LinearMap.range (∑ a, (z a : ℂ) • T a)) ≤ d)
    {z : Fin m → ℝ} (hz : z ∈ closure S) :
    Module.finrank ℂ (LinearMap.range (∑ a, (z a : ℂ) • T a)) ≤ d := by
  let W := Fin (Module.finrank ℂ V) → ℂ
  let φ : V ≃ₗ[ℂ] W := (Module.finBasis ℂ V).equivFun
  let T' (a : Fin m) : W →L[ℂ] W := LinearMap.toContinuousLinearMap (φ.conj (T a))
  let P (z : Fin m → ℝ) : W →L[ℂ] W := ∑ a, (z a : ℂ) • T' a
  have hPc : Continuous P := continuous_finsetSum _ fun a _ =>
    (Complex.continuous_ofReal.comp (continuous_apply a)).smul continuous_const
  have hP (z : Fin m → ℝ) : ((P z : W →L[ℂ] W) : W →ₗ[ℂ] W) = φ.conj (∑ a, (z a : ℂ) • T a) := by
    simp only [P, T', map_sum, map_smul, ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.coe_toContinuousLinearMap]
  have hrk (M : Module.End ℂ V) : Module.finrank ℂ (LinearMap.range (φ.conj M)) =
      Module.finrank ℂ (LinearMap.range M) := by
    rw [LinearEquiv.conj_apply, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq φ _
  have hcl : IsClosed {z | ¬ ((d + 1 : ℕ) : Cardinal) ≤ ((P z : W →L[ℂ] W) : W →ₗ[ℂ] W).rank} :=
    ((isOpen_setOfPred_nat_le_rank (d + 1)).preimage hPc).isClosed_compl
  have hiff (z : Fin m → ℝ) :
      ¬ ((d + 1 : ℕ) : Cardinal) ≤ ((P z : W →L[ℂ] W) : W →ₗ[ℂ] W).rank ↔
        Module.finrank ℂ (LinearMap.range (∑ a, (z a : ℂ) • T a)) ≤ d := by
    rw [← hrk, ← hP, LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
    omega
  exact (hiff z).mp (closure_minimal (fun z hz => (hiff z).mpr (hS z hz)) hcl hz)

omit [FiniteDimensional ℂ V] in
/-- The dimension of a product of subspaces. -/
theorem finrank_pi_submodule [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    (p : ι → Submodule ℂ V) :
    Module.finrank ℂ (Submodule.pi Set.univ p : Submodule ℂ (ι → V)) =
      ∑ l, Module.finrank ℂ (p l) := by
  let f : (∀ l, p l) →ₗ[ℂ] (ι → V) := LinearMap.pi fun l => (p l).subtype ∘ₗ LinearMap.proj l
  have hf : Function.Injective f := fun v w h => funext fun l => Subtype.ext (congrFun h l)
  have hr : LinearMap.range f = Submodule.pi Set.univ p := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ l -
      exact (w l).2
    · exact fun h => ⟨fun l => ⟨v l, h l (Set.mem_univ l)⟩, rfl⟩
  rw [← hr, LinearMap.finrank_range_of_inj hf, Module.finrank_pi_fintype]

/-- If the sum of a family is invertible, the ranks add up to at least the dimension. -/
theorem finrank_le_sum_rank {ι : Type*} [Fintype ι] (f : ι → Module.End ℂ V) {c : ℂ} (hc : c ≠ 0)
    (h : ∑ l, f l = c • 1) :
    Module.finrank ℂ V ≤ ∑ l, Module.finrank ℂ (LinearMap.range (f l)) := by
  rw [← finrank_pi_submodule]
  let g : V →ₗ[ℂ] (Submodule.pi Set.univ fun l => LinearMap.range (f l) : Submodule ℂ (ι → V)) :=
    (LinearMap.pi f).codRestrict _ fun v l _ => ⟨v, rfl⟩
  refine LinearMap.finrank_le_finrank_of_injective (f := g) fun v w hvw => ?_
  have h1 (l) : f l v = f l w := congrFun (congrArg Subtype.val hvw) l
  have h2 : c • v = c • w := by
    have h3 (x : V) : c • x = ∑ l, f l x := by
      rw [← LinearMap.sum_apply, h, LinearMap.smul_apply, Module.End.one_apply]
    rw [h3, h3]
    exact Finset.sum_congr rfl fun l _ => h1 l
  exact smul_right_injective V hc h2

end Linear

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k}

/-- The rank of the limiting projector on the Lie algebra. -/
theorem finrank_projector_le {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : LieRep G V) {m d : ℕ} (E : Fin m → endRing G) {z : Fin m → ℝ}
    (hz : z ∈ closure (projectorCoefficients (fun a => hom (E a)) d)) :
    Module.finrank ℂ (LinearMap.range (∑ a, (z a : ℂ) • R.D (E a))) ≤ d := by
  refine finrank_range_le_of_mem_closure _ ?_ hz
  rintro z ⟨B, hB, N, u, hN, hzu, hmem, -⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let f : endRing G := ∑ a, u a • E a
  have hf (p : G.Point k) : hom f p = ∑ a, u a • hom (E a) p := by
    let ev : endRing G →+ G.Point k :=
      { toFun := fun x => hom x p, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev f = ∑ a, u a • ev (E a)
    simp only [f, map_sum, map_zsmul]
  have hP : ∑ a, (z a : ℂ) • R.D (E a) = (N : ℂ)⁻¹ • R.D f := by
    simp only [f, map_sum, map_zsmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hzu, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  have hirr : IrreducibleSpace G.sch.left :=
    inferInstanceAs (IrreducibleSpace G.toTC.toScheme)
  have hi := isIrreducible_act (rep f) (IrreducibleSpace.isIrreducible_univ G.sch.left)
  rw [hP, LinearMap.range_smul _ _ (inv_ne_zero hN0)]
  change R.rk f ≤ d
  rw [← R.dimN_act_eq, dimN_le_iff hi]
  refine le_trans ?_ hB
  refine (Topology.IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le
  refine closed_subset_of_points (act_isClosedMap (rep f) _ isClosed_univ) B.closed fun p hp => ?_
  obtain ⟨a, -, rfl⟩ := (mem_act (rep f) isClosed_univ).mp hp
  rw [← Subvariety.mem_points B, hf]
  exact hmem a

/-- **Projection reduction** (`lemma:projection`), on the endomorphism ring. The surviving
factors are listed by `κ`. The last two statements are the exclusion property for the
complementary matrix `∑ c, w c • F c` and the relation that annihilates the projected limiting
projector. -/
theorem exists_projection [CharZero k] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (R : LieRep G V) (hreg : RegularEnd G)
    [Module.Finite ℤ (endRing G)] {s : ℕ} (e : Fin s → endRing G) {n : ℕ} (hn : 0 < n)
    (hsum : ∑ l, e l = n • 1)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (μ : Fin s → ℕ) (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (hfib : ∀ᶠ i in atTop, ∀ l, ∀ K ⊆ Y l, IsClosed K → IsIrreducible K → image (y i l) ∈ K →
      (∀ p, image p ∈ K → ∃ t, p - y i l = hom (e l) t) → dimN K ≤ μ l)
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → endRing G) (z : Fin m → ℝ)
    (hz : z ∈ closure (projectorCoefficients (fun a => hom (E a)) d)) :
    ∃ (t : ℕ) (_ : Nonempty (Fin t)) (κ : Fin t → Fin s) (u : ℕ → ℕ) (π : Fin t → endRing G)
      (Y' : Fin t → Set G.sch.left) (r : ℕ) (F : Fin r → Fin t → Fin t → endRing G)
      (w : Fin r → ℝ),
      StrictMono κ ∧ StrictMono u ∧ (∀ j, π j * e (κ j) ≠ 0) ∧
      (∀ l, IsClosed (Y' l)) ∧ (∀ l, IsIrreducible (Y' l)) ∧
      (∀ i l, image (hom (π l) (y (u i) (κ l))) ∈ Y' l) ∧
      (∀ B : Fin t → endRing G, (∃ j, B j ≠ 0) → ∀ᶠ i in atTop, ∀ Z : Fin t → Set G.sch.left,
        (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧
          image (hom (π l) (y (u i) (κ l))) ∈ Z l ∧ Z l ⊆ Y' l ∧
          ∀ p, image p ∈ Z l → ∃ q, p - hom (π l) (y (u i) (κ l)) = hom (B l) q) →
        ∑ l, dimN (Z l) < Module.finrank ℂ (Submodule.span ℂ (Set.range
          fun (x : Fin t → V) (l : Fin t) =>
            ∑ c, ∑ j, (w c : ℂ) • R.D (F c l j * B j) (x j)))) ∧
      ∀ {T : Type} [AddCommGroup T] [Module ℝ T] (g : endRing G →+ T) (l : Fin t),
        ∑ j, ∑ b, ∑ c, (w c * z b) • g (F c l j * (π j * e (κ j) * E b)) = 0 := by
  classical
  let P : Module.End ℂ V := ∑ a, (z a : ℂ) • R.D (E a)
  have hP : Module.finrank ℂ (LinearMap.range P) ≤ d := finrank_projector_le R E hz
  have hdim : d + ∑ l, μ l < Module.finrank ℂ V := by
    rw [← R.finrank_eq] at hd
    exact_mod_cast hd
  have hrk : Module.finrank ℂ V ≤ ∑ l, R.rk (e l) := by
    refine finrank_le_sum_rank (fun l => R.D (e l)) (Nat.cast_ne_zero.mpr hn.ne') ?_
    rw [← map_sum, hsum, map_nsmul, map_one, Nat.cast_smul_eq_nsmul]
  let σ₀ : State R e P y :=
    { π := fun _ => 1
      Y := Y
      m := μ
      u := id
      strictMono := strictMono_id
      isClosed := hYc
      isIrreducible := hYi
      mem := hy
      lift := fun l p _ => ⟨p, rfl⟩
      fib := by
        filter_upwards [hfib] with i hi l K hK hKc hKi hyK hKe
        refine hi l K hK hKc hKi hyK fun p hp => ?_
        obtain ⟨t, ht⟩ := hKe p hp
        exact ⟨t, by rw [← one_mul (e l)]; exact ht⟩
      codim := by
        have h1 : Module.finrank ℂ (space R e P fun _ => 1) ≤ Module.finrank ℂ (LinearMap.range P) := by
          have : space R e P (fun _ => 1) =
              (LinearMap.range P).map (LinearMap.pi fun l => R.D (1 * e l)) := by
            unfold space
            rw [← LinearMap.range_comp]
            rfl
          rw [this]
          exact Submodule.finrank_map_le _ _
        simp only [one_mul]
        omega }
  obtain ⟨σ, hσ⟩ := σ₀.exists_excluded hreg
  -- The surviving factors.
  let J : Finset (Fin s) := Finset.univ.filter fun l => σ.π l * e l ≠ 0
  let κ : Fin J.card ↪o Fin s := J.orderEmbOfFin rfl
  have hκJ (j) : σ.π (κ j) * e (κ j) ≠ 0 :=
    (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl j)).2
  have hκr (l) (hl : l ∉ Set.range κ) : σ.π l * e l = 0 := by
    by_contra hne
    refine hl ?_
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩
  have hne : Nonempty (Fin J.card) := by
    by_contra hemp
    have h0 (l) : R.rk (σ.π l * e l) = 0 := by
      rw [hκr l fun ⟨j, _⟩ => hemp ⟨j⟩]
      unfold LieRep.rk
      rw [map_zero, LinearMap.range_zero, finrank_bot]
    have := σ.codim
    simp only [h0, Finset.sum_const_zero] at this
    omega
  obtain ⟨r, F, w, hF, hker⟩ := exists_complementary_matrix
    (fun x => by
      obtain ⟨y, N, hN, hx⟩ := hreg.exists_inverse x
      exact ⟨y, N, hN, by rw [hx, smul_mul_assoc, one_mul]⟩)
    (fun j b => σ.π (κ j) * e (κ j) * E b) z
  refine ⟨J.card, hne, κ, σ.u, fun j => σ.π (κ j), fun j => σ.Y (κ j), r, F, w, κ.strictMono,
    σ.strictMono, hκJ, fun l => σ.isClosed _, fun l => σ.isIrreducible _,
    fun i l => σ.mem i _, fun B ⟨j₀, hj₀⟩ => ?_, hF⟩
  -- Extend a direction by zero to the discarded factors.
  let B' : Fin s → endRing G := Function.extend κ B 0
  have hB' (j) : B' (κ j) = B j := κ.injective.extend_apply _ _ _
  have hB'0 (l) (hl : l ∉ Set.range κ) : B' l = 0 := Function.extend_apply' _ _ _ hl
  filter_upwards [hσ B' ⟨κ j₀, by rwa [hB']⟩] with i hi Z hZ
  let mk (l : Fin s) : G.Point k := hom (σ.π l) (y (σ.u i) l)
  let Z' : Fin s → Set G.sch.left := Function.extend κ Z fun l => {image (mk l)}
  have hZ' (j) : Z' (κ j) = Z j := κ.injective.extend_apply _ _ _
  have hZ'0 (l) (hl : l ∉ Set.range κ) : Z' l = {image (mk l)} := Function.extend_apply' _ _ _ hl
  have hviol := hi Z'
  rw [State.Violates, not_and, not_le] at hviol
  have h1 := hviol fun l => by
    by_cases hl : l ∈ Set.range κ
    · obtain ⟨j, rfl⟩ := hl
      rw [hZ', hB']
      exact hZ j
    · rw [hZ'0 l hl]
      refine ⟨isClosed_image _, isIrreducible_singleton, rfl,
        Set.singleton_subset_iff.mpr (σ.mem i l), fun p hp => ⟨0, ?_⟩⟩
      rw [image_injective hp, map_zero]
      exact sub_self _
  have hs1 : ∑ j, dimN (Z j) = ∑ l, dimN (Z' l) :=
    Fintype.sum_of_injective κ κ.injective _ _
      (fun l hl => by rw [hZ'0 l hl, dimN_singleton]) fun j => by rw [hZ']
  have hs2 : ∑ j, R.rk (B j) = ∑ l, R.rk (B' l) :=
    Fintype.sum_of_injective κ κ.injective _ _
      (fun l hl => by
        rw [hB'0 l hl]
        unfold LieRep.rk
        rw [map_zero, LinearMap.range_zero, finrank_bot]) fun j => by rw [hB']
  rw [← hs1, ← hs2] at h1
  -- The rank of the complementary matrix on the direction.
  let U : Submodule ℂ (Fin J.card → V) := Submodule.pi Set.univ fun j => LinearMap.range (R.D (B j))
  have hU : Module.finrank ℂ U = ∑ j, R.rk (B j) := finrank_pi_submodule _
  let Ψ : (Fin J.card → V) →ₗ[ℂ] (Fin J.card → V) :=
    LinearMap.pi fun l => ∑ c, ∑ j, (w c : ℂ) • (R.D (F c l j) ∘ₗ LinearMap.proj j)
  have hΨ (v : Fin J.card → V) (l) : Ψ v l = ∑ c, ∑ j, (w c : ℂ) • R.D (F c l j) (v j) := by
    simp [Ψ, LinearMap.sum_apply]
  have hspan : U.map Ψ ≤ Submodule.span ℂ (Set.range fun (x : Fin J.card → V) (l : Fin J.card) =>
      ∑ c, ∑ j, (w c : ℂ) • R.D (F c l j * B j) (x j)) := by
    rintro _ ⟨v, hv, rfl⟩
    choose x hx using fun j => hv j (Set.mem_univ j)
    refine Submodule.subset_span ⟨x, ?_⟩
    funext l
    rw [hΨ]
    simp only [map_mul, Module.End.mul_apply, hx]
  have hK : U ⊓ LinearMap.ker Ψ ≤ (space R e P σ.π ⊓ Submodule.pi Set.univ
      fun l => LinearMap.range (R.D (B' l)) : Submodule ℂ (Fin s → V)).map
        (LinearMap.funLeft ℂ V κ) := by
    rintro v ⟨hvU, hvΨ⟩
    obtain ⟨x, hx⟩ := (hker R.D v).mp fun l => by
      rw [← hΨ, LinearMap.mem_ker.mp hvΨ, Pi.zero_apply]
    have hx' (j) : v j = R.D (σ.π (κ j) * e (κ j)) (P x) := by
      rw [hx]
      simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, map_mul,
        Module.End.mul_apply]
    refine ⟨fun l => R.D (σ.π l * e l) (P x), ⟨⟨x, rfl⟩, fun l _ => ?_⟩, funext fun j => (hx' j).symm⟩
    by_cases hl : l ∈ Set.range κ
    · obtain ⟨j, rfl⟩ := hl
      change R.D (σ.π (κ j) * e (κ j)) (P x) ∈ LinearMap.range (R.D (B' (κ j)))
      rw [hB', ← hx']
      exact hvU j (Set.mem_univ j)
    · change R.D (σ.π l * e l) (P x) ∈ _
      rw [hκr l hl, map_zero]
      exact Submodule.zero_mem _
  have h2 := finrank_map_add Ψ U
  have h3 := (Submodule.finrank_mono hK).trans (Submodule.finrank_map_le _ _)
  have h4 := Submodule.finrank_mono hspan
  omega

end

end SectionConjecture.Phase2.HighProjection
