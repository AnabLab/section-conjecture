import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData
import OAI.NumberTheory.Transcendence.Schanuel.Places.Generic
import OAI.NumberTheory.Transcendence.Schanuel.Places.JointMean
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# One profile for the retained complex prices

Section 23.8 and addendum Supplement 4. Convert the arithmetic support bounds
into samples for the complex GHZ construction. The argument follows
`openai/math` (Apache-2.0), revision `25d68c071b4859f800ddbe07a3d51f37830104d2`,
`lean/OAI/NumberTheory/Transcendence/Schanuel/Places/Global.lean`. Here a single
orbit span lemma handles both inequalities at arbitrary temperature. The same
generic profile works independently of temperature and embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds ExactCosts Schanuel
open Schanuel.ThermalPrice Schanuel.Places Schanuel.Places.Coupling
open Tensor Tensor.Flat Filter Topology Arith
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {t : ℝ} {P : Thermal t} {w v : Profile} {σ : Arch}

/-- Extend an arithmetic embedding to the ambient complex field. -/
private theorem liftEmbedding (f : qbar →+* ℂ) : ∃ a : Arch, ∀ x : qbar, a x = f x := by
  apply Fields.exists_extend f.toRatAlgHom
  exact Or.inl (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)

/-- Express the bounds on algebraic entries in the coordinates of the bench.
Both embeddings need to be lifted since the bench may use any inclusion. -/
theorem algebraic_bounds {B : ConicProfile qbar} {s : qbar →+* ℂ}
    (h : PriceBounds B none s P) : ∃ g : Arch, ProfileBound P B.z g alpha := by
  obtain ⟨a, ha⟩ := liftEmbedding B.incl
  obtain ⟨d, hd⟩ := liftEmbedding s
  let g := d * a.symm
  have pullback (z : ℂ) (hz : z ∈ alpha) : ∃ y : qbar, B.incl y = z ∧ s y = g z := by
    let y : qbar := ⟨a.symm z, map_alpha a.symm hz⟩
    exact ⟨y, (ha y).symm.trans (a.apply_symm_apply z), (hd y).symm⟩
  refine ⟨g, ?_, ?_⟩
  · intro X _ _ L x hx
    choose y hy ey using fun i => pullback (x i) (hx i)
    have H := h.upper L y
    change P.ρ L (s ∘ y) ≤ B.z.ρ L (B.incl ∘ y) * eu (s ∘ y) ^ t at H
    rwa [show s ∘ y = g ∘ x from funext ey, show B.incl ∘ y = x from funext hy] at H
  · intro X Y _ _ _ _ L R M hM b hop u
    choose N hN eN using fun i j => pullback (M i j) (hM i j)
    let A : Matrix X Y qbar := Matrix.of N
    have E : A.map s = M.map g := Matrix.ext eN
    have D : B.incl ∘ vec A = vec M := funext fun p => hN p.1 p.2
    have H := h.kernel L R A u
    change P.ρ L (A.map s *ᵥ u) ≤
      B.z.ρ (L.prod R) (B.incl ∘ vec A) * ‖A.map s‖ ^ t * P.ρ R u at H
    rw [E, D] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) ((op_iff ..).mp hop) P.tpos.le)
        (B.z.nonneg ..)) (P.nonneg ..))

/-- A continuous inequality on algebraic tensors extends along the orbit span.
The numerator and the multiplier may vary with the tensor power, so this
applies both to a price and to its kernel bound. -/
private theorem over_powers {X : Type} [Finite X] [Nonempty X] (hv : Generic w v)
    (g : Arch) (L : Layout Plane X) (x : X → ℂ) {z c : ℝ} (hc : 0 ≤ c)
    (powers : ∀ n : ℕ, ∃ F G : ((Fin n → X) → ℂ) → ℝ,
      Continuous F ∧ Continuous G ∧ (∀ u, 0 ≤ G u) ∧
      F (tpow (g ∘ x) n) = z ^ n ∧ G (tpow (g ∘ x) n) ≤ c ^ n ∧
      ∀ y, (∀ i, y i ∈ alpha) → F (g ∘ y) ≤ w.ρ (L.pow n) y * G (g ∘ y)) :
    z ≤ v.ρ L x * c := by
  have lim : Tendsto (fun a => a * c) (𝓝[>] (v.ρ L x)) (𝓝 (v.ρ L x * c)) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds).mul_const c
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n, hn, pay⟩ := hv.pay L x ha
  obtain ⟨F, G, hF, hG, pos, eq, bound, alg⟩ := powers n
  have an : 0 ≤ a := (v.nonneg L x).trans (le_of_lt ha)
  apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg an hc)
  rw [mul_pow, ← eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (pow_nonneg an n))
  rw [← map_pow_tensor]
  let S := {u | F u ≤ a ^ n * G u}
  have closed : IsClosed S := isClosed_le hF (continuous_const.mul hG)
  apply closure_minimal _ closed (dense_hull g (tpow x n))
  rintro _ ⟨y, ⟨hy, hya⟩, rfl⟩
  exact (alg y hya).trans (mul_le_mul_of_nonneg_right (pay y hy) (pos _))

/-- In the kernel inequality we take tensor powers of the matrix and
the input vector simultaneously. The operator bound is multiplicative. -/
private theorem kernel_over_powers (hv : Generic w v) (hp : ProfileBound P w σ alpha)
    {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (L : Layout Plane X) (R : Layout Plane Y) (M : Matrix X Y ℂ)
    {b : ℝ} (hop : Op (M.map σ) b) (u : Y → ℂ) :
    P.ρ L (M.map σ *ᵥ u) ≤ v.ρ (L.prod R) (vec M) * b ^ t * P.ρ R u := by
  rw [mul_assoc]
  apply over_powers hv σ (L.prod R) (vec M)
    (mul_nonneg (Real.rpow_nonneg hop.1 _) (P.nonneg ..))
  intro n
  let A (y : (Fin n → X × Y) → ℂ) : Matrix (Fin n → X) (Fin n → Y) ℂ :=
    Matrix.of fun i j => y (fun k => (i k, j k))
  have ca : Continuous A := by unfold A; fun_prop
  let U := tpow u n
  let N := A (tpow (σ ∘ vec M) n)
  have act : N *ᵥ U = tpow (M.map σ *ᵥ u) n := by
    funext i
    simp [N, A, U, Matrix.mulVec, dotProduct, vec, Fintype.prod_sum,
      Finset.prod_mul_distrib]
  have op : Op N (b ^ n) := by
    simpa using! Op.pi (fun _ : Fin n => hop)
  refine ⟨fun y => P.ρ (L.pow n) (A y *ᵥ U), fun y => ‖A y‖ ^ t * P.ρ (R.pow n) U,
    (P.continuous _).comp (ca.matrix_mulVec continuous_const),
    (ca.norm.rpow_const (fun _ => .inr P.tpos.le)).mul continuous_const,
    fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (P.nonneg ..), ?_, ?_, ?_⟩
  · change P.ρ (L.pow n) (N *ᵥ U) = _
    rw [act, P.pow]
  · change ‖N‖ ^ t * P.ρ (R.pow n) (tpow u n) ≤ _
    rw [P.pow, mul_pow, Real.rpow_pow_comm hop.1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) ((op_iff ..).mp op) P.tpos.le)
      (pow_nonneg (P.nonneg ..) _)
  · intro y hy
    have H := hp.kernel (L.pow n) (R.pow n) (M := A y)
      (fun i j => hy (fun k => (i k, j k))) (Op.norm _) U
    have pull : w.ρ ((L.pow n).prod (R.pow n)) (vec (A y)) ≤ w.ρ ((L.prod R).pow n) y :=
      w.pull (f := fun p k => (p.1 k, p.2 k))
        (fun _ _ _ h k => ⟨h.1 k, h.2 k⟩) (fun _ => rfl)
    rw [mul_assoc] at H
    exact H.trans (mul_le_mul_of_nonneg_right pull
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (P.nonneg ..)))

/-- Extend both local inequalities to the full complex coefficient field
without changing the price or the embedding. -/
theorem complex_bounds (hv : Generic w v) (hp : ProfileBound P w σ alpha) :
    ProfileBound P v σ ⊤ := by
  constructor
  · intro X _ _ L x _
    apply over_powers hv σ L x (Real.rpow_nonneg (eu_nonneg _) _)
    intro n
    refine ⟨P.ρ (L.pow n), fun y => eu y ^ t, P.continuous _,
      continuous_eu.rpow_const (fun _ => .inr P.tpos.le),
      fun y => Real.rpow_nonneg (eu_nonneg y) _, P.pow _ _ _, ?_,
      fun _ hy => hp.upper _ hy⟩
    change eu (tpow (σ ∘ x) n) ^ t ≤ _
    rw [eu_tpow, Real.rpow_pow_comm (eu_nonneg _)]
  · intro X Y _ _ _ _ L R M _ b hop u
    exact kernel_over_powers hv hp L R M hop u

/-- The sampling field of the complex GHZ system for a family from one
arithmetic bench. The price bounds may use a different embedding at each
index and the temperatures need not be constant. -/
theorem sampled_of_priceBounds {ι : Type} {t : ι → ℝ} {B : ConicProfile qbar}
    {p : ∀ i, Thermal (t i)} (h : ∀ i, ∃ s, PriceBounds B none s (p i)) :
    ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
      ∀ i, ∃ sample : Places.Sample v (t i), sample.P = p i := by
  obtain ⟨v, hv⟩ := generic (w := B.z) ⟨B.tight, B.conic⟩
  refine ⟨v, hv.tight, hv.conic, fun i => ?_⟩
  obtain ⟨s, hs⟩ := h i
  obtain ⟨g, hg⟩ := algebraic_bounds hs
  exact ⟨⟨g, p i, complex_bounds hv hg⟩, rfl⟩

end
end SectionConjecture.LogBound.LeafLinks
