import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.Pi
import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.FiniteLocalDualityOne
import SectionConjecture.PartI.CohomologySpecialization
import SectionConjecture.Standard.CohomologyRationalization
import SectionConjecture.Standard.LocalDualityLattice
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character

/-!
# Local Tate duality in degree one for `G_L`-stable lattices

Let `L` be a nonarchimedean local field of characteristic zero, `p` a prime, and `W`, `W'`
finite dimensional continuous `ℚ_p`-representations of `G_L` with a pairing `B : W × W' → C`
into a line `C ≅ ℚ_p(1)`, nondegenerate on both sides. Then every nonzero class of `H¹(G_L, W)`
has nonzero cup product with some class of `H¹(G_L, W')`
(`exists_cup_ne_zero_of_cyclo`).

The proof works with a `G_L`-stable lattice `T = ℤ_p^d ⊆ W` (`exists_basis_norm_mat_le_one`), the
dual lattice `T' ⊆ W'` (the dual basis for `c ∘ B`), on which `g` acts by `χ(g) · A(g⁻¹)ᵀ`, and the
lattice `ℤ_p ⊆ C`. At the levels `(ℤ/p^n)^d` the pairing is `(t, w) ↦ ε_n^{t·w}` into `μ_{p^n}`,
for a compatible system of primitive roots of unity `ε_n` (`levelPair`); it is perfect, so finite
local duality applies (`eq_zero_of_forall_inv_cup_eq_zero_of_finite`).

Let `x_T ∈ H¹(G_L, T)` be an integral multiple of the class, and suppose it pairs to zero with
every class of `H¹(G_L, W')`.

* Its cup products with all integral classes vanish at all levels: they are torsion, as their
  specializations to `H²(G_L, C)` vanish, and `H²(G_L, ℤ_p(1))` has no torsion detected at the
  levels, since the transition maps multiply the invariant by `p`
  (`reduceCohomology_cycloProj_eq_zero`).
* So for every `m` some `p^{j-m} x_j` vanishes in `H¹(G_L, T/p^j)`
  (`exists_pow_smul_reduceCohomology_eq_zero`): otherwise finite duality gives at each level
  `j ≥ m` a class `y_j` whose image at level `m` pairs nontrivially with `x_m`, and a compatible
  choice of these (König's lemma) lifts to `H¹(G_L, T')` (`exists_map_eq_of_isInverseLimit`).
* So a cocycle `z` of `x_T` is, for every `m`, congruent modulo `p^m` to the coboundary of an
  element of `W`, which can be taken bounded modulo `W^{G_L}` (`exists_norm_sub_invariant_le`);
  a limit point makes `z` a coboundary in `W`, so `x_T` is torsion
  (`exists_pow_smul_eq_zero_of_forall_levelPair_cup_eq_zero`).

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §2–3.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Corollary 2.3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 7.2.6.
-/

noncomputable section

namespace SectionConjecture.Standard.LatticeLevels

open CategoryTheory TauCeti TauCeti.ContCohomology Topology Matrix

/-! ### Linear algebra over `ℚ_p` -/

section Analysis

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- **Bounded representatives modulo invariants.** For a family of matrices `M g` over `ℚ_p`,
there is a constant `C` such that every vector `v` with all `M g v - v` integral is within `C` of
a common fixed vector. Finitely many `g` cut out the fixed vectors, and the map
`v ↦ (M g v - v)_g` has a bounded inverse on a complement. -/
theorem exists_norm_sub_invariant_le {G : Type*} (M : G → Matrix (Fin d) (Fin d) ℚ_[p]) :
    ∃ C : ℝ, ∀ v : Fin d → ℚ_[p], (∀ g, ‖M g *ᵥ v - v‖ ≤ 1) →
      ∃ u, (∀ g, M g *ᵥ u = u) ∧ ‖v - u‖ ≤ C := by
  classical
  let B : G → (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] (Fin d → ℚ_[p]) := fun g ↦ (M g).mulVecLin - .id
  let K : Finset G → Submodule ℚ_[p] (Fin d → ℚ_[p]) := fun S ↦ ⨅ g ∈ S, LinearMap.ker (B g)
  have hex : ∃ k, ∃ S : Finset G, Module.finrank ℚ_[p] (K S) = k := ⟨_, ∅, rfl⟩
  obtain ⟨S, hS⟩ := Nat.find_spec hex
  have hmin (S' : Finset G) : Module.finrank ℚ_[p] (K S) ≤ Module.finrank ℚ_[p] (K S') :=
    hS ▸ Nat.find_min' hex ⟨S', rfl⟩
  have hall (g : G) : K S ≤ LinearMap.ker (B g) := by
    have hle : K (insert g S) ≤ K S :=
      iInf₂_mono' fun h hh ↦ ⟨h, Finset.mem_insert_of_mem hh, le_rfl⟩
    rw [← Submodule.eq_of_le_of_finrank_le hle (hmin _)]
    exact iInf₂_le g (Finset.mem_insert_self g S)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (K S)
  let Φ : Q →ₗ[ℚ_[p]] (S → Fin d → ℚ_[p]) := (LinearMap.pi fun g : S ↦ B g).comp Q.subtype
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    have hqK : (q : Fin d → ℚ_[p]) ∈ K S := by
      simp only [K, Submodule.mem_iInf]
      intro h hh
      exact congrFun (LinearMap.mem_ker.1 hq) ⟨h, hh⟩
    exact Subtype.ext (Submodule.disjoint_def.1 hQ.disjoint _ hqK q.2)
  let e := LinearEquiv.ofInjective Φ hinj
  let T : LinearMap.range Φ →L[ℚ_[p]] Q := LinearMap.toContinuousLinearMap e.symm.toLinearMap
  refine ⟨‖T‖, fun v hv ↦ ?_⟩
  have hvQ : v ∈ K S ⊔ Q := by
    rw [hQ.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, q, hq, rfl⟩ := Submodule.mem_sup.1 hvQ
  have hBu (g : G) : M g *ᵥ u = u := sub_eq_zero.1 (LinearMap.mem_ker.1 (hall g hu))
  refine ⟨u, hBu, ?_⟩
  have hΦ : ‖Φ ⟨q, hq⟩‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun g ↦ ?_
    have h1 : Φ ⟨q, hq⟩ g = M g *ᵥ (u + q) - (u + q) := by
      change M g *ᵥ q - q = _
      rw [Matrix.mulVec_add, hBu]
      abel
    rw [h1]
    exact hv g
  have h1 : T (e ⟨q, hq⟩) = ⟨q, hq⟩ := e.symm_apply_apply _
  calc ‖u + q - u‖ = ‖(⟨q, hq⟩ : Q)‖ := by
        rw [add_sub_cancel_left]
        rfl
    _ = ‖T (e ⟨q, hq⟩)‖ := by rw [h1]
    _ ≤ ‖T‖ * ‖e ⟨q, hq⟩‖ := T.le_opNorm _
    _ = ‖T‖ * ‖Φ ⟨q, hq⟩‖ := rfl
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hΦ (norm_nonneg T)
    _ = ‖T‖ := mul_one _

/-- **Approximate coboundaries are coboundaries.** If a bounded function `z` with values in
`ℚ_p^d` is, for every `m`, within `p^{-m}` of `g ↦ M g v - v` for some `v`, then it is of this
form. The `v` can be taken in a fixed ball (`exists_norm_sub_invariant_le`), which is compact. -/
theorem exists_eq_mulVec_sub {G : Type*} (M : G → Matrix (Fin d) (Fin d) ℚ_[p])
    (z : G → Fin d → ℚ_[p]) (hz : ∀ g, ‖z g‖ ≤ 1)
    (h : ∀ m : ℕ, ∃ v : Fin d → ℚ_[p], ∀ g, ‖z g - (M g *ᵥ v - v)‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    ∃ w, ∀ g, z g = M g *ᵥ w - w := by
  obtain ⟨C, hC⟩ := exists_norm_sub_invariant_le M
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  let S (m : ℕ) : Set (Fin d → ℚ_[p]) := Metric.closedBall 0 C ∩
    ⋂ g, {w | ‖z g - (M g *ᵥ w - w)‖ ≤ (p : ℝ) ^ (-(m : ℤ))}
  have hmono (m : ℕ) : S (m + 1) ⊆ S m := by
    refine Set.inter_subset_inter_right _ (Set.iInter_mono fun g w hw ↦ ?_)
    refine le_trans hw (zpow_le_zpow_right₀ hp1.le ?_)
    push_cast
    omega
  have hne (m : ℕ) : (S m).Nonempty := by
    obtain ⟨v, hv⟩ := h m
    have hv1 (g : G) : ‖M g *ᵥ v - v‖ ≤ 1 := by
      have e : M g *ᵥ v - v = z g - (z g - (M g *ᵥ v - v)) := by abel
      rw [e, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz g) ?_)
      rw [norm_neg]
      exact (hv g).trans (zpow_le_one_of_nonpos₀ hp1.le (by simp))
    obtain ⟨u, hu, huC⟩ := hC v hv1
    refine ⟨v - u, mem_closedBall_zero_iff.2 huC, Set.mem_iInter.2 fun g ↦ ?_⟩
    have e : M g *ᵥ (v - u) - (v - u) = M g *ᵥ v - v := by
      rw [Matrix.mulVec_sub, hu g]
      abel
    change ‖z g - (M g *ᵥ (v - u) - (v - u))‖ ≤ _
    rw [e]
    exact hv g
  have hclosed' (m : ℕ) :
      IsClosed (⋂ g, {w | ‖z g - (M g *ᵥ w - w)‖ ≤ (p : ℝ) ^ (-(m : ℤ))}) := by
    refine isClosed_iInter fun g ↦ isClosed_le (continuous_const.sub ?_).norm continuous_const
    exact (Continuous.matrix_mulVec continuous_const continuous_id).sub continuous_id
  have hclosed (m : ℕ) : IsClosed (S m) := Metric.isClosed_closedBall.inter (hclosed' m)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hmono
    hne ((isCompact_closedBall 0 C).inter_right (hclosed' 0)) hclosed
  refine ⟨w, fun g ↦ sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _)))⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖z g - (M g *ᵥ w - w)‖⁻¹ hp1
  have hwm := Set.mem_iInter.1 (Set.mem_iInter.1 hw m).2 g
  change ‖z g - (M g *ᵥ w - w)‖ ≤ _ at hwm
  rw [_root_.zpow_neg, zpow_natCast] at hwm
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by linarith) m
  rw [inv_lt_iff_one_lt_mul₀ hlt] at hm
  have h1 := mul_le_mul_of_nonneg_left hwm hpm.le
  rw [mul_inv_cancel₀ hpm.ne'] at h1
  linarith

/-- **Integral form.** If, for every `m`, some `p^{j-m} z` is a coboundary modulo `p^j` (with
`j ≥ m`), then some `p^a z` is a coboundary `g ↦ A g t - t` over `ℤ_p`. -/
theorem exists_pow_smul_eq_mulVec_sub {G : Type*} (A : G → Matrix (Fin d) (Fin d) ℤ_[p])
    (z : G → Fin d → ℤ_[p])
    (h : ∀ m : ℕ, ∃ j, m ≤ j ∧ ∃ t : Fin d → ℤ_[p], ∀ g i,
      PadicInt.toZModPow j ((p : ℤ_[p]) ^ (j - m) * z g i - (A g *ᵥ t - t) i) = 0) :
    ∃ (a : ℕ) (t : Fin d → ℤ_[p]), ∀ g, (p : ℤ_[p]) ^ a • z g = A g *ᵥ t - t := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  let ι : (Fin d → ℤ_[p]) → Fin d → ℚ_[p] := fun t i ↦ (t i : ℚ_[p])
  have hι : Function.Injective ι := fun s t hst ↦ funext fun i ↦
    Subtype.val_injective (congrFun hst i)
  let M : G → Matrix (Fin d) (Fin d) ℚ_[p] := fun g ↦ (A g).map PadicInt.Coe.ringHom
  have hM (g : G) (t : Fin d → ℤ_[p]) : ι (A g *ᵥ t) = M g *ᵥ ι t :=
    funext fun i ↦ RingHom.map_mulVec PadicInt.Coe.ringHom (A g) t i
  have hz (g : G) : ‖ι (z g)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (PadicInt.norm_le_one (z g i))
  have happ (m : ℕ) : ∃ v : Fin d → ℚ_[p], ∀ g,
      ‖ι (z g) - (M g *ᵥ v - v)‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    obtain ⟨j, hmj, t, ht⟩ := h m
    let q : ℚ_[p] := (p : ℚ_[p]) ^ (j - m)
    have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    refine ⟨q⁻¹ • ι t, fun g ↦ (pi_norm_le_iff_of_nonneg (zpow_nonneg hp0.le _)).2 fun i ↦ ?_⟩
    have hy := (PadicInt.norm_le_pow_iff_mem_span_pow _ j).2
      ((PadicInt.ker_toZModPow (p := p) j) ▸ RingHom.mem_ker.2 (ht g i))
    have e : (ι (z g) - (M g *ᵥ (q⁻¹ • ι t) - q⁻¹ • ι t)) i =
        q⁻¹ * (((p : ℤ_[p]) ^ (j - m) * z g i - (A g *ᵥ t - t) i : ℤ_[p]) : ℚ_[p]) := by
      rw [Matrix.mulVec_smul, ← hM]
      simp only [ι, q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sub,
        PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
      have h1 : (p : ℚ_[p]) ^ (j - m) * (p : ℚ_[p])⁻¹ ^ (j - m) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_pow]
      linear_combination (-(z g i : ℚ_[p])) * h1
    rw [e, norm_mul, norm_inv, PadicInt.padic_norm_e_of_padicInt]
    have hqn : ‖q‖ = (p : ℝ) ^ (-((j - m : ℕ) : ℤ)) := by
      simp only [q, norm_pow, Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]
    rw [hqn, ← _root_.zpow_neg, neg_neg]
    calc (p : ℝ) ^ ((j - m : ℕ) : ℤ) * ‖((p : ℤ_[p]) ^ (j - m) * z g i - (A g *ᵥ t - t) i)‖
        ≤ (p : ℝ) ^ ((j - m : ℕ) : ℤ) * (p : ℝ) ^ (-(j : ℤ)) :=
          mul_le_mul_of_nonneg_left hy (zpow_nonneg hp0.le _)
      _ = (p : ℝ) ^ (-(m : ℤ)) := by
          rw [← zpow_add₀ hp0.ne']
          congr 1
          push_cast [hmj]
          ring
  obtain ⟨w, hw⟩ := exists_eq_mulVec_sub M (fun g ↦ ι (z g)) hz happ
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ‖w‖ hp1
  have hpa : (0 : ℝ) < (p : ℝ) ^ a := pow_pos hp0 a
  have hwi (i : Fin d) : ‖(p : ℚ_[p]) ^ a * w i‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ hpa, mul_one]
    exact (norm_le_pi_norm w i).trans ha.le
  let t : Fin d → ℤ_[p] := fun i ↦ ⟨(p : ℚ_[p]) ^ a * w i, hwi i⟩
  have hιt : ι t = (p : ℚ_[p]) ^ a • w := rfl
  refine ⟨a, t, fun g ↦ hι ?_⟩
  have e1 : ι ((p : ℤ_[p]) ^ a • z g) = (p : ℚ_[p]) ^ a • ι (z g) := by
    funext i
    simp [ι]
  have e2 : ι (A g *ᵥ t - t) = M g *ᵥ ι t - ι t := by
    rw [← hM]
    funext i
    simp [ι]
  rw [e1, e2, hw g, hιt, Matrix.mulVec_smul, smul_sub]

end Analysis

/-! ### Reductions between levels -/

section TransTo

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}
  (A : G →ₜ* Matrix (Fin d) (Fin d) ℤ_[p])

/-- The reduction `(ℤ/p^j)^d → (ℤ/p^n)^d`, for `n ≤ j`. -/
def transToHom {n j : ℕ} (h : n ≤ j) : Level A j →+ Level A n where
  toFun v i := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) ((v : Fin d → ZMod (p ^ j)) i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem transToHom_smul {n j : ℕ} (h : n ≤ j) (g : G) (v : Level A j) :
    transToHom A h (g • v) = g • transToHom A h v := by
  funext i
  have h' := RingHom.map_mulVec (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)))
    (levelMat A j g) (v : Fin d → ZMod (p ^ j)) i
  refine h'.trans ?_
  congr 1
  ext a b
  exact congrArg (fun f : ℤ_[p] →+* ZMod (p ^ n) ↦ f (A g a b))
    (PadicInt.zmod_cast_comp_toZModPow n j h)

/-- **The reduction `(ℤ/p^j)^d → (ℤ/p^n)^d`** as a morphism of representations, for `n ≤ j`. -/
def transTo {n j : ℕ} (h : n ≤ j) : levelRep A j ⟶ levelRep A n :=
  TopRep.ofHom
    { toLinearMap := (transToHom A h).toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' g := ContinuousLinearMap.ext fun v ↦ transToHom_smul A h g v }

theorem proj_transTo {n j : ℕ} (h : n ≤ j) : proj A j ≫ transTo A h = proj A n := by
  ext v
  funext i
  exact PadicInt.cast_toZModPow n j h (v i)

theorem trans_transTo {n j : ℕ} (h : n ≤ j) :
    trans A j ≫ transTo A h = transTo A (h.trans j.le_succ) := by
  ext v
  funext i
  exact RingHom.congr_fun (ZMod.castHom_comp (pow_dvd_pow p h) (pow_dvd_pow p j.le_succ))
    ((v : Fin d → ZMod (p ^ (j + 1))) i)

theorem transTo_refl (n : ℕ) : transTo A (le_refl n) = 𝟙 _ := by
  ext v
  funext i
  exact ZMod.cast_id _ _

end TransTo

/-! ### Roots of unity -/

section Roots

variable (L : Type) [Field L] [CharZero L] (p : ℕ) [Fact p.Prime]

/-- A primitive `p^n`-th root of unity has a `p`-th root that is a primitive `p^{n+1}`-th root
of unity. -/
theorem exists_pow_eq_isPrimitiveRoot (n : ℕ) {ζ : AlgebraicClosure L}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    ∃ η : AlgebraicClosure L, IsPrimitiveRoot η (p ^ (n + 1)) ∧ η ^ p = ζ := by
  have hp := (Fact.out : p.Prime)
  rcases n with _ | n
  · obtain ⟨η, hη⟩ := exists_isPrimitiveRoot (L := L) p 1
    rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hζ
    refine ⟨η, hη, ?_⟩
    rw [hζ]
    simpa using hη.pow_eq_one
  · obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ζ hp.pos
    refine ⟨η, ?_, hη⟩
    have h1 : η ^ p ^ (n + 1 + 1) = 1 := by
      rw [pow_succ', pow_mul, hη]
      exact hζ.pow_eq_one
    rw [IsPrimitiveRoot.iff_orderOf]
    obtain ⟨i, hi, hie⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one h1)
    rw [hie]
    refine congrArg _ (le_antisymm hi (not_lt.1 fun hlt ↦ ?_))
    have h2 : η ^ p ^ (n + 1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.1 (hie ▸ pow_dvd_pow p (Nat.lt_succ_iff.1 hlt))
    have h3 : ζ ^ p ^ n = 1 := by
      rw [← hη, ← pow_mul, ← pow_succ']
      exact h2
    have h4 := (hζ.pow_eq_one_iff_dvd _).1 h3
    exact absurd (Nat.le_of_dvd (pow_pos hp.pos n) h4)
      (not_le.2 (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)))

/-- **A compatible system of primitive roots of unity**: `ε n` is a primitive `p^n`-th root of
unity and `ε (n + 1) ^ p = ε n`. -/
theorem exists_compatible_isPrimitiveRoot :
    ∃ ε : ℕ → AlgebraicClosure L, (∀ n, IsPrimitiveRoot (ε n) (p ^ n)) ∧
      ∀ n, ε (n + 1) ^ p = ε n := by
  choose f hf using fun n (ζ : {ζ : AlgebraicClosure L // IsPrimitiveRoot ζ (p ^ n)}) ↦
    exists_pow_eq_isPrimitiveRoot L p n ζ.2
  let s : (n : ℕ) → {ζ : AlgebraicClosure L // IsPrimitiveRoot ζ (p ^ n)} := fun n ↦
    Nat.rec ⟨1, by rw [pow_zero]; exact IsPrimitiveRoot.one⟩ (fun n ζ ↦ ⟨f n ζ, (hf n ζ).1⟩) n
  exact ⟨fun n ↦ (s n).1, fun n ↦ (s n).2, fun n ↦ (hf n (s n)).2⟩

variable {L p}

omit [CharZero L] [Fact p.Prime] in
theorem natCast_pow_zsmul_ofMul {n : ℕ} (ζ : rootsOfUnity (p ^ n) (AlgebraicClosure L)) :
    ((p ^ n : ℕ) : ℤ) • Additive.ofMul ζ = 0 := by
  rw [natCast_zsmul, ← ofMul_pow]
  apply Additive.toMul.injective
  exact Subtype.ext ((mem_rootsOfUnity _ _).1 ζ.2)

variable (L) in
/-- `ℤ/p^n → μ_{p^n}`, `k ↦ ζ^k`, for a `p^n`-th root of unity `ζ`. -/
def muOf {n : ℕ} (ζ : rootsOfUnity (p ^ n) (AlgebraicClosure L)) :
    ZMod (p ^ n) →+ MuCoeff L (p ^ n) :=
  ZMod.lift (p ^ n) ⟨zmultiplesHom _ (Additive.ofMul ζ), by
    rw [zmultiplesHom_apply]
    exact_mod_cast natCast_pow_zsmul_ofMul ζ⟩

omit [CharZero L] [Fact p.Prime] in
theorem muOf_natCast {n : ℕ} (ζ : rootsOfUnity (p ^ n) (AlgebraicClosure L)) (m : ℕ) :
    muOf L ζ m = m • Additive.ofMul ζ := by
  have h := ZMod.lift_coe (p ^ n) ⟨zmultiplesHom _ (Additive.ofMul ζ), by
    rw [zmultiplesHom_apply]
    exact_mod_cast natCast_pow_zsmul_ofMul ζ⟩ (m : ℤ)
  rw [Int.cast_natCast] at h
  rw [muOf, h]
  exact natCast_zsmul _ _

omit [CharZero L] in
theorem muOf_injective {n : ℕ} {ζ : rootsOfUnity (p ^ n) (AlgebraicClosure L)}
    (hζ : IsPrimitiveRoot (((ζ : (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) (p ^ n)) :
    Function.Injective (muOf L ζ) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro k hk
  rw [← ZMod.natCast_zmod_val k, muOf_natCast] at hk
  rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
  refine hζ.dvd_of_pow_eq_one _ ?_
  have h := congrArg (fun y : MuCoeff L (p ^ n) ↦
    (((Additive.toMul y : rootsOfUnity (p ^ n) (AlgebraicClosure L)) :
      (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) hk
  simpa [toMul_nsmul] using h

omit [CharZero L] in
theorem muOf_mul {n : ℕ} (ζ : rootsOfUnity (p ^ n) (AlgebraicClosure L)) (c k : ZMod (p ^ n)) :
    muOf L ζ (c * k) = c.val • muOf L ζ k := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [← nsmul_eq_mul, map_nsmul]

variable (L p)

/-- The power map `μ_{p^j} → μ_{p^n}`, `ζ ↦ ζ^{p^{j-n}}`, for `n ≤ j`. -/
def muPowTo {n j : ℕ} (h : n ≤ j) :
    rootsOfUnity (p ^ j) (AlgebraicClosure L) →* rootsOfUnity (p ^ n) (AlgebraicClosure L) where
  toFun ζ := ⟨(ζ : (AlgebraicClosure L)ˣ) ^ p ^ (j - n), by
    rw [mem_rootsOfUnity, ← pow_mul, ← pow_add, Nat.sub_add_cancel h]
    exact (mem_rootsOfUnity _ _).mp ζ.2⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' a b := Subtype.ext (mul_pow (a : (AlgebraicClosure L)ˣ) b _)

/-- **The power map `μ_{p^j} → μ_{p^n}`**, `ζ ↦ ζ^{p^{j-n}}`, as a morphism of representations of
`G_L`. -/
def muTo {n j : ℕ} (h : n ≤ j) : muRep L (p ^ j) ⟶ muRep L (p ^ n) :=
  TopRep.ofHom
    { toLinearMap := (muPowTo L p h).toAdditive.toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' σ := by
        ext ζ
        let ξ : rootsOfUnity (p ^ j) (AlgebraicClosure L) :=
          Additive.toMul (ζ : MuCoeff L (p ^ j))
        change ((((Additive.toMul ((muRep L (p ^ j)).ρ σ ζ : MuCoeff L (p ^ j)) :
            rootsOfUnity (p ^ j) (AlgebraicClosure L)) : (AlgebraicClosure L)ˣ) ^ p ^ (j - n) :
              (AlgebraicClosure L)ˣ) : AlgebraicClosure L) =
          (((Additive.toMul ((muRep L (p ^ n)).ρ σ (Additive.ofMul (muPowTo L p h ξ)) :
            MuCoeff L (p ^ n)) : rootsOfUnity (p ^ n) (AlgebraicClosure L)) :
              (AlgebraicClosure L)ˣ) : AlgebraicClosure L)
        rw [Units.val_pow_eq_pow_val]
        exact (congrArg (· ^ p ^ (j - n)) (muRep_ρ_apply σ ζ)).trans ((map_pow _ _ _).symm.trans
          ((congrArg _ (Units.val_pow_eq_pow_val _ _).symm).trans
            (muRep_ρ_apply σ (Additive.ofMul (muPowTo L p h ξ))).symm)) }

variable {L p}

omit [CharZero L] [Fact p.Prime] in
theorem muTo_hom_apply {n j : ℕ} (h : n ≤ j) (ζ : (muRep L (p ^ j)).V) :
    (muTo L p h).hom ζ = (muPowTo L p h).toAdditive ζ :=
  rfl

attribute [local instance] SectionConjecture.Standard.neZero_natCast_pow in
/-- `ζ ↦ ζ^{p^{j-n}}` followed by `μ_{p^n} ⊆ (Lˢ)ˣ` is `p^{j-n}` times the inclusion of
`μ_{p^j}`. -/
theorem muTo_comp_muToUnits {n j : ℕ} (h : n ≤ j) :
    muTo L p h ≫ muToUnits L (p ^ n) = ((p ^ (j - n) : ℕ) : ℤ) • muToUnits L (p ^ j) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro ζ
  change (muToUnits L (p ^ n)).hom ((muTo L p h).hom ζ) =
    ((p ^ (j - n) : ℕ) : ℤ) • (muToUnits L (p ^ j)).hom ζ
  rw [natCast_zsmul, muToUnits_hom_apply, muToUnits_hom_apply, muTo_hom_apply]
  change Additive.ofMul (muToUnitsHom L (p ^ n) (muPowTo L p h (Additive.toMul
    (ζ : MuCoeff L (p ^ j))))) = Additive.ofMul (muToUnitsHom L (p ^ j)
      (Additive.toMul (ζ : MuCoeff L (p ^ j))) ^ p ^ (j - n))
  exact congrArg Additive.ofMul (Units.ext (Subtype.ext rfl))

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

attribute [local instance] SectionConjecture.Standard.neZero_natCast_pow

omit [CharZero L] in
theorem inv_mu_nsmul {n : ℕ} [NeZero (n : L)] (k : ℕ) (y : continuousCohomology 2 (muRep L n)) :
    inv L n (k • y) = k • inv L n y :=
  map_nsmul (AddMonoidHom.mk' (inv L n) inv_add) k y

omit [CharZero L] in
theorem inv_mu_zero {n : ℕ} [NeZero (n : L)] : inv L n 0 = 0 :=
  map_zero (AddMonoidHom.mk' (inv L n) inv_add)

/-- The power map `μ_{p^j} → μ_{p^n}` multiplies the invariant by `p^{j-n}`. -/
theorem inv_coeffMap_muTo {n j : ℕ} (h : n ≤ j) (y : continuousCohomology 2 (muRep L (p ^ j))) :
    inv L (p ^ n) (ContinuousCohomology.coeffMap (muTo L p h) 2 y) =
      p ^ (j - n) • inv L (p ^ j) y := by
  have hs : ContinuousCohomology.coeffMap (((p ^ (j - n) : ℕ) : ℤ) • muToUnits L (p ^ j)) 2 =
      ((p ^ (j - n) : ℕ) : ℤ) • ContinuousCohomology.coeffMap (muToUnits L (p ^ j)) 2 :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ _ 2).map_smul _ _
  unfold inv
  rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp,
    muTo_comp_muToUnits, hs]
  change brInv L (((p ^ (j - n) : ℕ) : ℤ) • _) = _
  rw [natCast_zsmul]
  exact map_nsmul (AddMonoidHom.mk' (brInv L) (brInv_add L)) _ _

end Roots

/-! ### The pairings -/

section Pairing

variable {L : Type} [Field L] [CharZero L] {p : ℕ} [Fact p.Prime] {d : ℕ}
  (ε : ∀ n, rootsOfUnity (p ^ n) (AlgebraicClosure L))
  (A A' : Field.absoluteGaloisGroup L →ₜ* Matrix (Fin d) (Fin d) ℤ_[p])
  (hA' : ∀ g, A' g = (cyclo p L g : ℤ_[p]) • (A g⁻¹)ᵀ)

omit [CharZero L] in
include hA' in
theorem levelMat_eq_dualMat (n : ℕ) (g : Field.absoluteGaloisGroup L) :
    levelMat A' n g = dualMat A (cyclo p L) n g := by
  ext i j
  simp [levelMat, dualMat, hA']

/-- **The pairing `(ℤ/p^n)^d × (ℤ/p^n)^d → μ_{p^n}`**, `(t, w) ↦ ε_n^{t·w}`, between the levels of
`A` and of `A' = χ · (A⁻¹)ᵀ`. -/
def levelPair (n : ℕ) : TopPairing (levelRep A n) (levelRep A' n) (muRep L (p ^ n)) where
  bil := LinearMap.mk₂ ℤ (fun t w ↦ muOf L (ε n)
      ((t : Fin d → ZMod (p ^ n)) ⬝ᵥ (w : Fin d → ZMod (p ^ n))))
    (fun t t' w ↦ (congrArg (muOf L (ε n))
      (add_dotProduct (t : Fin d → ZMod (p ^ n)) t' w)).trans (map_add _ _ _))
    (fun c t w ↦ (congrArg (muOf L (ε n))
      (smul_dotProduct c (t : Fin d → ZMod (p ^ n)) w)).trans (map_zsmul _ _ _))
    (fun t w w' ↦ (congrArg (muOf L (ε n))
      (dotProduct_add (t : Fin d → ZMod (p ^ n)) w w')).trans (map_add _ _ _))
    (fun c t w ↦ (congrArg (muOf L (ε n))
      (dotProduct_smul c (t : Fin d → ZMod (p ^ n)) w)).trans (map_zsmul _ _ _))
  cont := continuous_of_discreteTopology
  equivariant g t w := by
    change muOf L (ε n) ((levelMat A n g *ᵥ (t : Fin d → ZMod (p ^ n))) ⬝ᵥ
      (levelMat A' n g *ᵥ (w : Fin d → ZMod (p ^ n)))) = _
    rw [levelMat_eq_dualMat A A' hA']
    refine (congrArg (muOf L (ε n)) (dotProduct_dualMat A (cyclo p L) n g t w)).trans ?_
    rw [muOf_mul, muRep_ρ_eq_nsmul]
    rfl

theorem levelPair_bil (n : ℕ) (t : levelRep A n) (w : levelRep A' n) :
    (levelPair ε A A' hA' n).bil t w =
      muOf L (ε n) ((t : Fin d → ZMod (p ^ n)) ⬝ᵥ (w : Fin d → ZMod (p ^ n))) :=
  rfl

variable {ε}
  (hε : ∀ n, IsPrimitiveRoot (((ε n : (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) (p ^ n))
include hε

theorem levelPair_left (n : ℕ) (t : levelRep A n)
    (ht : ∀ w, (levelPair ε A A' hA' n).bil t w = 0) : t = 0 := by
  have key (i : Fin d) : (t : Fin d → ZMod (p ^ n)) i = 0 := by
    have h := ht (show (levelRep A' n).V from Pi.single i 1)
    rw [levelPair_bil] at h
    have e : (t : Fin d → ZMod (p ^ n)) ⬝ᵥ Pi.single i 1 = (t : Fin d → ZMod (p ^ n)) i :=
      (dotProduct_single _ _ _).trans (mul_one _)
    exact muOf_injective (hε n) (((congrArg (muOf L (ε n)) e).symm.trans h).trans
      (map_zero _).symm)
  exact funext key

theorem levelPair_right (n : ℕ) (w : levelRep A' n)
    (hw : ∀ t, (levelPair ε A A' hA' n).bil t w = 0) : w = 0 := by
  have key (i : Fin d) : (w : Fin d → ZMod (p ^ n)) i = 0 := by
    have h := hw (show (levelRep A n).V from Pi.single i 1)
    rw [levelPair_bil] at h
    have e : Pi.single i 1 ⬝ᵥ (w : Fin d → ZMod (p ^ n)) = (w : Fin d → ZMod (p ^ n)) i :=
      (single_dotProduct _ _ _).trans (one_mul _)
    exact muOf_injective (hε n) (((congrArg (muOf L (ε n)) e).symm.trans h).trans
      (map_zero _).symm)
  exact funext key

omit hε [CharZero L] [Fact p.Prime] in
theorem muPowTo_pow (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n) (n k : ℕ) :
    ((ε (n + k) : (AlgebraicClosure L)ˣ)) ^ p ^ k = ε n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_mul]
    change ((ε ((n + k) + 1) : (AlgebraicClosure L)ˣ) ^ p) ^ p ^ k = _
    rw [hεc]
    exact ih

omit hε [CharZero L] [Fact p.Prime] in
theorem muPowTo_eps (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n) {n j : ℕ}
    (h : n ≤ j) : muPowTo L p h (ε j) = ε n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  apply Subtype.ext
  change ((ε (n + k) : (AlgebraicClosure L)ˣ)) ^ p ^ (n + k - n) = ε n
  rw [Nat.add_sub_cancel_left]
  exact muPowTo_pow hεc n k

omit hε [CharZero L] in
theorem muPowTo_muOf (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n) {n j : ℕ}
    (h : n ≤ j) (k : ZMod (p ^ j)) :
    (muPowTo L p h).toAdditive (muOf L (ε j) k) =
      muOf L (ε n) (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) k) := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero j (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ : ∃ m : ℕ, (m : ZMod (p ^ j)) = k := ⟨k.val, ZMod.natCast_zmod_val k⟩
  rw [map_natCast (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))) k, muOf_natCast, muOf_natCast,
    map_nsmul]
  change k • Additive.ofMul (muPowTo L p h (ε j)) = _
  rw [muPowTo_eps hεc]

omit hε [CharZero L] in
theorem muTo_muOf (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n) {n j : ℕ}
    (h : n ≤ j) (k : ZMod (p ^ j)) :
    (muTo L p h).hom (muOf L (ε j) k) =
      muOf L (ε n) (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) k) :=
  muPowTo_muOf hεc h k

omit hε in
/-- The power maps of `μ` are compatible with the level pairings. -/
theorem muTo_levelPair (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n) {n j : ℕ}
    (h : n ≤ j) (t : levelRep A j) (w : levelRep A' j) :
    (muTo L p h).hom ((levelPair ε A A' hA' j).bil t w) =
      (levelPair ε A A' hA' n).bil ((transTo A h).hom t) ((transTo A' h).hom w) := by
  rw [levelPair_bil, levelPair_bil, muTo_muOf hεc]
  exact congrArg (muOf L (ε n)) (RingHom.map_dotProduct _ _ _)

end Pairing

section CycloLattice

variable {L : Type} [Field L] [CharZero L] {p : ℕ} [Fact p.Prime] {d : ℕ}
  (ε : ∀ n, rootsOfUnity (p ^ n) (AlgebraicClosure L))
  (A A' : Field.absoluteGaloisGroup L →ₜ* Matrix (Fin d) (Fin d) ℤ_[p])
  (hA' : ∀ g, A' g = (cyclo p L g : ℤ_[p]) • (A g⁻¹)ᵀ)
  (AC : Field.absoluteGaloisGroup L →ₜ* Matrix (Fin 1) (Fin 1) ℤ_[p])
  (hAC : ∀ g, AC g = (cyclo p L g : ℤ_[p]) • 1)

theorem mulVec_dotProduct_smul_transpose_mulVec {M N : Matrix (Fin d) (Fin d) ℤ_[p]}
    (h : N * M = 1) (c : ℤ_[p]) (t w : Fin d → ℤ_[p]) :
    (M *ᵥ t) ⬝ᵥ ((c • Nᵀ) *ᵥ w) = c * (t ⬝ᵥ w) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, h, Matrix.one_mulVec, smul_eq_mul]

/-- `ℤ_p → μ_{p^n}`, `u ↦ ε_n^u`. -/
def cycloProjHom (n : ℕ) : (Fin 1 → ℤ_[p]) →+ MuCoeff L (p ^ n) :=
  (muOf L (ε n)).comp ((PadicInt.toZModPow n).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ 0))

include hAC in
theorem cycloProjHom_smul (n : ℕ) (g : Field.absoluteGaloisGroup L) (v : Fin 1 → ℤ_[p]) :
    cycloProjHom ε n (AC g *ᵥ v) = (muRep L (p ^ n)).ρ g (cycloProjHom ε n v) := by
  rw [show (muRep L (p ^ n)).ρ g (cycloProjHom ε n v) = _ from
    muRep_ρ_eq_nsmul p n g (cycloProjHom ε n v), hAC]
  change muOf L (ε n) (PadicInt.toZModPow n
    ((((cyclo p L g : ℤ_[p]) • (1 : Matrix (Fin 1) (Fin 1) ℤ_[p])) *ᵥ v) 0)) = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, muOf_mul]
  rfl

/-- **The projection `ℤ_p(1) → μ_{p^n}`**, `u ↦ ε_n^u`, from the lattice of `AC`. -/
def cycloProj (n : ℕ) : TopRep.restrictScalarsInt.obj (intRep AC) ⟶ muRep L (p ^ n) :=
  TopRep.ofHom
    { toLinearMap := (cycloProjHom ε n).toIntLinearMap
      cont := (continuous_of_discreteTopology (f := fun k : ZMod (p ^ n) ↦ muOf L (ε n) k)).comp
        ((PadicInt.continuous_toZModPow n).comp (continuous_apply 0))
      isIntertwining' g := ContinuousLinearMap.ext fun v ↦ cycloProjHom_smul ε AC hAC n g v }

/-- **The lattice pairing** `ℤ_p^d × ℤ_p^d → ℤ_p`, `(t, w) ↦ t·w`, from the lattice of `A` and the
lattice of `A' = χ · (A⁻¹)ᵀ` to the lattice of `AC = χ`. -/
def latPair : TopPairing (intRep A) (intRep A') (intRep AC) where
  bil := LinearMap.mk₂ ℤ_[p]
      (fun t w ↦ (fun _ ↦ (t : Fin d → ℤ_[p]) ⬝ᵥ (w : Fin d → ℤ_[p]) : Fin 1 → ℤ_[p]))
    (fun t t' w ↦ funext fun _ ↦ add_dotProduct (t : Fin d → ℤ_[p]) t' w)
    (fun c t w ↦ funext fun _ ↦ smul_dotProduct c (t : Fin d → ℤ_[p]) w)
    (fun t w w' ↦ funext fun _ ↦ dotProduct_add (t : Fin d → ℤ_[p]) w w')
    (fun c t w ↦ funext fun _ ↦ dotProduct_smul c (t : Fin d → ℤ_[p]) w)
  cont := continuous_pi fun _ ↦ by
    change Continuous fun a : (Fin d → ℤ_[p]) × (Fin d → ℤ_[p]) ↦ a.1 ⬝ᵥ a.2
    exact continuous_fst.dotProduct continuous_snd
  equivariant g t w := funext fun _ ↦ by
    change (A g *ᵥ (t : Fin d → ℤ_[p])) ⬝ᵥ (A' g *ᵥ (w : Fin d → ℤ_[p])) =
      (AC g *ᵥ fun _ ↦ (t : Fin d → ℤ_[p]) ⬝ᵥ (w : Fin d → ℤ_[p])) _
    have hinv : A g⁻¹ * A g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hA', hAC]
    refine (mulVec_dotProduct_smul_transpose_mulVec hinv _ _ _).trans ?_
    simp [Matrix.smul_mulVec]

omit [CharZero L] in
theorem latPair_bil (t : intRep A) (w : intRep A') :
    (latPair A A' hA' AC hAC).bil t w =
      (fun _ ↦ (t : Fin d → ℤ_[p]) ⬝ᵥ (w : Fin d → ℤ_[p]) : Fin 1 → ℤ_[p]) :=
  rfl

/-- The projections of the lattices are compatible with the pairings. -/
theorem cycloProj_latPair (n : ℕ) (t : TopRep.restrictScalarsInt.obj (intRep A))
    (w : TopRep.restrictScalarsInt.obj (intRep A')) :
    (cycloProj ε AC hAC n).hom ((latPair A A' hA' AC hAC).restrictScalarsInt.bil t w) =
      (levelPair ε A A' hA' n).bil ((proj A n).hom t) ((proj A' n).hom w) := by
  rw [levelPair_bil]
  change muOf L (ε n) (PadicInt.toZModPow n ((t : Fin d → ℤ_[p]) ⬝ᵥ (w : Fin d → ℤ_[p]))) = _
  exact congrArg (muOf L (ε n)) (RingHom.map_dotProduct _ _ _)

theorem cycloProj_comp_muTo (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n)
    {n j : ℕ} (h : n ≤ j) : cycloProj ε AC hAC j ≫ muTo L p h = cycloProj ε AC hAC n := by
  ext v
  change (muTo L p h).hom (muOf L (ε j) (PadicInt.toZModPow j (v 0))) =
    muOf L (ε n) (PadicInt.toZModPow n (v 0))
  rw [muTo_muOf hεc, ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ h]

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

attribute [local instance] SectionConjecture.Standard.neZero_natCast_pow

theorem inv_reduceCohomology_cycloProj
    (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n)
    (u : continuousCohomology 2 (intRep AC)) (m k : ℕ) :
    inv L (p ^ m) (reduceCohomology (cycloProj ε AC hAC m) 2 u) =
      p ^ k • inv L (p ^ (m + k)) (reduceCohomology (cycloProj ε AC hAC (m + k)) 2 u) := by
  have h := inv_coeffMap_muTo (L := L) (p := p) (Nat.le_add_right m k)
    (reduceCohomology (cycloProj ε AC hAC (m + k)) 2 u)
  rw [Nat.add_sub_cancel_left] at h
  rw [← h]
  congr 1
  change _ = ContinuousCohomology.coeffMap (muTo L p _) 2
    (ContinuousCohomology.coeffMap (cycloProj ε AC hAC (m + k)) 2 _)
  rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp,
    cycloProj_comp_muTo ε AC hAC hεc]
  rfl

/-- **`H²(G_L, ℤ_p(1))` has no torsion visible at the levels**: a class killed by a power of `p`
vanishes in every `H²(G_L, μ_{p^m})`, since the invariant at level `m` is `p^a` times the
invariant at level `m + a`. -/
theorem reduceCohomology_cycloProj_eq_zero
    (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n)
    (u : continuousCohomology 2 (intRep AC)) {a : ℕ} (hu : (p : ℤ_[p]) ^ a • u = 0) (m : ℕ) :
    reduceCohomology (cycloProj ε AC hAC m) 2 u = 0 := by
  apply inv_mu_injective L (p ^ m)
  have hu' : p ^ a • u = 0 := by
    rw [← hu, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  rw [inv_reduceCohomology_cycloProj ε AC hAC hεc u m a, inv_mu_zero, ← inv_mu_nsmul, ← map_nsmul,
    hu', map_zero, inv_mu_zero]

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The reductions of a cup product of lattice classes are the cup products of the reductions. -/
theorem reduceCohomology_cycloProj_cup (u : continuousCohomology 1 (intRep A))
    (v : continuousCohomology 1 (intRep A')) (m : ℕ) :
    reduceCohomology (cycloProj ε AC hAC m) 2 ((latPair A A' hA' AC hAC).cup 1 1 u v) =
      (levelPair ε A A' hA' m).cup 1 1 (reduceCohomology (proj A m) 1 u)
        (reduceCohomology (proj A' m) 1 v) := by
  have h := TopPairing.cup_one_one_restrictScalarsInt (latPair A A' hA' AC hAC)
    ((restrictScalarsIntEquiv _ 1).symm u) ((restrictScalarsIntEquiv _ 1).symm v)
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h
  change ContinuousCohomology.coeffMap (cycloProj ε AC hAC m) 2
    ((restrictScalarsIntEquiv _ 2).symm ((latPair A A' hA' AC hAC).cup 1 1 u v)) = _
  rw [← h, AddEquiv.symm_apply_apply]
  exact TopPairing.cup_coeffMap _ _ (proj A m) (proj A' m) (cycloProj ε AC hAC m)
    (fun t w ↦ cycloProj_latPair ε A A' hA' AC hAC m t w) 1 1 _ _

end CycloLattice

/-! ### The main argument -/

section Main

variable {L : Type} [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {p : ℕ} [Fact p.Prime] {d : ℕ}
  {ε : ∀ n, rootsOfUnity (p ^ n) (AlgebraicClosure L)}
  (A A' : Field.absoluteGaloisGroup L →ₜ* Matrix (Fin d) (Fin d) ℤ_[p])
  (hA' : ∀ g, A' g = (cyclo p L g : ℤ_[p]) • (A g⁻¹)ᵀ)

attribute [local instance] SectionConjecture.Standard.neZero_natCast_pow

omit [CharZero L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
theorem coeffMap_transTo_reduceCohomology {n j : ℕ} (h : n ≤ j)
    (u : continuousCohomology 1 (intRep A)) :
    ContinuousCohomology.coeffMap (transTo A h) 1 (reduceCohomology (proj A j) 1 u) =
      reduceCohomology (proj A n) 1 u := by
  change ContinuousCohomology.coeffMap (transTo A h) 1
      (ContinuousCohomology.coeffMap (proj A j) 1 ((restrictScalarsIntEquiv _ 1).symm u)) =
    ContinuousCohomology.coeffMap (proj A n) 1 ((restrictScalarsIntEquiv _ 1).symm u)
  rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp, proj_transTo]

variable (hε : ∀ n, IsPrimitiveRoot (((ε n : (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) (p ^ n))
  (hεc : ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n)

include hε hεc in
/-- **Level torsion from duality.** If the cup products of `u ∈ H¹(G_L, T)` with all classes of
`H¹(G_L, T')` vanish at all levels, then for every `m` some `p^{j-m} u_j` vanishes in
`H¹(G_L, T/p^j)`, for a `j ≥ m`. Otherwise finite duality at each level `j ≥ m` gives a class
of `H¹(G_L, T'/p^j)` whose image at level `m` pairs nontrivially with `u_m`; a compatible choice
of these (König's lemma) lifts to `H¹(G_L, T')`. -/
theorem exists_pow_smul_reduceCohomology_eq_zero (u : continuousCohomology 1 (intRep A))
    (hu : ∀ m (v : continuousCohomology 1 (intRep A')),
      (levelPair ε A A' hA' m).cup 1 1 (reduceCohomology (proj A m) 1 u)
        (reduceCohomology (proj A' m) 1 v) = 0) (m : ℕ) :
    ∃ j, m ≤ j ∧ p ^ (j - m) • reduceCohomology (proj A j) 1 u = 0 := by
  by_contra hne
  push Not at hne
  set x : ∀ j, continuousCohomology 1 (levelRep A j) := fun j ↦ reduceCohomology (proj A j) 1 u
    with hx
  let F : ∀ j, Set (continuousCohomology 1 (levelRep A' j)) := fun j ↦
    {y | ∀ h : m ≤ j, (levelPair ε A A' hA' m).cup 1 1 (x m)
      (ContinuousCohomology.coeffMap (transTo A' h) 1 y) ≠ 0}
  have hex (j : ℕ) : (F j).Nonempty := by
    by_cases hmj : m ≤ j
    · have : Finite (levelRep A j).V := inferInstanceAs (Finite (Level A j))
      have : Finite (levelRep A' j).V := inferInstanceAs (Finite (Level A' j))
      by_contra hall
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hall
      refine hne j hmj (eq_zero_of_forall_inv_cup_eq_zero_of_finite
        (CohomologyLimit.isSmoothDiscrete (isFiniteDiscreteRep_levelRep A j))
        (CohomologyLimit.isSmoothDiscrete (isFiniteDiscreteRep_levelRep A' j))
        (levelPair ε A A' hA' j) (levelPair_left A A' hA' hε j) (levelPair_right A A' hA' hε j)
        _ fun y ↦ ?_)
      have hy : (levelPair ε A A' hA' m).cup 1 1 (x m)
          (ContinuousCohomology.coeffMap (transTo A' hmj) 1 y) = 0 := by
        by_contra hy
        exact hall y fun h ↦ hy
      have key : ContinuousCohomology.coeffMap (muTo L p hmj) 2
          ((levelPair ε A A' hA' j).cup 1 1 (x j) y) = (levelPair ε A A' hA' m).cup 1 1 (x m)
            (ContinuousCohomology.coeffMap (transTo A' hmj) 1 y) := by
        rw [TopPairing.cup_coeffMap _ _ (transTo A hmj) (transTo A' hmj) (muTo L p hmj)
          (fun t w ↦ muTo_levelPair A A' hA' hεc hmj t w) 1 1, hx,
          coeffMap_transTo_reduceCohomology]
      have h2 := inv_coeffMap_muTo hmj ((levelPair ε A A' hA' j).cup 1 1 (x j) y)
      rw [key, hy, inv_mu_zero] at h2
      rw [map_nsmul, LinearMap.smul_apply, inv_mu_nsmul, ← h2]
    · exact ⟨0, fun h ↦ absurd h hmj⟩
  let Q : ℕ → Type := fun j ↦ F j
  let gQ : ∀ j, Q (j + 1) → Q j := fun j y ↦
    ⟨ContinuousCohomology.coeffMap (trans A' j) 1 y.1, fun h ↦ by
      have hy := y.2 (h.trans j.le_succ)
      rwa [← trans_transTo, ContinuousCohomology.coeffMap_comp, ConcreteCategory.comp_apply]
        at hy⟩
  have : ∀ j, Finite (continuousCohomology 1 (levelRep A' j)) :=
    finite_continuousCohomology_one_levelRep A'
  let G : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (X := Q) fun j ↦ TypeCat.ofHom (gQ j)
  have : ∀ i, Finite (G.obj i) := fun i ↦ Subtype.finite
  have : ∀ i, Nonempty (G.obj i) := fun i ↦ (hex i.unop).to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system G
  have hs' : ∀ j, gQ j (s (Opposite.op (j + 1))) = s (Opposite.op j) := fun j ↦ by
    have h := hs (homOfLE (Nat.le_add_right j 1)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at h
    exact h
  obtain ⟨Z, hZ⟩ := exists_map_eq_of_isInverseLimit _ (levelRep A')
    (isFiniteDiscreteRep_levelRep A')
    (proj A') (trans A') (trans_surjective A') (proj_trans A') (isEmbedding_proj A')
    (exists_proj_eq A') 1 (fun j ↦ (s (Opposite.op j)).1) fun j ↦ congrArg Subtype.val (hs' j)
  have h1 := hu m (restrictScalarsIntEquiv _ 1 Z)
  have h2 := (s (Opposite.op m)).2 le_rfl
  rw [transTo_refl, ContinuousCohomology.coeffMap_id, ← hZ m] at h2
  apply h2
  change _ = 0 at h1
  rw [← h1]
  change _ = (levelPair ε A A' hA' m).cup 1 1 (x m) (ContinuousCohomology.coeffMap (proj A' m) 1
    ((restrictScalarsIntEquiv _ 1).symm (restrictScalarsIntEquiv _ 1 Z)))
  rw [AddEquiv.symm_apply_apply]
  rfl

include hε hεc in
/-- **Torsion from duality at the levels.** If the cup products of `u ∈ H¹(G_L, T)` with all
classes of `H¹(G_L, T')` vanish at all levels, then `u` is killed by a power of `p`. A cocycle `z`
of `u` is, for every `m`, a coboundary modulo `p^m` of an element of `T ⊗ ℚ`
(`exists_pow_smul_reduceCohomology_eq_zero`), hence a coboundary in `T ⊗ ℚ`
(`exists_pow_smul_eq_mulVec_sub`). -/
theorem exists_pow_smul_eq_zero_of_forall_levelPair_cup_eq_zero
    (u : continuousCohomology 1 (intRep A))
    (hu : ∀ m (v : continuousCohomology 1 (intRep A')),
      (levelPair ε A A' hA' m).cup 1 1 (reduceCohomology (proj A m) 1 u)
        (reduceCohomology (proj A' m) 1 v) = 0) :
    ∃ a : ℕ, p ^ a • u = 0 := by
  let X := TopRep.restrictScalarsInt.obj (intRep A)
  have hX : Continuous fun q : Field.absoluteGaloisGroup L × X ↦ X.ρ q.1 q.2 := by
    change Continuous fun q : Field.absoluteGaloisGroup L × (Fin d → ℤ_[p]) ↦ A q.1 *ᵥ q.2
    exact (A.continuous.comp continuous_fst).matrix_mulVec continuous_snd
  obtain ⟨z, hz⟩ := cocycleClass_surjective hX ((restrictScalarsIntEquiv (intRep A) 1).symm u)
  have hred (j : ℕ) : reduceCohomology (proj A j) 1 u =
      cocycleClass (isFiniteDiscreteRep_levelRep A j).continuous_action
        ⟨_, comp_mem_contZ1 (ContinuousMonoidHom.id _) (proj A j) z⟩ := by
    have h := map_cocycleClass (ContinuousMonoidHom.id _) (proj A j) hX
      (isFiniteDiscreteRep_levelRep A j).continuous_action z
    rw [hz] at h
    exact h
  let zf : Field.absoluteGaloisGroup L → Fin d → ℤ_[p] := fun g ↦
    (z : Field.absoluteGaloisGroup L → X) g
  have happ (m : ℕ) : ∃ j, m ≤ j ∧ ∃ t : Fin d → ℤ_[p], ∀ g i,
      PadicInt.toZModPow j ((p : ℤ_[p]) ^ (j - m) * zf g i -
        (A g *ᵥ t - t) i) = 0 := by
    obtain ⟨j, hmj, hj⟩ := exists_pow_smul_reduceCohomology_eq_zero A A' hA' hε hεc u hu m
    rw [hred, ← map_nsmul] at hj
    obtain ⟨s, hs⟩ := coboundary_of_cocycleClass_eq_zero _ _ hj
    let t : Fin d → ℤ_[p] := fun i ↦ ((s : Fin d → ZMod (p ^ j)) i).val
    have hst : projHom A j t = s := funext fun i ↦ by
      rw [projHom_apply, map_natCast, ZMod.natCast_zmod_val]
    refine ⟨j, hmj, t, fun g i ↦ ?_⟩
    have h1 : p ^ (j - m) • projHom A j (zf g) = (levelRep A j).ρ g s - s := hs g
    have h2 : projHom A j (A g *ᵥ t) = (levelRep A j).ρ g s := by
      rw [projHom_smul, hst]
      rfl
    have h3 : projHom A j (p ^ (j - m) • zf g - (A g *ᵥ t - t)) = 0 := by
      rw [map_sub, map_sub, map_nsmul, h1, h2, hst]
      exact sub_self (_ : Level A j)
    have h4 : (projHom A j (p ^ (j - m) • zf g - (A g *ᵥ t - t)) : Fin d → ZMod (p ^ j)) i = 0 :=
      congrFun h3 i
    rw [projHom_apply] at h4
    simpa [nsmul_eq_mul] using h4
  obtain ⟨a, t, ht⟩ := exists_pow_smul_eq_mulVec_sub (fun g ↦ A g) zf happ
  refine ⟨a, ?_⟩
  have hc : p ^ a • z = ⟨_, coboundary_mem_contZ1 hX t⟩ := by
    apply Subtype.ext
    funext g
    change p ^ a • zf g = A g *ᵥ t - t
    rw [← ht g, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  have h0 : p ^ a • (restrictScalarsIntEquiv (intRep A) 1).symm u = 0 := by
    rw [← hz, ← map_nsmul, hc]
    exact cocycleClass_coboundary hX (t : X)
  have h1 := congrArg (restrictScalarsIntEquiv (intRep A) 1) h0
  rwa [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at h1

end Main

/-! ### Rational coefficients -/

section Rational

/-- **The dual basis for a perfect pairing.** For a pairing `B : W × W' → C` into a line
`c : C ≅ ℚ_p`, nondegenerate on both sides, every basis `b` of `W` has a dual basis `b'` of `W'`:
`c (B v (b' j)) = b.repr v j`. -/
theorem exists_basis_dual {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
    {W W' C : TopRep ℚ_[p] G} [FiniteDimensional ℚ_[p] W.V] [FiniteDimensional ℚ_[p] W'.V]
    (B : TopPairing W W' C) (c : C.V ≃L[ℚ_[p]] ℚ_[p])
    (hl : ∀ v, (∀ w, B.bil v w = 0) → v = 0) (hr : ∀ w, (∀ v, B.bil v w = 0) → w = 0)
    {d : ℕ} (b : Module.Basis (Fin d) ℚ_[p] W.V) :
    ∃ b' : Module.Basis (Fin d) ℚ_[p] W'.V, ∀ v j, c (B.bil v (b' j)) = b.repr v j := by
  let Bc : W.V →ₗ[ℚ_[p]] W'.V →ₗ[ℚ_[p]] ℚ_[p] := B.bil.compr₂ c.toLinearMap
  have hc0 (z : C.V) (hz : c z = 0) : z = 0 := c.injective (hz.trans (map_zero c).symm)
  have hφ : Function.Injective Bc := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact hl v fun w ↦ hc0 _ (LinearMap.congr_fun (LinearMap.mem_ker.1 hv) w)
  have hψ : Function.Injective Bc.flip := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    exact hr w fun v ↦ hc0 _ (LinearMap.congr_fun (LinearMap.mem_ker.1 hw) v)
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  have h2 := LinearMap.finrank_le_finrank_of_injective hψ
  have hd1 := Subspace.dual_finrank_eq (K := ℚ_[p]) (V := W'.V)
  have hd2 := Subspace.dual_finrank_eq (K := ℚ_[p]) (V := W.V)
  have heq : Module.finrank ℚ_[p] W'.V = Module.finrank ℚ_[p] (Module.Dual ℚ_[p] W.V) := by
    change Module.finrank ℚ_[p] W.V ≤ Module.finrank ℚ_[p] (Module.Dual ℚ_[p] W'.V) at h1
    change Module.finrank ℚ_[p] W'.V ≤ Module.finrank ℚ_[p] (Module.Dual ℚ_[p] W.V) at h2
    omega
  let e : W'.V ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] W.V := LinearEquiv.ofBijective Bc.flip
    ⟨hψ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hψ⟩
  refine ⟨b.dualBasis.map e.symm, fun v j ↦ ?_⟩
  have h3 : e ((b.dualBasis.map e.symm) j) = b.dualBasis j := by
    rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  calc c (B.bil v ((b.dualBasis.map e.symm) j)) = e ((b.dualBasis.map e.symm) j) v := rfl
    _ = b.repr v j := by rw [h3, Module.Basis.dualBasis_apply]

variable {L : Type} [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {p : ℕ} [Fact p.Prime]

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
variable (L p) in
/-- A compatible system of primitive roots of unity, in `μ_{p^n}`. -/
theorem exists_compatible_rootsOfUnity :
    ∃ ε : ∀ n, rootsOfUnity (p ^ n) (AlgebraicClosure L),
      (∀ n, IsPrimitiveRoot (((ε n : (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) (p ^ n)) ∧
        ∀ n, ((ε (n + 1) : (AlgebraicClosure L)ˣ)) ^ p = ε n := by
  obtain ⟨ε, hε, hεc⟩ := exists_compatible_isPrimitiveRoot L p
  have (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun n ↦ (hε n).toRootsOfUnity, fun n ↦ ?_, fun n ↦ Units.ext ?_⟩
  · rw [IsPrimitiveRoot.val_toRootsOfUnity_coe]
    exact hε n
  · rw [Units.val_pow_eq_pow_val, IsPrimitiveRoot.val_toRootsOfUnity_coe,
      IsPrimitiveRoot.val_toRootsOfUnity_coe]
    exact hεc n

/-- **Local Tate duality in degree one, rationally, for `G_L`.** For finite dimensional
continuous `ℚ_p`-representations `W`, `W'` of `G_L` and a pairing `B : W × W' → C` into a line
`C ≅ ℚ_p(1)`, nondegenerate on both sides, every nonzero class of `H¹(G_L, W)` has nonzero cup
product with some class of `H¹(G_L, W')`. -/
theorem exists_cup_ne_zero_of_cyclo (W W' C : TopRep ℚ_[p] (Field.absoluteGaloisGroup L))
    [FiniteDimensional ℚ_[p] W.V] [T2Space W.V] [FiniteDimensional ℚ_[p] W'.V] [T2Space W'.V]
    (hWc : Continuous fun x : Field.absoluteGaloisGroup L × W.V ↦ W.ρ x.1 x.2)
    (hW'c : Continuous fun x : Field.absoluteGaloisGroup L × W'.V ↦ W'.ρ x.1 x.2)
    (c : C.V ≃L[ℚ_[p]] ℚ_[p]) (hc : ∀ g z, c (C.ρ g z) = ((cyclo p L g : ℤ_[p]) : ℚ_[p]) * c z)
    (B : TopPairing W W' C)
    (hl : ∀ v, (∀ w, B.bil v w = 0) → v = 0) (hr : ∀ w, (∀ v, B.bil v w = 0) → w = 0)
    (x : continuousCohomology 1 W) (hx : x ≠ 0) :
    ∃ y : continuousCohomology 1 W', B.cup 1 1 x y ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : FiniteDimensional ℚ_[p] C.V := LinearEquiv.finiteDimensional c.symm.toLinearEquiv
  have : T2Space C.V := c.toHomeomorph.isEmbedding.t2Space
  set χ : Field.absoluteGaloisGroup L → ℚ_[p] := fun g ↦ ((cyclo p L g : ℤ_[p]) : ℚ_[p]) with hχd
  have hχ : Continuous χ := PadicInt.isOpenEmbedding_coe.continuous.comp
    ((Units.continuous_val (M := ℤ_[p])).comp (TauCeti.localCyclotomicCharacter_continuous p L))
  have hχ1 (g : Field.absoluteGaloisGroup L) : ‖χ g‖ ≤ 1 := PadicInt.norm_le_one _
  have hCc : Continuous fun x : Field.absoluteGaloisGroup L × C.V ↦ C.ρ x.1 x.2 := by
    have e : (fun x : Field.absoluteGaloisGroup L × C.V ↦ C.ρ x.1 x.2) =
        fun x ↦ c.symm (χ x.1 * c x.2) := funext fun x ↦ by
      rw [← hc, ContinuousLinearEquiv.symm_apply_apply]
    rw [e]
    exact c.symm.continuous.comp ((hχ.comp continuous_fst).mul (c.continuous.comp continuous_snd))
  -- the lattices
  obtain ⟨b, hb⟩ := exists_basis_norm_mat_le_one W hWc
  obtain ⟨b', hb'⟩ := exists_basis_dual B c hl hr b
  have hcoord (w : W'.V) (i) : b'.repr w i = c (B.bil (b i) w) := by
    have h := b'.ext (f₁ := b'.coord i) (f₂ := c.toLinearMap ∘ₗ B.bil (b i)) fun j ↦ by
      change b'.repr (b' j) i = c (B.bil (b i) (b' j))
      rw [hb', Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
        Finsupp.single_apply]
      simp only [@eq_comm _ i j]
    exact LinearMap.congr_fun h w
  have hmat' (g : Field.absoluteGaloisGroup L) (i j) : mat b' g i j = χ g * mat b g⁻¹ j i := by
    have e1 : W.ρ g (W.ρ g⁻¹ (b i)) = b i := Representation.self_inv_apply W.ρ.toRepresentation g _
    simp only [mat, LinearMap.toMatrix_apply]
    change b'.repr (W'.ρ g (b' j)) i = χ g * b.repr (W.ρ g⁻¹ (b i)) j
    rw [hcoord]
    calc c (B.bil (b i) (W'.ρ g (b' j)))
        = c (B.bil (W.ρ g (W.ρ g⁻¹ (b i))) (W'.ρ g (b' j))) := by rw [e1]
      _ = _ := by rw [B.equivariant, hc, hb']
  have hbd (g : Field.absoluteGaloisGroup L) (i j) : ‖mat b' g i j‖ ≤ 1 := by
    rw [hmat', norm_mul]
    calc ‖χ g‖ * ‖mat b g⁻¹ j i‖ ≤ 1 * 1 :=
          mul_le_mul (hχ1 g) (hb _ _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let A := intMat b hb hWc
  let A' := intMat b' hbd hW'c
  have hA' (g : Field.absoluteGaloisGroup L) : A' g = (cyclo p L g : ℤ_[p]) • (A g⁻¹)ᵀ := by
    ext i j
    apply Subtype.ext
    change mat b' g i j = (((cyclo p L g : ℤ_[p]) * A g⁻¹ j i : ℤ_[p]) : ℚ_[p])
    rw [hmat', PadicInt.coe_mul]
    rfl
  let bC : Module.Basis (Fin 1) ℚ_[p] C.V :=
    (Module.Basis.singleton (Fin 1) ℚ_[p]).map c.symm.toLinearEquiv
  have hbCrepr (z : C.V) (i : Fin 1) : bC.repr z i = c z := by
    simp [bC, Module.Basis.map_repr, Module.Basis.singleton_repr]
  have hmatC (g : Field.absoluteGaloisGroup L) (i j : Fin 1) : mat bC g i j = χ g := by
    simp only [mat, LinearMap.toMatrix_apply]
    change bC.repr (C.ρ g (bC j)) i = χ g
    rw [hbCrepr, hc, ← hbCrepr (bC j) j, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  have hbC (g : Field.absoluteGaloisGroup L) (i j : Fin 1) : ‖mat bC g i j‖ ≤ 1 := by
    rw [hmatC]
    exact hχ1 g
  let AC := intMat bC hbC hCc
  have hAC (g : Field.absoluteGaloisGroup L) : AC g = (cyclo p L g : ℤ_[p]) • 1 := by
    ext i j
    apply Subtype.ext
    change mat bC g i j = (((cyclo p L g : ℤ_[p]) • (1 : Matrix (Fin 1) (Fin 1) ℤ_[p])) i j :
      ℚ_[p])
    rw [hmatC, Subsingleton.elim i j, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
  have hpair (t : intRep A) (w : intRep A') :
      latticeMap bC hbC hCc ((latPair A A' hA' AC hAC).bil t w) =
        B.bil (latticeMap b hb hWc t) (latticeMap b' hbd hW'c w) := by
    apply c.injective
    have h1 : c (latticeMap bC hbC hCc ((latPair A A' hA' AC hAC).bil t w)) =
        (((t : Fin _ → ℤ_[p]) ⬝ᵥ (w : Fin _ → ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
      rw [← hbCrepr _ 0, ← Module.Basis.equivFun_apply, equivFun_latticeMap]
      rfl
    have h2 (j) : b.repr (latticeMap b hb hWc t) j = ((t : Fin _ → ℤ_[p]) j : ℚ_[p]) := by
      rw [← Module.Basis.equivFun_apply, equivFun_latticeMap]
    rw [h1]
    change _ = c (B.bil (latticeMap b hb hWc t)
      (b'.equivFun.symm fun j ↦ ((w : Fin _ → ℤ_[p]) j : ℚ_[p])))
    rw [Module.Basis.equivFun_symm_apply, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, hb', h2, dotProduct]
    refine (map_sum PadicInt.Coe.ringHom _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_mul, mul_comm]
    rfl
  -- the argument
  obtain ⟨a, u, hau⟩ := exists_pow_smul_eq_cohomologySpecialization (latticeMap b hb hWc)
    (latticeMap_equivariant b hb hWc) (isOpenEmbedding_latticeMap b hb hWc)
    (exists_pow_smul_mem_range_latticeMap b hb hWc) 1 x
  obtain ⟨ε, hε, hεc⟩ := exists_compatible_rootsOfUnity L p
  have hu (m : ℕ) (v : continuousCohomology 1 (intRep A')) :
      (levelPair ε A A' hA' m).cup 1 1 (reduceCohomology (proj A m) 1 u)
        (reduceCohomology (proj A' m) 1 v) = 0 := by
    have h0 : PartI.cohomologySpecialization (latticeMap bC hbC hCc)
        (latticeMap_equivariant bC hbC hCc) (1 + 1) ((latPair A A' hA' AC hAC).cup 1 1 u v) =
          0 := by
      rw [cohomologySpecialization_cup (latPair A A' hA' AC hAC) B _ _ _ hpair
        (latticeMap_equivariant b hb hWc) (latticeMap_equivariant b' hbd hW'c), ← hau, map_smul,
        LinearMap.smul_apply, hall, smul_zero]
    obtain ⟨a', ha'⟩ := exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero
      (latticeMap bC hbC hCc) (latticeMap_equivariant bC hbC hCc)
      (isOpenEmbedding_latticeMap bC hbC hCc) (exists_pow_smul_mem_range_latticeMap bC hbC hCc)
      (1 + 1) _ h0
    rw [← reduceCohomology_cycloProj_cup ε A A' hA' AC hAC]
    exact reduceCohomology_cycloProj_eq_zero ε AC hAC hεc _ ha' m
  obtain ⟨a'', ha''⟩ :=
    exists_pow_smul_eq_zero_of_forall_levelPair_cup_eq_zero A A' hA' hε hεc u hu
  have h3 : (p : ℚ_[p]) ^ a'' • (p : ℚ_[p]) ^ a • x = 0 := by
    rw [hau, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, ha'', map_zero]
  rw [smul_smul] at h3
  exact hx ((smul_eq_zero.1 h3).resolve_left (mul_ne_zero (pow_ne_zero _ hp0)
    (pow_ne_zero _ hp0)))

end Rational

end SectionConjecture.Standard.LatticeLevels

namespace SectionConjecture.Standard

open CategoryTheory

/-- Restriction along a topological isomorphism `e : G ≅ H` is bijective on continuous
cohomology. -/
theorem bijective_map_res {R : Type} [CommRing R] [TopologicalSpace R] {G H : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (e : G ≃ₜ* H) (Y : TopRep R H) (n : ℕ) :
    Function.Bijective (ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom e)
      (𝟙 (TopRep.res ((ContinuousMonoidHom.toContinuousMonoidHom e : G →ₜ* H) : G →* H) Y)) n) := by
  let φ : G →ₜ* H := ContinuousMonoidHom.toContinuousMonoidHom e
  let ψ : H →ₜ* G := ContinuousMonoidHom.toContinuousMonoidHom e.symm
  let c : TopRep.res (ψ : H →* G) (TopRep.res (φ : G →* H) Y) ⟶ Y := TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id R Y
      isIntertwining' := fun h ↦ by
        ext y
        change Y.ρ (e (e.symm h)) y = Y.ρ h y
        rw [e.apply_symm_apply] }
  have h1 : φ.comp ψ = ContinuousMonoidHom.id H := by
    ext x
    exact e.apply_symm_apply x
  have h2 : ψ.comp φ = ContinuousMonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  let A := ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : G →* H) Y)) n
  let B := ContinuousCohomology.map ψ c n
  have hAB : A ≫ B = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp]
    exact map_eq_id_of_eq_id _ h1 _ (fun _ ↦ rfl) n
  have hBA : B ≫ A = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp]
    exact map_eq_id_of_eq_id _ h2 _ (fun _ ↦ rfl) n
  refine ⟨fun a a' h ↦ ?_, fun b ↦ ⟨B b, ?_⟩⟩
  · have := congrArg B h
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hAB] at this
  · rw [← ConcreteCategory.comp_apply, hBA]
    rfl

end SectionConjecture.Standard
