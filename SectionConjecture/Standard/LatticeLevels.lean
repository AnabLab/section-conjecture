import SectionConjecture.Standard.ContinuousCohomologyLimit
import SectionConjecture.Standard.CohomologyRationalization
import SectionConjecture.Standard.PadicReduction
import Mathlib.Algebra.Module.Lattice

/-!
# Integral matrix representations and their finite levels

Let `G` be a compact group and `A : G → GL_d(ℤ_p)` a continuous homomorphism, written as a
continuous monoid homomorphism into `M_d(ℤ_p)`. This file attaches to it

* the representation `intRep A` of `G` on `ℤ_p^d`;
* its levels `levelRep A n` on `(ℤ/p^n)^d`, finite discrete `G`-modules, with the reductions
  `proj A n` and the transitions `trans A n`;
* the twisted dual levels `dualRep A χ n` on `(ℤ/p^n)^d`, for a character `χ : G → ℤ_p^×`, on
  which `g` acts by `χ(g) · A(g⁻¹)ᵀ`, so that `(t, λ) ↦ ∑ tᵢ λᵢ` is equivariant into `ℤ/p^n(χ)`.

The main results are:

* `eq_zero_of_reduceCohomology_eq_zero`: a class of `H²(G, ℤ_p^d)` vanishing at all levels is
  zero, when the levels have finite `H¹` (the inverse limit of `CohomologyLimit`).
* `exists_pow_smul_eq_zero_of_isInvariant`: if `ℚ_p^d` has no nonzero vector on which `G` acts
  by `χ(g) · A(g⁻¹)ᵀ` trivially, one power of `p` kills the invariants of all dual levels.
* `exists_basis_norm_mat_le_one`: a continuous `ℚ_p`-representation of a compact group has a
  basis in which it acts by integral matrices (a stable lattice).
* `subsingleton_continuousCohomology_of_nsmul_eq_zero`: for a basis `b` of a `ℚ_p`-representation
  `W` in which `G` acts by integral matrices, if `H^i(G, ℤ_p^d)` is killed by a nonzero integer
  then `H^i(G, W) = 0`, since `H^i(G, W) = H^i(G, ℤ_p^d) ⊗ ℚ_p` (`CohomologyRationalization`).
-/

noncomputable section

namespace SectionConjecture.Standard.LatticeLevels

open CategoryTheory TauCeti TauCeti.ContCohomology Topology Matrix

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  {d : ℕ}

section IntRep

variable (A : G →ₜ* Matrix (Fin d) (Fin d) ℤ_[p])

/-- The representation of `G` on `ℤ_p^d` through `A`. -/
def intRep : TopRep ℤ_[p] G :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun g := ⟨(A g).mulVecLin, (A g).mulVecLin.continuous_on_pi⟩
      map_one' := by
        ext v
        simp
      map_mul' g h := by
        ext v
        simp [Matrix.mulVec_mulVec] })

theorem intRep_ρ_apply (g : G) (v : Fin d → ℤ_[p]) : (intRep A).ρ g v = A g *ᵥ v :=
  rfl

end IntRep

section Level

variable (A : G →ₜ* Matrix (Fin d) (Fin d) ℤ_[p])

/-- The level `(ℤ/p^n)^d` of `ℤ_p^d`. -/
def Level (_A : G →ₜ* Matrix (Fin d) (Fin d) ℤ_[p]) (n : ℕ) : Type := Fin d → ZMod (p ^ n)

instance (n : ℕ) : AddCommGroup (Level A n) := inferInstanceAs (AddCommGroup (Fin d → ZMod _))

instance (n : ℕ) : TopologicalSpace (Level A n) :=
  inferInstanceAs (TopologicalSpace (Fin d → ZMod (p ^ n)))

instance (n : ℕ) : DiscreteTopology (Level A n) :=
  inferInstanceAs (DiscreteTopology (Fin d → ZMod (p ^ n)))

instance (n : ℕ) : Finite (Level A n) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  inferInstanceAs (Finite (Fin d → ZMod (p ^ n)))

/-- The matrix `A(g) mod p^n`. -/
def levelMat (n : ℕ) (g : G) : Matrix (Fin d) (Fin d) (ZMod (p ^ n)) :=
  (A g).map (PadicInt.toZModPow n)

theorem levelMat_one (n : ℕ) : levelMat A n 1 = 1 := by
  simp [levelMat, Matrix.map_one]

theorem levelMat_mul (n : ℕ) (g h : G) : levelMat A n (g * h) = levelMat A n g * levelMat A n h :=
  by simp [levelMat, Matrix.map_mul]

instance (n : ℕ) : DistribMulAction G (Level A n) where
  smul g v := levelMat A n g *ᵥ (v : Fin d → ZMod (p ^ n))
  one_smul v := by
    change levelMat A n 1 *ᵥ (v : Fin d → ZMod (p ^ n)) = v
    rw [levelMat_one]
    exact Matrix.one_mulVec _
  mul_smul g h v := by
    change levelMat A n (g * h) *ᵥ (v : Fin d → ZMod (p ^ n)) =
      levelMat A n g *ᵥ (levelMat A n h *ᵥ v)
    rw [levelMat_mul]
    exact (Matrix.mulVec_mulVec _ _ _).symm
  smul_zero g := Matrix.mulVec_zero _
  smul_add g v w := Matrix.mulVec_add _ _ _

theorem level_smul_def (n : ℕ) (g : G) (v : Level A n) :
    g • v = levelMat A n g *ᵥ (v : Fin d → ZMod (p ^ n)) :=
  rfl

theorem continuous_levelMat (n : ℕ) : Continuous (levelMat A n) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (PadicInt.continuous_toZModPow n).comp
    ((continuous_apply j).comp ((continuous_apply i).comp A.continuous))

instance (n : ℕ) : ContinuousSMul G (Level A n) := by
  have : DiscreteTopology (Matrix (Fin d) (Fin d) (ZMod (p ^ n))) :=
    inferInstanceAs (DiscreteTopology (Fin d → Fin d → ZMod (p ^ n)))
  refine ⟨continuous_prod_of_discrete_right.2 fun v ↦ ?_⟩
  exact (continuous_of_discreteTopology (f := fun M : Matrix (Fin d) (Fin d) (ZMod (p ^ n)) ↦
    show Level A n from M *ᵥ (v : Fin d → ZMod (p ^ n)))).comp (continuous_levelMat A n)

/-- **The level `(ℤ/p^n)^d`** as a discrete representation of `G` over `ℤ`. -/
abbrev levelRep (n : ℕ) : TopRep ℤ G := ofDiscreteModule ℤ G (Level A n)

/-- Reduction `ℤ_p^d → (ℤ/p^n)^d`. -/
def projHom (n : ℕ) : (Fin d → ℤ_[p]) →+ Level A n where
  toFun v i := PadicInt.toZModPow n (v i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem projHom_apply (n : ℕ) (v : Fin d → ℤ_[p]) (i : Fin d) :
    (projHom A n v : Fin d → ZMod (p ^ n)) i = PadicInt.toZModPow n (v i) :=
  rfl

theorem projHom_smul (n : ℕ) (g : G) (v : Fin d → ℤ_[p]) :
    projHom A n (A g *ᵥ v) = g • projHom A n v := by
  funext i
  exact RingHom.map_mulVec (PadicInt.toZModPow n) (A g) v i

/-- **The reduction `ℤ_p^d → (ℤ/p^n)^d`** as a morphism of representations over `ℤ`. -/
def proj (n : ℕ) : TopRep.restrictScalarsInt.obj (intRep A) ⟶ levelRep A n :=
  TopRep.ofHom
    { toLinearMap := (projHom A n).toIntLinearMap
      cont := continuous_pi fun i ↦ (PadicInt.continuous_toZModPow n).comp (continuous_apply i)
      isIntertwining' g := ContinuousLinearMap.ext fun v ↦ projHom_smul A n g v }

/-- The transition `(ℤ/p^{n+1})^d → (ℤ/p^n)^d`. -/
def transHom (n : ℕ) : Level A (n + 1) →+ Level A n where
  toFun v i := ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) (v i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem transHom_smul (n : ℕ) (g : G) (v : Level A (n + 1)) :
    transHom A n (g • v) = g • transHom A n v := by
  funext i
  have h := RingHom.map_mulVec (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)))
    (levelMat A (n + 1) g) (v : Fin d → ZMod (p ^ (n + 1))) i
  refine h.trans ?_
  congr 1
  ext a b
  exact congrArg (fun f : ℤ_[p] →+* ZMod (p ^ n) ↦ f (A g a b))
    (PadicInt.zmod_cast_comp_toZModPow n (n + 1) n.le_succ)

/-- **The transition `(ℤ/p^{n+1})^d → (ℤ/p^n)^d`** as a morphism of representations. -/
def trans (n : ℕ) : levelRep A (n + 1) ⟶ levelRep A n :=
  TopRep.ofHom
    { toLinearMap := (transHom A n).toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' g := ContinuousLinearMap.ext fun v ↦ transHom_smul A n g v }

theorem isFiniteDiscreteRep_levelRep [IsTopologicalGroup G] (n : ℕ) :
    IsFiniteDiscreteRep (levelRep A n) where
  finite := inferInstanceAs (Finite (Level A n))
  discrete := inferInstanceAs (DiscreteTopology (Level A n))
  continuous_action := continuous_smul (M := G) (X := Level A n)

theorem trans_surjective (n : ℕ) : Function.Surjective (trans A n).hom := fun v ↦ by
  choose w hw using fun i ↦ ZMod.castHom_surjective (pow_dvd_pow p n.le_succ)
    ((v : Fin d → ZMod (p ^ n)) i)
  exact ⟨(w : Fin d → ZMod (p ^ (n + 1))), funext hw⟩

theorem proj_trans (n : ℕ) : proj A (n + 1) ≫ trans A n = proj A n := by
  ext v
  funext i
  exact PadicInt.cast_toZModPow n (n + 1) n.le_succ (v i)

variable [CompactSpace G]

omit [CompactSpace G] in
theorem isEmbedding_proj :
    IsEmbedding fun (x : TopRep.restrictScalarsInt.obj (intRep A)) (m : ℕ) ↦ (proj A m).hom x := by
  have hc : Continuous fun (x : Fin d → ℤ_[p]) (m : ℕ) ↦ (proj A m).hom x :=
    continuous_pi fun m ↦ (proj A m).hom.continuous
  refine (hc.isClosedEmbedding fun x y h ↦ funext fun i ↦ ?_).isEmbedding
  refine PadicInt.ext_of_toZModPow.mp fun m ↦ ?_
  exact congrFun (congrFun h m) i

omit [CompactSpace G] in
theorem exists_proj_eq (y : ∀ m, levelRep A m)
    (hy : ∀ m, (trans A m).hom (y (m + 1)) = y m) :
    ∃ x : TopRep.restrictScalarsInt.obj (intRep A), ∀ m, (proj A m).hom x = y m := by
  choose x hx using fun i : Fin d ↦ exists_padicInt_of_cast_succ
    (fun m ↦ (y m : Fin d → ZMod (p ^ m)) i) (fun m ↦ congrFun (hy m) i)
  exact ⟨(x : Fin d → ℤ_[p]), fun m ↦ funext fun i ↦ hx i m⟩

/-- **Detection at the finite levels.** If the levels have finite `H¹`, a class of
`H²(G, ℤ_p^d)` whose reductions to all levels `(ℤ/p^n)^d` vanish is zero: the kernel of the
reduction is `lim¹ H¹(G, (ℤ/p^n)^d)`, which vanishes for a tower of finite groups. -/
theorem eq_zero_of_reduceCohomology_eq_zero [IsTopologicalGroup G]
    (hfin : ∀ m, Finite (continuousCohomology 1 (levelRep A m)))
    (x : continuousCohomology 2 (intRep A))
    (hx : ∀ m, reduceCohomology (proj A m) 2 x = 0) : x = 0 := by
  apply (restrictScalarsIntEquiv (intRep A) 2).symm.injective
  rw [map_zero]
  exact eq_zero_of_map_eq_zero_of_isInverseLimit _ (levelRep A) (isFiniteDiscreteRep_levelRep A)
    (proj A) (trans A) (trans_surjective A) (proj_trans A) (isEmbedding_proj A)
    (exists_proj_eq A) 1 hfin _ hx

end Level

section Dual

variable (A : G →ₜ* Matrix (Fin d) (Fin d) ℤ_[p]) (χ : G →* ℤ_[p]ˣ)

/-- The twisted dual level `(ℤ/p^n)^d`, on which `g` acts by `χ(g) · A(g⁻¹)ᵀ`. -/
def DualLevel (_A : G →ₜ* Matrix (Fin d) (Fin d) ℤ_[p]) (_χ : G →* ℤ_[p]ˣ) (n : ℕ) : Type :=
  Fin d → ZMod (p ^ n)

instance (n : ℕ) : AddCommGroup (DualLevel A χ n) :=
  inferInstanceAs (AddCommGroup (Fin d → ZMod _))

instance (n : ℕ) : TopologicalSpace (DualLevel A χ n) :=
  inferInstanceAs (TopologicalSpace (Fin d → ZMod (p ^ n)))

instance (n : ℕ) : DiscreteTopology (DualLevel A χ n) :=
  inferInstanceAs (DiscreteTopology (Fin d → ZMod (p ^ n)))

instance (n : ℕ) : Finite (DualLevel A χ n) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  inferInstanceAs (Finite (Fin d → ZMod (p ^ n)))

/-- The matrix `χ(g) · A(g⁻¹)ᵀ mod p^n`. -/
def dualMat (n : ℕ) (g : G) : Matrix (Fin d) (Fin d) (ZMod (p ^ n)) :=
  PadicInt.toZModPow n (χ g : ℤ_[p]) • (levelMat A n g⁻¹)ᵀ

theorem dualMat_one (n : ℕ) : dualMat A χ n 1 = 1 := by
  simp [dualMat, levelMat_one]

theorem dualMat_mul (n : ℕ) (g h : G) :
    dualMat A χ n (g * h) = dualMat A χ n g * dualMat A χ n h := by
  simp only [dualMat, _root_.mul_inv_rev, levelMat_mul, Matrix.transpose_mul, map_mul,
    Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

instance (n : ℕ) : DistribMulAction G (DualLevel A χ n) where
  smul g v := dualMat A χ n g *ᵥ (v : Fin d → ZMod (p ^ n))
  one_smul v := by
    change dualMat A χ n 1 *ᵥ (v : Fin d → ZMod (p ^ n)) = v
    rw [dualMat_one]
    exact Matrix.one_mulVec _
  mul_smul g h v := by
    change dualMat A χ n (g * h) *ᵥ (v : Fin d → ZMod (p ^ n)) =
      dualMat A χ n g *ᵥ (dualMat A χ n h *ᵥ v)
    rw [dualMat_mul]
    exact (Matrix.mulVec_mulVec _ _ _).symm
  smul_zero g := Matrix.mulVec_zero _
  smul_add g v w := Matrix.mulVec_add _ _ _

theorem dual_smul_def (n : ℕ) (g : G) (v : DualLevel A χ n) :
    g • v = dualMat A χ n g *ᵥ (v : Fin d → ZMod (p ^ n)) :=
  rfl

/-- **The twisted dual level** as a discrete representation of `G` over `ℤ`. -/
abbrev dualRep (n : ℕ) : TopRep ℤ G := ofDiscreteModule ℤ G (DualLevel A χ n)

/-- The dot product `(ℤ/p^n)^d × (ℤ/p^n)^d → ℤ/p^n` is equivariant into `ℤ/p^n(χ)`. -/
theorem dotProduct_dualMat (n : ℕ) (g : G) (t w : Fin d → ZMod (p ^ n)) :
    (levelMat A n g *ᵥ t) ⬝ᵥ (dualMat A χ n g *ᵥ w) =
      PadicInt.toZModPow n (χ g : ℤ_[p]) * (t ⬝ᵥ w) := by
  rw [dualMat, Matrix.smul_mulVec, dotProduct_smul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec, ← levelMat_mul, inv_mul_cancel, levelMat_one,
    Matrix.one_mulVec, smul_eq_mul]

/-- **A uniform bound for the invariants of the dual levels.** If no nonzero vector of `ℚ_p^d`
is fixed by all the matrices `χ(g) · A(g⁻¹)ᵀ`, one power of `p` kills the `G`-invariants of all
the dual levels `(ℤ/p^n)^d`. Finitely many `g` already cut out the zero vector, and the
injective map `v ↦ (χ(g) · A(g⁻¹)ᵀ v - v)_g` they define has a bounded inverse on its image. -/
theorem exists_pow_smul_eq_zero_of_isInvariant
    (hker : ∀ v : Fin d → ℚ_[p], (∀ g : G, ((χ g : ℤ_[p]) : ℚ_[p]) •
      ((A g⁻¹).map ((↑) : ℤ_[p] → ℚ_[p]))ᵀ *ᵥ v = v) → v = 0) :
    ∃ a : ℕ, ∀ (n : ℕ) (w : DualLevel A χ n), (∀ g : G, g • w = w) → p ^ a • w = 0 := by
  classical
  let Qz : G → Matrix (Fin d) (Fin d) ℤ_[p] := fun g ↦ (χ g : ℤ_[p]) • (A g⁻¹)ᵀ
  let Q : G → Matrix (Fin d) (Fin d) ℚ_[p] := fun g ↦ (Qz g).map PadicInt.Coe.ringHom
  have hQz (n : ℕ) (g : G) : (Qz g).map (PadicInt.toZModPow n) = dualMat A χ n g := by
    ext i j
    simp [Qz, dualMat, levelMat]
  -- finitely many `g` cut out the zero vector
  let B : G → (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] (Fin d → ℚ_[p]) := fun g ↦ (Q g).mulVecLin - .id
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
  let Φ : (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] (S → Fin d → ℚ_[p]) := LinearMap.pi fun g ↦ B g
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    refine hker v fun g ↦ ?_
    have hvS : v ∈ K S := by
      simp only [K, Submodule.mem_iInf]
      intro h hh
      exact congrFun (LinearMap.mem_ker.1 hv) ⟨h, hh⟩
    have h1 : Q g *ᵥ v - v = 0 := LinearMap.mem_ker.1 (hall g hvS)
    refine Eq.trans ?_ (sub_eq_zero.1 h1)
    rw [← Matrix.smul_mulVec]
    congr 1
  -- `Φ` has a bounded inverse on its image
  let e := LinearEquiv.ofInjective Φ hinj
  let T : LinearMap.range Φ →L[ℚ_[p]] (Fin d → ℚ_[p]) :=
    LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have hbound (v : Fin d → ℚ_[p]) : ‖v‖ ≤ ‖T‖ * ‖Φ v‖ := by
    have h1 : T (e v) = v := e.symm_apply_apply v
    calc ‖v‖ = ‖T (e v)‖ := by rw [h1]
      _ ≤ ‖T‖ * ‖e v‖ := T.le_opNorm _
      _ = ‖T‖ * ‖Φ v‖ := rfl
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ‖T‖ hp1
  have hp : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (by linarith) a
  refine ⟨a, fun n w hw ↦ ?_⟩
  have hpn : (0 : ℝ) ≤ (p : ℝ) ^ (-n : ℤ) := zpow_nonneg (by linarith) _
  -- lift `w` to `ℤ_p^d`
  let Λ : Fin d → ℤ_[p] := fun i ↦ ((w : Fin d → ZMod (p ^ n)) i).val
  have hΛ (i : Fin d) : PadicInt.toZModPow n (Λ i) = (w : Fin d → ZMod (p ^ n)) i := by
    simp [Λ]
  have hΛ' : (fun i ↦ PadicInt.toZModPow n (Λ i)) = (w : Fin d → ZMod (p ^ n)) := funext hΛ
  -- the invariance of `w` makes `χ(g) A(g⁻¹)ᵀ Λ - Λ` divisible by `p^n`
  have hsmall (g : G) (i : Fin d) : ‖(Qz g *ᵥ Λ - Λ) i‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      Pi.sub_apply, map_sub, RingHom.map_mulVec, sub_eq_zero, hQz]
    have hg := congrFun (hw g) i
    change (dualMat A χ n g *ᵥ (w : Fin d → ZMod (p ^ n))) i = (w : Fin d → ZMod (p ^ n)) i at hg
    change (dualMat A χ n g *ᵥ fun i ↦ PadicInt.toZModPow n (Λ i)) i = _
    rw [hΛ', hg, hΛ]
  let v : Fin d → ℚ_[p] := fun i ↦ (Λ i : ℚ_[p])
  have hΦ : ‖Φ v‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
    refine (pi_norm_le_iff_of_nonneg hpn).2 fun g ↦ (pi_norm_le_iff_of_nonneg hpn).2 fun i ↦ ?_
    have h1 : Φ v g i = PadicInt.Coe.ringHom ((Qz g *ᵥ Λ - Λ) i) := by
      change (Q g *ᵥ v - v) i = _
      rw [Pi.sub_apply, Pi.sub_apply, map_sub, RingHom.map_mulVec]
      rfl
    rw [h1]
    exact hsmall g i
  have hv : ‖v‖ ≤ ‖T‖ * (p : ℝ) ^ (-n : ℤ) :=
    (hbound v).trans (mul_le_mul_of_nonneg_left hΦ (norm_nonneg T))
  have hi (i : Fin d) : ‖(p : ℤ_[p]) ^ a * Λ i‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
    rw [norm_mul, PadicInt.norm_p_pow, zpow_neg, zpow_natCast]
    have h1 : ‖Λ i‖ ≤ ‖T‖ * (p : ℝ) ^ (-n : ℤ) := (norm_le_pi_norm v i).trans hv
    have hTa : ((p : ℝ) ^ a)⁻¹ * ‖T‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ hp, mul_one]
      exact ha.le
    calc ((p : ℝ) ^ a)⁻¹ * ‖Λ i‖ ≤ ((p : ℝ) ^ a)⁻¹ * (‖T‖ * (p : ℝ) ^ (-n : ℤ)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
      _ = (((p : ℝ) ^ a)⁻¹ * ‖T‖) * (p : ℝ) ^ (-n : ℤ) := by ring
      _ ≤ 1 * (p : ℝ) ^ (-n : ℤ) := mul_le_mul_of_nonneg_right hTa hpn
      _ = (p : ℝ) ^ (-n : ℤ) := one_mul _
  let w' : Fin d → ZMod (p ^ n) := w
  have key : p ^ a • w' = 0 := funext fun i ↦ by
    have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (hi i)
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_mul, map_pow, map_natCast, hΛ] at h1
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact h1
  exact key

end Dual

section Rational

variable {W : TopRep ℚ_[p] G} [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
  (b : Module.Basis (Fin d) ℚ_[p] W.V)

/-- The matrix of `ρ(g)` in the basis `b`. -/
def mat (g : G) : Matrix (Fin d) (Fin d) ℚ_[p] :=
  LinearMap.toMatrix b b (W.ρ g : W.V →L[ℚ_[p]] W.V).toLinearMap

omit [TopologicalSpace G] [FiniteDimensional ℚ_[p] W.V] [T2Space W.V] in
theorem mat_mul (g h : G) : mat b (g * h) = mat b g * mat b h := by
  rw [mat, mat, mat, ← LinearMap.toMatrix_mul, map_mul]
  rfl

omit [TopologicalSpace G] [FiniteDimensional ℚ_[p] W.V] [T2Space W.V] in
theorem mat_one : mat b 1 = 1 := by
  rw [mat, map_one]
  exact LinearMap.toMatrix_id b

omit [TopologicalSpace G] [FiniteDimensional ℚ_[p] W.V] [T2Space W.V] in
theorem mat_mulVec_repr (g : G) (w : W.V) : mat b g *ᵥ b.repr w = b.repr (W.ρ g w) :=
  LinearMap.toMatrix_mulVec_repr b b _ w

variable (hb : ∀ g i j, ‖mat b g i j‖ ≤ 1) (hc : Continuous fun x : G × W.V ↦ W.ρ x.1 x.2)

/-- The matrices of `ρ` in `b`, when they are integral, as a continuous homomorphism into
`M_d(ℤ_p)`. -/
def intMat : G →ₜ* Matrix (Fin d) (Fin d) ℤ_[p] where
  toFun g i j := ⟨mat b g i j, hb g i j⟩
  map_one' := by
    ext i j
    change mat b 1 i j = (((1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j : ℤ_[p]) : ℚ_[p])
    rw [mat_one]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' g h := by
    let M : G → Matrix (Fin d) (Fin d) ℤ_[p] := fun g i j ↦ ⟨mat b g i j, hb g i j⟩
    have hM (g : G) : (M g).map PadicInt.Coe.ringHom = mat b g := rfl
    change M (g * h) = M g * M h
    refine Matrix.map_injective (f := PadicInt.Coe.ringHom (p := p)) Subtype.val_injective ?_
    dsimp only
    rw [Matrix.map_mul, hM, hM, hM, mat_mul]
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    refine PadicInt.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
    change Continuous fun g ↦ mat b g i j
    simp only [mat, LinearMap.toMatrix_apply]
    have h1 : Continuous fun g : G ↦ W.ρ g (b j) := hc.comp (continuous_id.prodMk continuous_const)
    exact ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp h1)

theorem intMat_map (g : G) : (intMat b hb hc g).map ((↑) : ℤ_[p] → ℚ_[p]) = mat b g :=
  rfl

/-- `ℤ_p^d → W`, `t ↦ ∑ tᵢ bᵢ`: the lattice spanned by `b`. -/
def latticeMap : (intRep (intMat b hb hc)).V →SL[algebraMap ℤ_[p] ℚ_[p]] W.V where
  toFun v := b.equivFun.symm fun i ↦ ((v : Fin d → ℤ_[p]) i : ℚ_[p])
  map_add' v w := by
    rw [← map_add]
    congr 1
  map_smul' c v := by
    rw [← map_smul]
    congr 1
  cont := (LinearMap.continuous_of_finiteDimensional b.equivFun.symm.toLinearMap).comp
    (continuous_pi fun i ↦ PadicInt.isOpenEmbedding_coe.continuous.comp (continuous_apply i))

theorem equivFun_latticeMap (v : (intRep (intMat b hb hc)).V) :
    b.equivFun (latticeMap b hb hc v) = fun i ↦ ((v : Fin d → ℤ_[p]) i : ℚ_[p]) :=
  b.equivFun.apply_symm_apply _

theorem latticeMap_equivariant (g : G) (v : (intRep (intMat b hb hc)).V) :
    latticeMap b hb hc ((intRep (intMat b hb hc)).ρ g v) = W.ρ g (latticeMap b hb hc v) := by
  apply b.equivFun.injective
  rw [equivFun_latticeMap, Module.Basis.equivFun_apply, ← mat_mulVec_repr,
    ← Module.Basis.equivFun_apply, equivFun_latticeMap]
  funext i
  exact RingHom.map_mulVec PadicInt.Coe.ringHom (intMat b hb hc g) v i

theorem isOpenEmbedding_latticeMap : IsOpenEmbedding (latticeMap b hb hc) := by
  let e := b.equivFun.symm.toContinuousLinearEquiv
  have h : IsOpenEmbedding (Pi.map fun _ : Fin d ↦ ((↑) : ℤ_[p] → ℚ_[p])) :=
    IsOpenEmbedding.piMap fun _ ↦ PadicInt.isOpenEmbedding_coe
  exact e.toHomeomorph.isOpenEmbedding.comp h

theorem exists_pow_smul_mem_range_latticeMap (w : W.V) :
    ∃ a : ℕ, (p : ℚ_[p]) ^ a • w ∈ Set.range (latticeMap b hb hc) := by
  let c := b.equivFun w
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ‖c‖
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hp : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) a
  have hz (i : Fin d) : ‖(p : ℚ_[p]) ^ a * c i‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast, inv_mul_le_iff₀ hp, mul_one]
    exact (norm_le_pi_norm c i).trans ha.le
  refine ⟨a, show (intRep (intMat b hb hc)).V from fun i ↦ ⟨(p : ℚ_[p]) ^ a * c i, hz i⟩,
    b.equivFun.injective ?_⟩
  rw [equivFun_latticeMap, map_smul]
  rfl

/-- A compact group acting continuously on a finite dimensional `ℚ_p`-vector space `W`
stabilizes a `ℤ_p`-lattice: there is a basis of `W` in which every `ρ(g)` has integral matrix.
The `ℤ_p`-span of the orbit of a basis is `G`-stable, and bounded since the orbits are compact. -/
theorem exists_basis_norm_mat_le_one [CompactSpace G] (W : TopRep ℚ_[p] G)
    [FiniteDimensional ℚ_[p] W.V] [T2Space W.V] (hc : Continuous fun x : G × W.V ↦ W.ρ x.1 x.2) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ_[p] W.V)) ℚ_[p] W.V, ∀ g i j, ‖mat b g i j‖ ≤ 1 := by
  classical
  -- shortcuts: in this import closure the search for `Nontrivial ℚ_[p]` times out
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : StrongRankCondition ℚ_[p] := commRing_strongRankCondition _
  let r := Module.finrank ℚ_[p] W.V
  let b₀ := Module.finBasis ℚ_[p] W.V
  let e := b₀.equivFun
  -- in coordinates, the `ℤ_p`-span `M` of the orbit of `b₀` is stable
  let σ (g : G) (v : Fin r → ℚ_[p]) : Fin r → ℚ_[p] := e (W.ρ g (e.symm v))
  let M : Submodule ℤ_[p] (Fin r → ℚ_[p]) :=
    Submodule.span ℤ_[p] (Set.range fun x : G × Fin r ↦ e (W.ρ x.1 (b₀ x.2)))
  have hstable (g : G) (y : Fin r → ℚ_[p]) (hy : y ∈ M) : σ g y ∈ M := by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨h, j⟩, rfl⟩ := hx
      refine Submodule.subset_span ⟨(g * h, j), ?_⟩
      change e (W.ρ (g * h) (b₀ j)) = e (W.ρ g (e.symm (e (W.ρ h (b₀ j)))))
      rw [e.symm_apply_apply, map_mul]
      rfl
    | zero => simp [σ]
    | add x y _ _ hx hy =>
      have : σ g (x + y) = σ g x + σ g y := by simp [σ]
      rw [this]
      exact M.add_mem hx hy
    | smul c x _ hx =>
      have : σ g (c • x) = c • σ g x := by
        rw [← algebraMap_smul ℚ_[p] c x, ← algebraMap_smul ℚ_[p] c (σ g x)]
        simp [σ]
      rw [this]
      exact M.smul_mem c hx
  -- `M` is bounded, by compactness of the orbits
  have he : Continuous e := LinearMap.continuous_of_finiteDimensional e.toLinearMap
  let F (g : G) : Fin r → Fin r → ℚ_[p] := fun j ↦ e (W.ρ g (b₀ j))
  have hcont : Continuous F :=
    continuous_pi fun j ↦ he.comp (hc.comp (continuous_id.prodMk continuous_const))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt C hp1
  have hp : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (by linarith) a
  have hpa : ((p : ℚ_[p]) ^ a) ≠ 0 :=
    pow_ne_zero a (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  let N : Submodule ℤ_[p] (Fin r → ℚ_[p]) :=
    Submodule.span ℤ_[p] (Set.range fun i ↦ ((p : ℚ_[p]) ^ a)⁻¹ • Pi.single i 1)
  have hMN : M ≤ N := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, j⟩, rfl⟩
    change F g j ∈ N
    rw [pi_eq_sum_univ (F g j)]
    refine N.sum_mem fun i _ ↦ ?_
    have hcC : ‖F g j i‖ ≤ C :=
      ((norm_le_pi_norm (F g j) i).trans (norm_le_pi_norm (F g) j)).trans (hC g (Set.mem_univ g))
    have hle : ‖(p : ℚ_[p]) ^ a * F g j i‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ hp, mul_one]
      exact hcC.trans ha.le
    let c : ℤ_[p] := ⟨_, hle⟩
    have he' : F g j i • (Pi.single i 1 : Fin r → ℚ_[p]) =
        c • (((p : ℚ_[p]) ^ a)⁻¹ • Pi.single i 1) := by
      rw [← algebraMap_smul ℚ_[p] c, smul_smul]
      change _ = ((p : ℚ_[p]) ^ a * F g j i * ((p : ℚ_[p]) ^ a)⁻¹) • _
      rw [mul_comm ((p : ℚ_[p]) ^ a) (F g j i), mul_inv_cancel_right₀ hpa]
    convert N.smul_mem c (Submodule.subset_span ⟨i, rfl⟩) using 1
    rw [← he']
    congr 1
    funext k
    simp [Pi.single_apply, eq_comm]
  have hMfg : M.FG := by
    have : IsNoetherian ℤ_[p] N := isNoetherian_of_fg_of_noetherian N
      (Submodule.fg_span (Set.finite_range _))
    have : IsNoetherian ℤ_[p] M := isNoetherian_of_le hMN
    exact Module.Finite.iff_fg.1 inferInstance
  -- so `M` is a lattice, with a `ℤ_p`-basis
  let M₀ : Submodule ℤ_[p] (Fin r → ℚ_[p]) :=
    Submodule.span ℤ_[p] (Set.range (Pi.basisFun ℚ_[p] (Fin r)))
  have hM₀ : Submodule.IsLattice ℚ_[p] M₀ :=
    ⟨Submodule.fg_span (Set.finite_range _), by
      rw [Submodule.span_span_of_tower, (Pi.basisFun ℚ_[p] (Fin r)).span_eq]⟩
  have hM₀M : M₀ ≤ M := Submodule.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨(1, j), ?_⟩
    change e (W.ρ 1 (b₀ j)) = Pi.basisFun ℚ_[p] (Fin r) j
    rw [map_one]
    funext i
    rw [Pi.basisFun_apply, one_apply_eq_self, Module.Basis.equivFun_self,
      Pi.single_apply]
    simp [eq_comm])
  have hM : Submodule.IsLattice ℚ_[p] M :=
    Submodule.IsLattice.of_le_of_isLattice_of_fg ℚ_[p] hM₀M hMfg
  have : Module.Free ℤ_[p] M := Submodule.IsLattice.free (K := ℚ_[p]) M
  let bM := Module.Free.chooseBasis ℤ_[p] M
  let b' := bM.extendOfIsLattice ℚ_[p]
  let ε := b'.indexEquiv (Pi.basisFun ℚ_[p] (Fin r))
  let b'' := b'.reindex ε
  have hbM (j : Fin r) : b'' j ∈ M := by
    rw [Module.Basis.reindex_apply, Module.Basis.extendOfIsLattice_apply]
    exact (bM _).2
  -- the closed unit ball for the coordinates in `b''` is a `ℤ_p`-submodule containing `M`
  let S : Submodule ℤ_[p] (Fin r → ℚ_[p]) :=
    { carrier := {y | ∀ i, ‖b''.repr y i‖ ≤ 1}
      add_mem' := fun {x y} hx hy i ↦ by
        rw [map_add, Finsupp.add_apply]
        exact (Padic.nonarchimedean _ _).trans (max_le (hx i) (hy i))
      zero_mem' := fun i ↦ by simp
      smul_mem' := fun c x hx i ↦ by
        change ‖b''.repr (c • x) i‖ ≤ 1
        rw [← algebraMap_smul ℚ_[p] c x, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
        simpa using mul_le_mul (PadicInt.norm_le_one c) (hx i) (norm_nonneg _) zero_le_one }
  have hMS : M ≤ S := by
    intro y hy
    have hy' : y = ∑ k, bM.repr ⟨y, hy⟩ k • (bM k : Fin r → ℚ_[p]) := by
      conv_lhs => rw [show y = ((⟨y, hy⟩ : M) : Fin r → ℚ_[p]) from rfl, ← bM.sum_repr ⟨y, hy⟩]
      rw [Submodule.coe_sum]
      rfl
    rw [hy']
    refine S.sum_mem fun k _ ↦ S.smul_mem _ fun i ↦ ?_
    have hk : (bM k : Fin r → ℚ_[p]) = b'' (ε k) := by
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply,
        Module.Basis.extendOfIsLattice_apply]
    rw [hk, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨b''.map e.symm, fun g i j ↦ ?_⟩
  rw [mat, LinearMap.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply]
  exact hMS (hstable g _ (hbM j)) i

/-- **Rationalization.** If `H^i(G, ℤ_p^d)` is killed by a nonzero integer, for the lattice
spanned by a basis `b` of `W` in which `G` acts by integral matrices, then `H^i(G, W) = 0`:
every class of `H^i(G, W)` is, up to a power of `p`, the image of an integral class
(`exists_pow_smul_eq_cohomologySpecialization`), and `H^i(G, W)` is a `ℚ_p`-vector space. -/
theorem subsingleton_continuousCohomology_of_nsmul_eq_zero [IsTopologicalGroup G] [CompactSpace G]
    (i : ℕ) {N : ℕ}
    (hN : N ≠ 0) (h : ∀ x : continuousCohomology i (intRep (intMat b hb hc)), N • x = 0) :
    Subsingleton (continuousCohomology i W) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨a, x, hx⟩ := exists_pow_smul_eq_cohomologySpecialization (latticeMap b hb hc)
    (latticeMap_equivariant b hb hc) (isOpenEmbedding_latticeMap b hb hc)
    (exists_pow_smul_mem_range_latticeMap b hb hc) i c
  have h1 : (N : ℚ_[p]) • ((p : ℚ_[p]) ^ a • c) = 0 := by
    rw [hx, Nat.cast_smul_eq_nsmul, ← map_nsmul, h x, map_zero]
  rw [smul_smul] at h1
  refine (smul_eq_zero.1 h1).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero a
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))

end Rational

end SectionConjecture.Standard.LatticeLevels
