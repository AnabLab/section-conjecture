import SectionConjecture.PartI.IntegralMeasure
import SectionConjecture.PartI.SplitRank
import SectionConjecture.PartI.SplitRankAlgebra

/-!
# Rank uniform in both levels (draft Proposition 4.4)

We work in the coordinates of `layer.tex`, with `c = k + 1`. Split the free quotient
`T → U` and choose a basis of `L` whose first vector reduces into `W ∖ {0}`. Any
nonzero `W` allows such a choice by extending a basis modulo `p` and lifting it.
The sum over the line of this vector in the average defining `E` vanishes under
`τ` by the sum of the `p`-th roots of unity. Thus `τ E = τ` over `ℚ_[p]`
and neither `W` nor `E` occurs in the bound.

We use the underlying free modules of the group rings. The affine action is on
the full level. Only its output is projected, so no stability of the splitting,
`L` or `W` under the linear group is required.
-/

noncomputable section

namespace SectionConjecture.PartI.SplitRank

open Matrix Polynomial
open TauCeti.completedGroupAlgebra (of proj)

set_option autoImplicit false

/-- The first coordinate of `L`, the other `k` coordinates of `L`, and those of `U`. -/
abbrev Index (k f : ℕ) := (Unit ⊕ Fin k) ⊕ Fin f

/-- The full level `T_n` in a basis indexed by `ι`. -/
abbrev Level (p : ℕ) (ι : Type) (n : ℕ) := ι → ZMod (p ^ n)

/-- The permutation module `M_n = ℤ_p[T_n]`. -/
abbrev M (p : ℕ) [Fact p.Prime] (ι : Type) (n : ℕ) := Level p ι n →₀ ℤ_[p]

/-- The coordinates left after evaluation at the first basis vector of `L`. -/
abbrev Tail (p k f b n : ℕ) := Level p (Fin k) b × Level p (Fin f) n

/-- The split level `T_{b,n} = T / (p^b L + p^n T)` for `b ≤ n`. -/
abbrev SplitLevel (p k f b n : ℕ) := ZMod (p ^ b) × Tail p k f b n

section Levels

variable (p : ℕ) [Fact p.Prime] (ι : Type) (k f : ℕ) {b n : ℕ}

/-- Pushforward along the full reduction to level `n - 1`. -/
def down (n : ℕ) : M p ι n →ₗ[ℤ_[p]] M p ι (n - 1) :=
  Finsupp.lmapDomain ℤ_[p] ℤ_[p] fun x i =>
    ZMod.castHom (pow_dvd_pow p (Nat.sub_le n 1)) _ (x i)

/-- The integral new layer `M_n^{new}` of draft `prop:splitrank`. -/
def newLayer (n : ℕ) : Submodule ℤ_[p] (M p ι n) :=
  LinearMap.ker (down p ι n)

/-- Differences within one fibre belong to the new layer. -/
theorem sub_single_mem_newLayer (x y : Level p ι n)
    (h : ∀ i, ZMod.castHom (pow_dvd_pow p (Nat.sub_le n 1)) (ZMod (p ^ (n - 1))) (x i) =
      ZMod.castHom (pow_dvd_pow p (Nat.sub_le n 1)) _ (y i)) :
    Finsupp.single x (1 : ℤ_[p]) - Finsupp.single y 1 ∈ newLayer p ι n := by
  rw [newLayer, LinearMap.mem_ker, map_sub, sub_eq_zero]
  simp only [down, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (fun z => Finsupp.single z (1 : ℤ_[p])) (funext h)

/-- Projection to the split level, reducing just the `L` coordinates. -/
def project (hbn : b ≤ n) (x : Level p (Index k f) n) : SplitLevel p k f b n :=
  let red := ZMod.castHom (pow_dvd_pow p hbn) (ZMod (p ^ b))
  (red (x (.inl (.inl ()))), fun i => red (x (.inl (.inr i))), fun j => x (.inr j))

/-- The pushforward `π_{n,*}` to the split level. -/
def push (hbn : b ≤ n) : M p (Index k f) n →ₗ[ℤ_[p]] (SplitLevel p k f b n →₀ ℤ_[p]) :=
  Finsupp.lmapDomain ℤ_[p] ℤ_[p] (project p k f hbn)

/-- Pushforward preserves the coefficient of a point mass. -/
@[simp]
theorem push_single (hbn : b ≤ n) (x : Level p (Index k f) n) (r : ℤ_[p]) :
    push p k f hbn (Finsupp.single x r) = Finsupp.single (project p k f hbn x) r :=
  Finsupp.mapDomain_single

/-- The cyclotomic coefficient ring `ℤ_p[ζ_{p^b}]` of draft `eq:tausplit`. -/
abbrev Coeff (b : ℕ) := AdjoinRoot (cyclotomic (p ^ b) ℤ_[p])

/-- The class of the indeterminate in the cyclotomic ring. -/
def zeta (b : ℕ) : Coeff p b := AdjoinRoot.root _

/-- The distinguished root has exact order `p^b`. -/
theorem isPrimitiveRoot_zeta (b : ℕ) : IsPrimitiveRoot (zeta p b) (p ^ b) := by
  constructor
  · have h : AdjoinRoot.mk (cyclotomic (p ^ b) ℤ_[p]) (X ^ (p ^ b) - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one _ _)
    simpa only [map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero, zeta] using h
  · intro m hm
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ_[p]) (p ^ b)
    let i := (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])
    have he : (cyclotomic (p ^ b) ℤ_[p]).eval₂ i ξ = 0 := by
      rw [← eval_map, map_cyclotomic]
      exact (hξ.isRoot_cyclotomic (NeZero.pos _)).eq_zero
    apply hξ.dvd_of_pow_eq_one
    simpa only [zeta, map_pow, AdjoinRoot.lift_root, map_one] using
      congrArg (AdjoinRoot.lift i ξ he) hm

/-- The target `R_n` of draft `eq:tausplit`, with its dependence on `b` explicit. -/
abbrev R (b n : ℕ) := Tail p k f b n →₀ Coeff p b

/-- Evaluation of the first coordinate as in draft `eq:tausplit`. -/
def tau (b n : ℕ) : (SplitLevel p k f b n →₀ ℤ_[p]) →ₗ[ℤ_[p]] R p k f b n :=
  Finsupp.linearCombination ℤ_[p] fun y => Finsupp.single y.2 (zeta p b ^ y.1.val)

/-- Evaluation on the standard basis. -/
@[simp]
theorem tau_single (y : SplitLevel p k f b n) :
    tau p k f b n (Finsupp.single y 1) = Finsupp.single y.2 (zeta p b ^ y.1.val) := by
  rw [tau, Finsupp.linearCombination_single, one_smul]

end Levels

section Affine

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The block membership condition of `PartI/UniformAffine.lean` for `Γ = T ⋊ G`. -/
def IsAffineGroup (G : Subgroup (Matrix ι ι ℤ_[p])ˣ)
    (Γ : Subgroup (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p])ˣ) : Prop :=
  ∀ g, g ∈ Γ ↔ ∃ h ∈ G, ∃ a : Matrix ι Unit ℤ_[p], g.val = fromBlocks h.val a 0 1

variable (Γ : Subgroup (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p])ˣ) (n : ℕ)

/-- Reduction of the entire affine matrix, including the translation column. -/
def reduceMatrix : Γ →* Matrix (ι ⊕ Unit) (ι ⊕ Unit) (ZMod (p ^ n)) :=
  (PadicInt.toZModPow n).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp Γ.subtype)

private theorem isOpen_ker_reduceMatrix : IsOpen ((reduceMatrix Γ n).ker : Set Γ) := by
  let I := RingHom.ker (PadicInt.toZModPow (p := p) n)
  have hI : IsOpen (I : Set ℤ_[p]) := by
    simpa only [I, PadicInt.ker_toZModPow, PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow] using IsLocalRing.isOpen_maximalIdeal_pow ℤ_[p] n
  have he : ((reduceMatrix Γ n).ker : Set Γ) =
      (fun g : Γ => g.val.val - 1) ⁻¹' (I : Set ℤ_[p]).matrix := by
    ext g
    change (PadicInt.toZModPow n).mapMatrix g.val.val = 1 ↔
      ∀ i j, (g.val.val - 1) i j ∈ I
    rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := p) n).mapMatrix, ← map_sub,
      ← Matrix.ext_iff]
    rfl
  rw [he]
  exact hI.matrix.preimage ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const)

/-- The open normal congruence kernel at level `n` in `Γ`. -/
def congruence : OpenNormalSubgroup Γ :=
  ⟨⟨(reduceMatrix Γ n).ker, isOpen_ker_reduceMatrix Γ n⟩, inferInstance⟩

/-- The reduced matrices on the congruence quotient. -/
def quotientMatrix : (Γ ⧸ (congruence Γ n).toSubgroup) →*
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) (ZMod (p ^ n)) :=
  QuotientGroup.lift _ (reduceMatrix Γ n) le_rfl

variable {Γ} {G : Subgroup (Matrix ι ι ℤ_[p])ˣ}

private def augment (x : Level p ι n) : ι ⊕ Unit → ZMod (p ^ n) :=
  Sum.elim x (fun _ => 1)

/-- The reduced affine map `x ↦ a + h x` on the full level. -/
def affine (h : (Matrix ι ι ℤ_[p])ˣ) (a : Matrix ι Unit ℤ_[p]) (x : Level p ι n) :
    Level p ι n :=
  (fun i => PadicInt.toZModPow n (a i ())) + (h.val.map (PadicInt.toZModPow n)) *ᵥ x

private theorem quotientMatrix_mulVec (g : Γ) (h : (Matrix ι ι ℤ_[p])ˣ)
    (a : Matrix ι Unit ℤ_[p]) (hg : g.val.val = fromBlocks h.val a 0 1) (x : Level p ι n) :
    quotientMatrix Γ n g *ᵥ augment n x = augment n (affine n h a x) := by
  change g.val.val.map (PadicInt.toZModPow n) *ᵥ augment n x = _
  rw [hg, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _), fromBlocks_mulVec, zero_mulVec, one_mulVec,
    zero_add, add_comm]
  funext i
  cases i with
  | inl i =>
    change (a.map (PadicInt.toZModPow n) *ᵥ (fun _ : Unit => 1)) i + _ = _
    simp [affine, mulVec, dotProduct, augment]
  | inr => rfl

private def act (g : Γ ⧸ (congruence Γ n).toSubgroup) (x : Level p ι n) : Level p ι n :=
  (quotientMatrix Γ n g *ᵥ augment n x) ∘ Sum.inl

private theorem augment_act (hΓ : IsAffineGroup G Γ)
    (g : Γ ⧸ (congruence Γ n).toSubgroup) (x : Level p ι n) :
    augment n (act n g x) = quotientMatrix Γ n g *ᵥ augment n x := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨h, _, a, ha⟩ := (hΓ γ.val).mp γ.property
  rw [act, quotientMatrix_mulVec n γ h a ha]
  rfl

/-- The congruence quotient acts by multiplication on augmented columns `(x, 1)`. -/
@[instance_reducible]
def affineAction (hΓ : IsAffineGroup G Γ) :
    MulAction (Γ ⧸ (congruence Γ n).toSubgroup) (Level p ι n) where
  smul := act n
  one_smul x := by
    change act n (1 : Γ ⧸ (congruence Γ n).toSubgroup) x = x
    rw [act, map_one, one_mulVec]
    rfl
  mul_smul g h x := by
    change (quotientMatrix Γ n (g * h) *ᵥ augment n x) ∘ Sum.inl =
      (quotientMatrix Γ n g *ᵥ augment n (act n h x)) ∘ Sum.inl
    rw [augment_act n hΓ, mulVec_mulVec, map_mul]

/-- The integral measure action `ρ_n` of draft `prop:splitrank`. -/
def rho (hΓ : IsAffineGroup G Γ) : IntegralMeasure p Γ →ₐ[ℤ_[p]] Module.End ℤ_[p] (M p ι n) :=
  letI := affineAction n hΓ
  IntegralMeasure.permutationSpecialization (congruence Γ n)

/-- At a Dirac measure, `ρ_n` takes `r δ_x` to `r δ_{a + h x}`. -/
theorem rho_of_single (hΓ : IsAffineGroup G Γ) (g : Γ) (h : (Matrix ι ι ℤ_[p])ˣ)
    (a : Matrix ι Unit ℤ_[p]) (hg : g.val.val = fromBlocks h.val a 0 1)
    (x : Level p ι n) (r : ℤ_[p]) :
    rho n hΓ (of ℤ_[p] Γ g) (Finsupp.single x r) = Finsupp.single (affine n h a x) r := by
  let _ := affineAction n hΓ
  rw [rho, IntegralMeasure.permutationSpecialization_of_single]
  change Finsupp.single (act n (g : Γ ⧸ (congruence Γ n).toSubgroup) x) r = _
  rw [act, quotientMatrix_mulVec n g h a hg]
  rfl

end Affine

section Rank

variable {p : ℕ} [Fact p.Prime] {k f b n : ℕ}
  {G : Subgroup (Matrix (Index k f) (Index k f) ℤ_[p])ˣ}
  {Γ : Subgroup (Matrix (Index k f ⊕ Unit) (Index k f ⊕ Unit) ℤ_[p])ˣ}

/-- The integral map `L_n` in draft Proposition 4.4. Taking the primitive part
divides by the greatest power of `p` dividing the measure. -/
def splitMap (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0)
    (hbn : b ≤ n) : M p (Index k f) n →ₗ[ℤ_[p]] R p k f b n :=
  tau p k f b n ∘ₗ push p k f hbn ∘ₗ rho n hΓ (μ.primitivePart hμ)

/-- The dimension of the span of a family of vectors over the residue field. -/
def spanRank (p : ℕ) [Fact p.Prime] {V W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (v : V → W) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v))

/-- Dimension of the span of a family after reduction in the ambient module. -/
def modPRank {V W : Type} [AddCommGroup W] [Module ℤ_[p] W] (v : V → W) : ℕ :=
  letI : Module (ZMod p) (QuotSMulTop (p : ℤ_[p]) W) :=
    AddCommGroup.zmodModule fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
      exact Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator W (p : ℤ_[p])) x
  let red : V → QuotSMulTop (p : ℤ_[p]) W := fun x => Submodule.Quotient.mk (v x)
  spanRank p red

/-- Rank modulo `p` on the integral new layer, reduced in the full target `R_n / p R_n`. -/
def newRank (L : M p (Index k f) n →ₗ[ℤ_[p]] R p k f b n) : ℕ :=
  modPRank (p := p) fun x : newLayer p (Index k f) n => L x

omit [Fact p.Prime] in
/-- A finitely generated `ℤ_p`-module killed by `p` is finite over `𝔽_p`. -/
theorem finite_zmod_of_finite [Fact p.Prime] {W : Type} [AddCommGroup W] [Module ℤ_[p] W]
    [Module (ZMod p) W] [Module.Finite ℤ_[p] W] (hp : ∀ w : W, (p : ℤ_[p]) • w = 0) :
    Module.Finite (ZMod p) W := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := W)
  refine ⟨⟨S, Submodule.eq_top_iff'.mpr fun w => ?_⟩⟩
  have hw : w ∈ Submodule.span ℤ_[p] (S : Set W) := hS ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    have hc : c - ((PadicInt.toZMod c).val : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      have := PadicInt.toZMod_spec c
      rwa [ZMod.cast_eq_val] at this
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hc
    obtain ⟨d, hd⟩ := hc
    have hc' : c = ((PadicInt.toZMod c).val : ℤ_[p]) + d * p := by rw [hd]; ring
    have : c • x = ((PadicInt.toZMod c).val : ZMod p) • x := by
      calc c • x = (((PadicInt.toZMod c).val : ℤ_[p]) + d * p) • x := congrArg (· • x) hc'
        _ = ((PadicInt.toZMod c).val : ℤ_[p]) • x := by
          rw [add_smul, mul_smul, hp, smul_zero, add_zero]
        _ = _ := by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    rw [this]
    exact Submodule.smul_mem _ _ hx

private theorem finrank_span_comp_le {M Q V : Type} [AddCommGroup M] [hM : Module (ZMod p) M]
    [hfin : Module.Finite (ZMod p) M] [AddCommGroup Q] [Module (ZMod p) Q] (red : V → M)
    (φ : M →ₗ[ZMod p] Q) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (φ ∘ red))) ≤
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range red)) := by
  rw [Set.range_comp, ← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

open scoped Pointwise in
/-- An additive map to an `𝔽_p`-space bounds the rank modulo `p` from below. -/
theorem finrank_span_le_modPRank {V W Q : Type} [AddCommGroup W] [Module ℤ_[p] W]
    [Module.Finite ℤ_[p] W] [AddCommGroup Q] [Module (ZMod p) Q]
    (v : V → W) (θ : W →+ Q) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (θ ∘ v))) ≤
      modPRank (p := p) v := by
  let N : Submodule ℤ_[p] W := (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] W)
  have hp : ∀ x : QuotSMulTop (p : ℤ_[p]) W, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator W (p : ℤ_[p])) x
  let inst : Module (ZMod p) (QuotSMulTop (p : ℤ_[p]) W) := AddCommGroup.zmodModule hp
  have hfin : Module.Finite (ZMod p) (QuotSMulTop (p : ℤ_[p]) W) :=
    finite_zmod_of_finite fun w =>
      Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator W (p : ℤ_[p])) w
  have hker : N.toAddSubgroup ≤ θ.ker := by
    intro w hw
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      (Submodule.mem_toAddSubgroup N |>.mp hw)
    rw [AddMonoidHom.mem_ker, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul]
  let θ' : QuotSMulTop (p : ℤ_[p]) W →+ Q := QuotientAddGroup.lift N.toAddSubgroup θ hker
  let red : V → QuotSMulTop (p : ℤ_[p]) W := fun x => Submodule.Quotient.mk (v x)
  exact finrank_span_comp_le (hM := inst) (hfin := hfin) red (θ'.toZModLinearMap p)

/-- The point mass `δ_y` as the polynomial `(1 + X)^y` over `𝔽_p`, with the exponents
represented in `[0, p^n)` (draft `prop:splitrank`, `layer.tex` l.50–58). -/
def monPoly {ι : Type} [Fintype ι] (y : Level p ι n) : MvPolynomial ι (ZMod p) :=
  ∏ i, (1 + MvPolynomial.X i) ^ (y i).val

/-- The truncation orders of `R_n / p` (`layer.tex` l.62–68): `φ(p^b)` for `Y_1`, `p^b` for
the other `Y_i` and `p^n` for the `Z_j`. -/
def truncOrders (p k f b n : ℕ) : Index k f → ℕ :=
  splitTrunc (Sum.elim (fun _ => p ^ b - p ^ (b - 1)) fun _ => p ^ b) (p ^ n)

/-- The truncated polynomial ring `R_n / p` of `layer.tex` l.62–68. -/
abbrev TruncRing (p : ℕ) [Fact p.Prime] (k f b n : ℕ) :=
  MvPolynomial (Index k f) (ZMod p) ⧸ truncIdeal (k := ZMod p) (truncOrders p k f b n)

theorem X_pow_mem_truncIdeal {k f b n : ℕ} (i : Index k f) {m : ℕ}
    (h : truncOrders p k f b n i ≤ m) :
    (MvPolynomial.X i : MvPolynomial (Index k f) (ZMod p)) ^ m ∈
      truncIdeal (truncOrders p k f b n) := by
  rw [← Nat.add_sub_cancel' h, pow_add]
  refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, ?_⟩)
  simp [MvPolynomial.X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem truncOrders_le_pow_b {k f b n : ℕ} (i : Unit ⊕ Fin k) :
    truncOrders p k f b n (.inl i) ≤ p ^ b := by
  rcases i with _ | _ <;> simp [truncOrders, splitTrunc]

theorem truncOrders_le_pow_n {k f b n : ℕ} (hbn : b ≤ n) (i : Index k f) :
    truncOrders p k f b n i ≤ p ^ n := by
  rcases i with i | _
  · exact (truncOrders_le_pow_b i).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hbn)
  · simp [truncOrders, splitTrunc]

/-- Exponents of `1 + X_i` only matter modulo `p^m` when `X_i^{p^m}` is truncated. -/
theorem mk_one_add_X_pow_congr {σ : Type} {I : Ideal (MvPolynomial σ (ZMod p))} (i : σ)
    {m : ℕ} (hX : (MvPolynomial.X i) ^ p ^ m ∈ I) {a a' : ℕ} (h : a % p ^ m = a' % p ^ m) :
    Ideal.Quotient.mk I ((1 + MvPolynomial.X i) ^ a) =
      Ideal.Quotient.mk I ((1 + MvPolynomial.X i) ^ a') := by
  have h1 : Ideal.Quotient.mk I ((1 + MvPolynomial.X i) ^ p ^ m) = 1 := by
    rw [add_pow_char_pow, one_pow, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hX, add_zero,
      map_one]
  have key (c : ℕ) : Ideal.Quotient.mk I ((1 + MvPolynomial.X i) ^ c) =
      Ideal.Quotient.mk I ((1 + MvPolynomial.X i) ^ (c % p ^ m)) := by
    conv_lhs => rw [← Nat.mod_add_div c (p ^ m), pow_add, pow_mul, map_mul,
      map_pow _ ((1 + MvPolynomial.X i) ^ p ^ m), h1, one_pow, mul_one]
  rw [key a, key a', h]

/-- The class of `ζ_{p^b} ↦ 1 + Y_1` (`layer.tex` l.69). Since `Φ_{p^b} ≡ (X - 1)^{φ(p^b)}`
modulo `p`, this is well defined in the truncated ring. -/
def zetaHom (b n : ℕ) (hb : 1 ≤ b) : Coeff p b →+* TruncRing p k f b n :=
  AdjoinRoot.lift ((Ideal.Quotient.mk _).comp (MvPolynomial.C.comp PadicInt.toZMod))
    (Ideal.Quotient.mk _ (1 + MvPolynomial.X (.inl (.inl ())))) (by
      rw [← Polynomial.hom_eval₂, ← Polynomial.eval_map, Polynomial.map_cyclotomic,
        show p ^ b = p ^ b * 1 by ring, Polynomial.cyclotomic_mul_prime_pow_eq _
          (Nat.Prime.not_dvd_one Fact.out) hb, Polynomial.cyclotomic_one, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, add_sub_cancel_left,
        Ideal.Quotient.eq_zero_iff_mem]
      exact X_pow_mem_truncIdeal _ (by simp [truncOrders, splitTrunc]))

/-- The tail monomial `(1 + Y')^{t_1} (1 + Z)^{t_2}`. -/
def tailPoly {b n : ℕ} (t : Tail p k f b n) : MvPolynomial (Index k f) (ZMod p) :=
  (∏ i, (1 + MvPolynomial.X (.inl (.inr i))) ^ (t.1 i).val) *
    ∏ j, (1 + MvPolynomial.X (.inr j)) ^ (t.2 j).val

/-- The additive map `R_n → R_n / p` in polynomial coordinates. -/
def thetaMap (b n : ℕ) (hb : 1 ≤ b) : R p k f b n →+ TruncRing p k f b n :=
  Finsupp.liftAddHom fun t =>
    (AddMonoidHom.mulRight (Ideal.Quotient.mk _ (tailPoly t))).comp
      (zetaHom b n hb).toAddMonoidHom

/-- The composite `M_n → R_n → R_n / p` on point masses: `δ_y ↦ (1 + X)^y`. -/
theorem thetaMap_tau_push_single {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (y : Level p (Index k f) n)
    (r : ℤ_[p]) :
    thetaMap b n hb (tau p k f b n (push p k f hbn (Finsupp.single y r))) =
      PadicInt.toZMod r • Ideal.Quotient.mk _ (monPoly y) := by
  let I := truncIdeal (k := ZMod p) (truncOrders p k f b n)
  have hc (i : Unit ⊕ Fin k) (z : ZMod (p ^ n)) :
      Ideal.Quotient.mk I ((1 + MvPolynomial.X (.inl i)) ^
          (ZMod.castHom (pow_dvd_pow p hbn) (ZMod (p ^ b)) z).val) =
        Ideal.Quotient.mk I ((1 + MvPolynomial.X (.inl i)) ^ z.val) := by
    refine mk_one_add_X_pow_congr _ (X_pow_mem_truncIdeal _ (truncOrders_le_pow_b i)) ?_
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_mod]
  rw [push_single, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, tau_single,
    Finsupp.smul_single, thetaMap, Finsupp.liftAddHom_apply_single]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Algebra.smul_def, map_mul, map_pow,
    AdjoinRoot.algebraMap_eq, zetaHom, AdjoinRoot.lift_of, zeta, AdjoinRoot.lift_root,
    RingHom.comp_apply, Function.comp_apply, mul_one]
  rw [Algebra.algebraMap_self, RingHom.id_apply]
  rw [show PadicInt.toZMod r • Ideal.Quotient.mk I (monPoly y) =
      Ideal.Quotient.mk I (MvPolynomial.C (PadicInt.toZMod r) * monPoly y) by
    rw [← MvPolynomial.smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk (ZMod p), map_smul],
    map_mul, mul_assoc]
  congr 1
  simp only [monPoly, tailPoly, project, Fintype.prod_sum_type, Finset.univ_unique,
    Finset.prod_singleton, map_mul, map_prod, ← map_pow]
  simp only [I] at hc
  simp only [hc, mul_assoc]
  rfl

/-- The affine action of a class on the full level. -/
def actOn (hΓ : IsAffineGroup G Γ) (γ : Γ ⧸ (congruence Γ n).toSubgroup)
    (y : Level p (Index k f) n) : Level p (Index k f) n :=
  letI := affineAction n hΓ
  γ • y

/-- The measure action `ρ_n` on a point mass, as a finite sum over the congruence quotient. -/
theorem rho_apply_single (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ)
    (y : Level p (Index k f) n) (r : ℤ_[p]) :
    rho n hΓ μ (Finsupp.single y r) =
      (proj ℤ_[p] Γ (congruence Γ n) μ).coeff.sum fun γ c =>
        Finsupp.single (actOn hΓ γ y) (c * r) := by
  obtain ⟨F, hF⟩ : ∃ F, rho n hΓ = IntegralMeasure.specializeQuotient (congruence Γ n) F :=
    ⟨_, rfl⟩
  have hFγ (γ : Γ ⧸ (congruence Γ n).toSubgroup) :
      F γ (Finsupp.single y r) = Finsupp.single (actOn hΓ γ y) r := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    rw [← IntegralMeasure.specializeQuotient_of (R := ℤ_[p]) (congruence Γ n) F g, ← hF]
    let _ := affineAction n hΓ
    exact IntegralMeasure.permutationSpecialization_of_single (congruence Γ n) g y r
  rw [hF, IntegralMeasure.specializeQuotient, AlgHom.comp_apply, MonoidAlgebra.lift_apply,
    Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [LinearMap.smul_apply, hFγ, Finsupp.smul_single, smul_eq_mul]

theorem exists_affine_rep (hΓ : IsAffineGroup G Γ) (γ : Γ ⧸ (congruence Γ n).toSubgroup) :
    ∃ (h : (Matrix (Index k f) (Index k f) ℤ_[p])ˣ) (a : Matrix (Index k f) Unit ℤ_[p]),
      ∀ y, actOn hΓ γ y = affine n h a y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
  obtain ⟨h, _, a, ha⟩ := (hΓ g.val).mp g.property
  refine ⟨h, a, fun y => ?_⟩
  change act n (g : Γ ⧸ (congruence Γ n).toSubgroup) y = _
  rw [act, quotientMatrix_mulVec n g h a ha]
  rfl

theorem actOn_add (hΓ : IsAffineGroup G Γ) (γ : Γ ⧸ (congruence Γ n).toSubgroup)
    (y z : Level p (Index k f) n) :
    actOn hΓ γ (y + z) = actOn hΓ γ y + (actOn hΓ γ z - actOn hΓ γ 0) := by
  obtain ⟨h, a, hh⟩ := exists_affine_rep hΓ γ
  simp only [hh, affine, Matrix.mulVec_add, Matrix.mulVec_zero, add_zero]
  abel

/-- The linear part `z ↦ h z` of the affine action of a class. -/
def linOn (hΓ : IsAffineGroup G Γ) (γ : Γ ⧸ (congruence Γ n).toSubgroup) :
    Level p (Index k f) n →+ Level p (Index k f) n where
  toFun z := actOn hΓ γ z - actOn hΓ γ 0
  map_zero' := sub_self _
  map_add' y z := by
    rw [actOn_add hΓ γ y z]
    abel

theorem actOn_add_eq (hΓ : IsAffineGroup G Γ) (γ : Γ ⧸ (congruence Γ n).toSubgroup)
    (y z : Level p (Index k f) n) : actOn hΓ γ (y + z) = actOn hΓ γ y + linOn hΓ γ z :=
  actOn_add hΓ γ y z

theorem linOn_eq_mulVec (hΓ : IsAffineGroup G Γ) (γ : Γ ⧸ (congruence Γ n).toSubgroup)
    (h : (Matrix (Index k f) (Index k f) ℤ_[p])ˣ) (a : Matrix (Index k f) Unit ℤ_[p])
    (hh : ∀ y, actOn hΓ γ y = affine n h a y) (z : Level p (Index k f) n) :
    linOn hΓ γ z = (h.val.map (PadicInt.toZModPow n)) *ᵥ z := by
  change actOn hΓ γ z - actOn hΓ γ 0 = _
  simp only [hh, affine, Matrix.mulVec_zero, add_zero, add_sub_cancel_left]

/-- The input `(δ_{x + w} - δ_x) * λ` of `layer.tex` l.128–131 and l.177–180. -/
def input (x w : Level p (Index k f) n) (lam : M p (Index k f) n) : M p (Index k f) n :=
  Finsupp.mapDomain (· + (x + w)) lam - Finsupp.mapDomain (· + x) lam

theorem input_mem_newLayer (x w : Level p (Index k f) n)
    (hw : ∀ i, ZMod.castHom (pow_dvd_pow p (Nat.sub_le n 1)) (ZMod (p ^ (n - 1))) (w i) = 0)
    (lam : M p (Index k f) n) : input x w lam ∈ newLayer p (Index k f) n := by
  rw [newLayer, LinearMap.mem_ker, input, map_sub, sub_eq_zero]
  simp only [down, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext z
  funext i
  simp only [Function.comp_apply, Pi.add_apply, map_add, hw i, add_zero]

/-- The map `M_n → R_n / p` of point masses `δ_y ↦ (1 + X)^y`. -/
def Phi (b n : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n) : M p (Index k f) n →+ TruncRing p k f b n :=
  (thetaMap b n hb).comp ((tau p k f b n).comp (push p k f hbn)).toAddMonoidHom

theorem Phi_single {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (y : Level p (Index k f) n) (r : ℤ_[p]) :
    Phi b n hb hbn (Finsupp.single y r) = PadicInt.toZMod r • Ideal.Quotient.mk _ (monPoly y) :=
  thetaMap_tau_push_single hb hbn y r

theorem mk_monPoly_add {b n : ℕ} (hbn : b ≤ n) (y z : Level p (Index k f) n) :
    (Ideal.Quotient.mk (truncIdeal (k := ZMod p) (truncOrders p k f b n)) (monPoly (y + z))) =
      Ideal.Quotient.mk _ (monPoly y) * Ideal.Quotient.mk _ (monPoly z) := by
  simp only [monPoly, map_prod, ← Finset.prod_mul_distrib, ← map_mul, ← pow_add]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine mk_one_add_X_pow_congr i (X_pow_mem_truncIdeal i (truncOrders_le_pow_n hbn i)) ?_
  rw [Pi.add_apply, ZMod.val_add, Nat.mod_mod]

theorem monPoly_zero : monPoly (0 : Level p (Index k f) n) = 1 := by
  simp [monPoly]

/-- **The output on an input** (`layer.tex` l.131–137, l.181–184): a sum over the
congruence quotient of the translated point mass times `(1 + X)^{h w} - 1` times the image of
`λ` under the linear part. -/
theorem Phi_rho_input (hΓ : IsAffineGroup G Γ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (μ : IntegralMeasure p Γ) (x w : Level p (Index k f) n) (lam : M p (Index k f) n) :
    Phi b n hb hbn (rho n hΓ μ (input x w lam)) =
      (proj ℤ_[p] Γ (congruence Γ n) μ).coeff.sum fun γ c =>
        PadicInt.toZMod c • (Ideal.Quotient.mk _ (monPoly (actOn hΓ γ x)) *
          (Ideal.Quotient.mk _ (monPoly (linOn hΓ γ w)) - 1) *
          lam.sum fun z d => PadicInt.toZMod d • Ideal.Quotient.mk _ (monPoly (linOn hΓ γ z))) := by
  induction lam using Finsupp.induction_linear with
  | zero => simp [input]
  | add u v hu hv =>
    have hi : input x w (u + v) = input x w u + input x w v := by
      simp only [input, Finsupp.mapDomain_add]
      abel
    rw [hi, map_add, map_add, hu, hv, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun γ _ => ?_
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), mul_add, smul_add]
  | single z d =>
    simp only [input, Finsupp.mapDomain_single, map_sub, rho_apply_single, map_finsuppSum,
      Phi_single, ← Finsupp.sum_sub]
    refine Finsupp.sum_congr fun γ _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    rw [show z + (x + w) = x + (w + z) by abel, add_comm z x, actOn_add_eq, actOn_add_eq,
      map_add, mk_monPoly_add hbn, mk_monPoly_add hbn, mk_monPoly_add hbn, mul_smul_comm,
      smul_smul, ← smul_sub]
    congr 1
    · exact map_mul _ _ _
    · ring

/-- The linear part of a class, as a character of the group algebra of the full level. -/
def linHom (hΓ : IsAffineGroup G Γ) {b : ℕ} (hbn : b ≤ n) (γ : Γ ⧸ (congruence Γ n).toSubgroup) :
    Multiplicative (Level p (Index k f) n) →* TruncRing p k f b n where
  toFun z := Ideal.Quotient.mk _ (monPoly (linOn hΓ γ z.toAdd))
  map_one' := by simp [monPoly_zero]
  map_mul' y z := by simp only [toAdd_mul, map_add, mk_monPoly_add hbn]

/-- A lift of an input multiplier modulo `p` to `ℤ_p[T_n]`. -/
def liftInput (lam : AddMonoidAlgebra (ZMod p) (Level p (Index k f) n)) : M p (Index k f) n :=
  Finsupp.mapRange (fun c : ZMod p => ((c.val : ℕ) : ℤ_[p])) (by simp) lam.coeff

theorem sum_liftInput (hΓ : IsAffineGroup G Γ) {b : ℕ} (hbn : b ≤ n)
    (γ : Γ ⧸ (congruence Γ n).toSubgroup)
    (lam : AddMonoidAlgebra (ZMod p) (Level p (Index k f) n)) :
    ((liftInput lam).sum fun z d =>
        PadicInt.toZMod d • Ideal.Quotient.mk (truncIdeal (k := ZMod p) (truncOrders p k f b n))
          (monPoly (linOn hΓ γ z))) =
      AddMonoidAlgebra.lift (ZMod p) (TruncRing p k f b n) (Level p (Index k f) n)
        (linHom hΓ hbn γ) lam := by
  rw [AddMonoidAlgebra.lift_apply, liftInput, Finsupp.sum_mapRange_index (by simp)]
  refine Finsupp.sum_congr fun z _ => ?_
  simp [linHom]

/-- The input multiplier `Q(δ_e - 1)^{p^l}` of `layer.tex` l.177–178. -/
def inputPoly (l : ℕ) (Q : MvPolynomial (Index k f) (ZMod p)) :
    AddMonoidAlgebra (ZMod p) (Level p (Index k f) n) :=
  MvPolynomial.aeval (fun i => AddMonoidAlgebra.of' (ZMod p) _ (Pi.single i 1) - 1) Q ^ p ^ l

theorem lift_inputPoly (hΓ : IsAffineGroup G Γ) {b : ℕ} (hbn : b ≤ n)
    (γ : Γ ⧸ (congruence Γ n).toSubgroup) (l : ℕ) (Q : MvPolynomial (Index k f) (ZMod p)) :
    AddMonoidAlgebra.lift (ZMod p) (TruncRing p k f b n) (Level p (Index k f) n)
        (linHom hΓ hbn γ) (inputPoly (n := n) l Q) =
      Ideal.Quotient.mk _ (MvPolynomial.aeval
        (fun i => monPoly (linOn hΓ γ (Pi.single i 1)) - 1) Q ^ p ^ l) := by
  rw [inputPoly, map_pow, MvPolynomial.comp_aeval_apply, map_pow,
    ← Ideal.Quotient.mkₐ_eq_mk (ZMod p), MvPolynomial.comp_aeval_apply]
  congr 2
  refine congrArg MvPolynomial.aeval (funext fun i => ?_)
  simp [linHom]

theorem val_pow_pred_nsmul (hn : 1 ≤ n) (w : ZMod (p ^ n)) :
    (p ^ (n - 1) • w).val = p ^ (n - 1) * (w.val % p) := by
  have hp := (Fact.out : p.Prime).two_le
  have hpn : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ]; congr 1; omega
  have hq : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  generalize w.val = a
  rw [hpn]
  exact Nat.mul_mod_mul_left _ _ _

/-- `(1 + X)^w = 1 + w · X` up to degree `2` (`layer.tex` l.182). -/
theorem monPoly_sub_linear_mem_fil {t : Index k f → ℕ} (w : Level p (Index k f) n) :
    monPoly w - 1 - ∑ l, (((w l).val : ℕ) : MvPolynomial (Index k f) (ZMod p)) *
      MvPolynomial.X l ∈ fil t 2 := by
  have := prod_sub_one_sub_sum_mem_fil (t := t) (d := 1) Finset.univ
    (fun l => (1 + MvPolynomial.X l) ^ (w l).val)
    (fun l => (((w l).val : ℕ) : MvPolynomial (Index k f) (ZMod p)) * MvPolynomial.X l)
    (fun l _ => one_add_pow_sub_mem_fil (X_mem_fil l) _)
    (fun l _ => Ideal.mul_mem_left _ _ (X_mem_fil l))
  simpa only [monPoly] using this

/-- **Forcing exact order** (`layer.tex` l.131–136): for `q = p^{n-1}` and `b < n`,
`(1 + X)^{q w} - 1 = ∑_j w_j Z_j^q` up to degree `2q`, since the `Y_i^q` are truncated. -/
theorem monPoly_pow_pred_nsmul_mem_fil {b : ℕ} (hn : 1 ≤ n) (hbn : b ≤ n - 1)
    (w : Level p (Index k f) n) :
    monPoly (p ^ (n - 1) • w) - 1 -
      ∑ j, (((w (.inr j)).val : ℕ) : MvPolynomial (Index k f) (ZMod p)) *
        MvPolynomial.X (.inr j) ^ p ^ (n - 1) ∈ fil (truncOrders p k f b n) (2 * p ^ (n - 1)) := by
  set q := p ^ (n - 1)
  have hp := (Fact.out : p.Prime).pos
  have hXq (i : Index k f) : (MvPolynomial.X i : MvPolynomial (Index k f) (ZMod p)) ^ q ∈
      fil (truncOrders p k f b n) q :=
    degFil_le_fil _ _ (mem_degFil_of_isHomogeneous (MvPolynomial.isHomogeneous_X_pow _ _))
  have hpow (i : Index k f) (m : ℕ) : (1 + MvPolynomial.X i : MvPolynomial (Index k f) (ZMod p)) ^
      (q * m) = (1 + MvPolynomial.X i ^ q) ^ m := by
    rw [pow_mul, add_pow_char_pow, one_pow]
  have key := prod_sub_one_sub_sum_mem_fil (t := truncOrders p k f b n) (d := q) Finset.univ
    (fun i => (1 + MvPolynomial.X i) ^ (q * ((w i).val % p)))
    (fun i => Sum.elim (fun _ => 0) (fun j => ((((w (.inr j)).val % p : ℕ)) :
      MvPolynomial (Index k f) (ZMod p)) * MvPolynomial.X (.inr j) ^ q) i)
    (fun i _ => by
      rcases i with a | j
      · simp only [Sum.elim_inl, sub_zero, hpow]
        apply truncIdeal_le_fil
        have hX : (MvPolynomial.X (Sum.inl a : Index k f) : MvPolynomial (Index k f) (ZMod p)) ^ q ∈
            truncIdeal (truncOrders p k f b n) :=
          X_pow_mem_truncIdeal _ ((truncOrders_le_pow_b a).trans (Nat.pow_le_pow_right hp hbn))
        obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow
          (1 + (MvPolynomial.X (Sum.inl a : Index k f) : MvPolynomial (Index k f) (ZMod p)) ^ q) 1
          ((w (Sum.inl a)).val % p)
        rw [one_pow, add_sub_cancel_left] at hc
        rw [hc]
        exact Ideal.mul_mem_right _ _ hX
      · simp only [Sum.elim_inr, hpow]
        exact one_add_pow_sub_mem_fil (hXq _) _)
    (fun i _ => by
      rcases i with a | j
      · exact zero_mem _
      · exact Ideal.mul_mem_left _ _ (hXq _))
  have e1 : monPoly (q • w) = ∏ i, (1 + MvPolynomial.X i) ^ (q * ((w i).val % p)) := by
    simp only [monPoly, Pi.smul_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    exact val_pow_pred_nsmul hn (w i)
  rw [e1]
  convert key using 2
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Finset.sum_const_zero, zero_add, Sum.elim_inr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← CharP.cast_eq_mod]

/-- The matrix of the linear part of a class modulo `p` is invertible. -/
theorem isUnit_linOn_matrix (hΓ : IsAffineGroup G Γ) (hn : 1 ≤ n)
    (γ : Γ ⧸ (congruence Γ n).toSubgroup) :
    IsUnit (Matrix.of fun l i => (((linOn hΓ γ (Pi.single i 1)) l).val : ZMod p)) := by
  obtain ⟨h, a, hh⟩ := exists_affine_rep hΓ γ
  set hm := h.val.map (PadicInt.toZModPow (p := p) n)
  have hu : IsUnit hm := h.isUnit.map (PadicInt.toZModPow (p := p) n).mapMatrix
  have he : (Matrix.of fun l i => (((linOn hΓ γ (Pi.single i 1)) l).val : ZMod p)) =
      (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)).mapMatrix hm := by
    ext l i
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      linOn_eq_mulVec hΓ γ h a hh, Matrix.mulVec_single_one, ZMod.castHom_apply,
      ZMod.cast_eq_val]
    rfl
  rw [he]
  exact hu.map _

/-- **The substituted invariant** (`layer.tex` l.181–188): for a homogeneous invariant `Q`
of degree `r`, `Q((1 + X)^{h e_i} - 1)^{p^l} = Q^{p^l}` up to degree `(r + 1) p^l`. -/
theorem aeval_linOn_pow_mem_fil (hΓ : IsAffineGroup G Γ) (hn : 1 ≤ n) {t : Index k f → ℕ}
    (γ : Γ ⧸ (congruence Γ n).toSubgroup) (l : ℕ) {Q : MvPolynomial (Index k f) (ZMod p)}
    (hQ : Q ∈ homInv) {r : ℕ} (hr : Q.IsHomogeneous r) :
    MvPolynomial.aeval (fun i => monPoly (linOn hΓ γ (Pi.single i 1)) - 1) Q ^ p ^ l -
        Q ^ p ^ l ∈ fil t ((r + 1) * p ^ l) ∧
      MvPolynomial.aeval (fun i => monPoly (linOn hΓ γ (Pi.single i 1)) - 1) Q ^ p ^ l ∈
        fil t (r * p ^ l) := by
  set A := Matrix.of fun l i => (((linOn hΓ γ (Pi.single i 1)) l).val : ZMod p)
  have hA := isUnit_linOn_matrix hΓ hn γ
  have hab (i : Index k f) : monPoly (linOn hΓ γ (Pi.single i 1)) - 1 -
      ∑ l, A l i • MvPolynomial.X l ∈ fil t 2 := by
    have := monPoly_sub_linear_mem_fil (t := t) (linOn hΓ γ (Pi.single i 1))
    convert this using 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, ← map_natCast MvPolynomial.C]
    rfl
  have hb (i : Index k f) : ∑ l, A l i • MvPolynomial.X l ∈ fil t 1 :=
    Ideal.sum_mem _ fun l _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (X_mem_fil l)
  obtain ⟨h1, -, h3⟩ := aeval_sub_aeval_mem_fil _ _ hab hb hr
  have hinv : MvPolynomial.aeval (fun i => ∑ l, A l i • MvPolynomial.X l) Q = Q :=
    hQ.2 hA.unit
  rw [hinv] at h1
  refine ⟨?_, pow_mem_fil h3 _⟩
  rw [← sub_pow_char_pow]
  exact pow_mem_fil h1 _

/-- Reduction of a `p`-adic vector to the level `n`. -/
def reduceVec {ι : Type} (n : ℕ) (v : ι → ℤ_[p]) : Level p ι n :=
  fun i => PadicInt.toZModPow n (v i)

/-- The weighted pushforward `C_j` of `layer.tex` l.110–115 at level `n`, as a polynomial with
exponents below `p^n`: the image of `α_j(h) dμ(a, h)` under `(a, h) ↦ a + h x`, where
`α_j(h) = (h v)_j mod p`. The linear part `h v` is `γ • v - γ • 0` for the affine action. -/
def weightedPush (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ) (n : ℕ)
    (v x : Index k f → ℤ_[p]) (j : Index k f) : MvPolynomial (Index k f) (ZMod p) :=
  letI := affineAction n hΓ
  (proj ℤ_[p] Γ (congruence Γ n) μ).coeff.sum fun γ c =>
    (PadicInt.toZMod c * ((γ • reduceVec n v - γ • reduceVec n 0 : Level p (Index k f) n) j).val) •
      monPoly (γ • reduceVec n x)

/-- The weighted pushforward as a sum of point masses with scalar coefficients. -/
theorem weightedPush_eq (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ)
    (v x : Index k f → ℤ_[p]) (j : Index k f) :
    weightedPush hΓ μ n v x j = (proj ℤ_[p] Γ (congruence Γ n) μ).coeff.sum fun γ c =>
      MvPolynomial.C (PadicInt.toZMod c * (((linOn hΓ γ (reduceVec n v)) j).val : ZMod p)) *
        monPoly (actOn hΓ γ (reduceVec n x)) := by
  refine Finsupp.sum_congr fun γ _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  have h0 : reduceVec (p := p) n (0 : Index k f → ℤ_[p]) = 0 := by
    funext i; simp [reduceVec]
  rw [h0]
  rfl


/-- The polynomial representative of the output on the input with multiplier `Q`. -/
def outputPoly (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ) (x v : Level p (Index k f) n)
    (l : ℕ) (Q : MvPolynomial (Index k f) (ZMod p)) : MvPolynomial (Index k f) (ZMod p) :=
  (proj ℤ_[p] Γ (congruence Γ n) μ).coeff.sum fun γ c =>
    MvPolynomial.C (PadicInt.toZMod c) * monPoly (actOn hΓ γ x) *
      (monPoly (linOn hΓ γ (p ^ (n - 1) • v)) - 1) *
      MvPolynomial.aeval (fun i => monPoly (linOn hΓ γ (Pi.single i 1)) - 1) Q ^ p ^ l

theorem Phi_rho_input_eq (hΓ : IsAffineGroup G Γ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (μ : IntegralMeasure p Γ) (x v : Level p (Index k f) n) (l : ℕ)
    (Q : MvPolynomial (Index k f) (ZMod p)) :
    Phi b n hb hbn (rho n hΓ μ (input x (p ^ (n - 1) • v) (liftInput (inputPoly l Q)))) =
      Ideal.Quotient.mk _ (outputPoly hΓ μ x v l Q) := by
  have hs (c : ZMod p) (Y : MvPolynomial (Index k f) (ZMod p)) :
      c • Ideal.Quotient.mk (truncIdeal (k := ZMod p) (truncOrders p k f b n)) Y =
        Ideal.Quotient.mk _ (MvPolynomial.C c * Y) := by
    rw [← MvPolynomial.smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk (ZMod p), map_smul]
  rw [Phi_rho_input, outputPoly, map_finsuppSum]
  refine Finsupp.sum_congr fun γ _ => ?_
  rw [sum_liftInput hΓ hbn, lift_inputPoly, ← map_one (Ideal.Quotient.mk _), ← map_sub,
    ← map_mul, ← map_mul, hs, mul_assoc, mul_assoc, mul_assoc]

/-- **The leading term of the output** (`layer.tex` l.131–137 and l.177–190): the output on
the input with multiplier `Q^{p^l}` is `P^{(n)} Q^{p^l}` up to degree `q + s + r p^l + 1`. -/
theorem outputPoly_sub_mem_fil (hΓ : IsAffineGroup G Γ) (hn : 1 ≤ n) {b : ℕ} (hbn : b ≤ n - 1)
    (μ : IntegralMeasure p Γ) (v x : Index k f → ℤ_[p]) (s l : ℕ)
    (P : Fin f → MvPolynomial (Index k f) (ZMod p)) (hsq : s < p ^ (n - 1)) (hsl : s < p ^ l)
    (hP : ∀ j, (P j).IsHomogeneous s)
    (hw : ∀ j, ∀ e ≤ s, MvPolynomial.homogeneousComponent e (weightedPush hΓ μ n v x (.inr j)) =
      if e = s then P j else 0)
    {Q : MvPolynomial (Index k f) (ZMod p)} (hQ : Q ∈ homInv) {r : ℕ} (hr : Q.IsHomogeneous r) :
    outputPoly hΓ μ (reduceVec n x) (reduceVec n v) l Q - leadingForm (p ^ (n - 1)) P * Q ^ p ^ l ∈
      fil (truncOrders p k f b n) (p ^ (n - 1) + s + r * p ^ l + 1) := by
  classical
  set t := truncOrders p k f b n
  set q := p ^ (n - 1)
  set x' := reduceVec (p := p) n x
  set v' := reduceVec (p := p) n v
  set Q' := Q ^ p ^ l
  set μn := (proj ℤ_[p] Γ (congruence Γ n) μ).coeff
  let α : (Γ ⧸ (congruence Γ n).toSubgroup) → Fin f → ZMod p := fun γ j =>
    (((linOn hΓ γ v') (.inr j)).val : ZMod p)
  let Lin : (Γ ⧸ (congruence Γ n).toSubgroup) → MvPolynomial (Index k f) (ZMod p) := fun γ =>
    ∑ j, MvPolynomial.C (α γ j) * MvPolynomial.X (.inr j) ^ q
  have hXq (j : Fin f) : (MvPolynomial.X (Sum.inr j : Index k f) :
      MvPolynomial (Index k f) (ZMod p)) ^ q ∈ fil t q :=
    degFil_le_fil _ _ (mem_degFil_of_isHomogeneous (MvPolynomial.isHomogeneous_X_pow _ _))
  have hQ' : Q' ∈ fil t (r * p ^ l) :=
    degFil_le_fil _ _ (mem_degFil_of_isHomogeneous (hr.pow _))
  -- Step 1: replace `(1 + X)^{q h v} - 1` by its linear part and the substituted invariant by `Q`.
  have step1 : outputPoly hΓ μ x' v' l Q -
      μn.sum (fun γ c => MvPolynomial.C (PadicInt.toZMod c) * monPoly (actOn hΓ γ x') * Lin γ * Q')
      ∈ fil t (q + s + r * p ^ l + 1) := by
    rw [outputPoly, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun γ _ => ?_
    obtain ⟨hS1, hS2⟩ := aeval_linOn_pow_mem_fil (t := t) hΓ hn γ l hQ hr
    set S := MvPolynomial.aeval (fun i => monPoly (linOn hΓ γ (Pi.single i 1)) - 1) Q ^ p ^ l
    have hB : monPoly (linOn hΓ γ (q • v')) - 1 - Lin γ ∈ fil t (2 * q) := by
      rw [map_nsmul]
      convert monPoly_pow_pred_nsmul_mem_fil hn hbn (linOn hΓ γ v') using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_natCast]
    have hL : Lin γ ∈ fil t q :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hXq j)
    have e : MvPolynomial.C (PadicInt.toZMod (μn γ)) * monPoly (actOn hΓ γ x') *
        (monPoly (linOn hΓ γ (q • v')) - 1) * S -
        MvPolynomial.C (PadicInt.toZMod (μn γ)) * monPoly (actOn hΓ γ x') * Lin γ * Q' =
        MvPolynomial.C (PadicInt.toZMod (μn γ)) * monPoly (actOn hΓ γ x') *
          ((monPoly (linOn hΓ γ (q • v')) - 1 - Lin γ) * S + Lin γ * (S - Q')) := by ring
    rw [e]
    refine Ideal.mul_mem_left _ _ (add_mem ?_ ?_)
    · exact fil_antitone t (by nlinarith) (mul_mem_fil hB hS2)
    · exact fil_antitone t (by nlinarith) (mul_mem_fil hL hS1)
  -- Step 2: collect the weighted pushforwards.
  have step2 : μn.sum (fun γ c =>
      MvPolynomial.C (PadicInt.toZMod c) * monPoly (actOn hΓ γ x') * Lin γ * Q') =
      ∑ j, MvPolynomial.X (.inr j) ^ q * Q' * weightedPush hΓ μ n v x (.inr j) := by
    simp only [weightedPush_eq, Finsupp.sum, Finset.mul_sum, Lin, α, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul]
    ring
  -- Step 3: compare with the leading form.
  have step3 : ∑ j, MvPolynomial.X (.inr j) ^ q * Q' * weightedPush hΓ μ n v x (.inr j) -
      leadingForm q P * Q' ∈ fil t (q + s + r * p ^ l + 1) := by
    rw [leadingForm, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hC : weightedPush hΓ μ n v x (.inr j) - P j ∈ fil t (s + 1) := by
      refine degFil_le_fil _ _ (mem_degFil_of_homogeneousComponent fun e he => ?_)
      rw [map_sub, hw j e he, MvPolynomial.homogeneousComponent_of_mem (hP j), sub_self]
    have e : MvPolynomial.X (.inr j) ^ q * Q' * weightedPush hΓ μ n v x (.inr j) -
        MvPolynomial.X (.inr j) ^ q * P j * Q' =
        MvPolynomial.X (.inr j) ^ q * Q' * (weightedPush hΓ μ n v x (.inr j) - P j) := by ring
    rw [e]
    exact fil_antitone t (by omega) (mul_mem_fil (mul_mem_fil (hXq j) hQ') hC)
  have := add_mem step1 step3
  rw [step2] at this
  convert this using 1
  ring

/-! ### Comparing levels -/

theorem reduceMatrix_apply (g : Γ) :
    reduceMatrix Γ n g = g.val.val.map (PadicInt.toZModPow n) := rfl

/-- Congruence kernels decrease with the level. -/
theorem congruence_antitone {m n : ℕ} (h : m ≤ n) : congruence Γ n ≤ congruence Γ m := by
  intro g hg
  have hg' : reduceMatrix Γ n g = 1 := hg
  change reduceMatrix Γ m g = 1
  have e : reduceMatrix Γ m g =
      (reduceMatrix Γ n g).map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))) := by
    ext i j
    simp [reduceMatrix_apply, ZMod.castHom_apply, PadicInt.cast_toZModPow m n h]
  rw [e, hg', Matrix.map_one _ (map_zero _) (map_one _)]

/-- The reduction map between congruence quotients. -/
def lvlMap {m n : ℕ} (h : m ≤ n) :
    Γ ⧸ (congruence Γ n).toSubgroup →* Γ ⧸ (congruence Γ m).toSubgroup :=
  TauCeti.QuotientGroup.mapOfLE (congruence_antitone h)

theorem quotientMatrix_lvlMap {m n : ℕ} (h : m ≤ n) (γ : Γ ⧸ (congruence Γ n).toSubgroup) :
    quotientMatrix Γ m (lvlMap h γ) =
      (quotientMatrix Γ n γ).map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
  ext i j
  change reduceMatrix Γ m g i j = (reduceMatrix Γ n g).map _ i j
  simp [reduceMatrix_apply, ZMod.castHom_apply, PadicInt.cast_toZModPow m n h]

theorem quotientMatrix_injective : Function.Injective (quotientMatrix Γ n) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  have h : reduceMatrix Γ n a = reduceMatrix Γ n b := hab
  rw [QuotientGroup.eq]
  exact (MonoidHom.eq_iff _).mp h.symm

/-- The last row of an affine matrix is `(0, 1)`. -/
theorem quotientMatrix_inr (hΓ : IsAffineGroup G Γ) (γ : Γ ⧸ (congruence Γ n).toSubgroup)
    (l : Index k f ⊕ Unit) :
    quotientMatrix Γ n γ (.inr ()) l = if l = .inr () then 1 else 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
  obtain ⟨h, _, a, ha⟩ := (hΓ g.val).mp g.property
  change (g.val.val.map (PadicInt.toZModPow n)) (.inr ()) l = _
  rw [Matrix.map_apply, ha]
  rcases l with l | ⟨⟩
  · simp [fromBlocks_apply₂₁]
  · simp [fromBlocks_apply₂₂]

theorem actOn_apply (hΓ : IsAffineGroup G Γ) (γ : Γ ⧸ (congruence Γ n).toSubgroup)
    (y : Level p (Index k f) n) (i : Index k f) :
    actOn hΓ γ y i = ∑ l, quotientMatrix Γ n γ (.inl i) l * Sum.elim y (fun _ => 1) l := rfl

theorem actOn_lvlMap (hΓ : IsAffineGroup G Γ) {m n : ℕ} (h : m ≤ n)
    (γ : Γ ⧸ (congruence Γ n).toSubgroup) (y : Level p (Index k f) n) :
    actOn hΓ (lvlMap h γ) (fun i => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (y i)) =
      fun i => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (actOn hΓ γ y i) := by
  funext i
  rw [actOn_apply, actOn_apply, quotientMatrix_lvlMap, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, Matrix.map_apply]
  rcases l with l | _
  · rfl
  · simp only [Sum.elim_inr, map_one]

theorem linOn_lvlMap (hΓ : IsAffineGroup G Γ) {m n : ℕ} (h : m ≤ n)
    (γ : Γ ⧸ (congruence Γ n).toSubgroup) (z : Level p (Index k f) n) :
    linOn hΓ (lvlMap h γ) (fun i => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (z i)) =
      fun i => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (linOn hΓ γ z i) := by
  have h0 : (0 : Level p (Index k f) m) =
      fun i => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) ((0 : Level p (Index k f) n) i) := by
    funext i
    simp
  change actOn hΓ _ _ - actOn hΓ _ 0 = _
  rw [h0, actOn_lvlMap, actOn_lvlMap]
  funext i
  change _ = ZMod.castHom _ _ ((actOn hΓ γ z - actOn hΓ γ 0) i)
  rw [Pi.sub_apply, Pi.sub_apply, map_sub]

theorem reduceVec_lvl {ι : Type} {m n : ℕ} (h : m ≤ n) (v : ι → ℤ_[p]) :
    (fun i => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (reduceVec n v i)) =
      reduceVec m v := by
  funext i
  simp [reduceVec, ZMod.castHom_apply, PadicInt.cast_toZModPow m n h]

/-- The weight `α_j(h) = (h v)_j mod p` of `layer.tex` l.75–78 at level `n`. -/
def alphaW (hΓ : IsAffineGroup G Γ) (n : ℕ) (v : Index k f → ℤ_[p]) (j : Index k f)
    (γ : Γ ⧸ (congruence Γ n).toSubgroup) : ZMod p :=
  (((linOn hΓ γ (reduceVec n v)) j).val : ZMod p)

theorem alphaW_lvlMap (hΓ : IsAffineGroup G Γ) {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n)
    (v : Index k f → ℤ_[p]) (j : Index k f) (γ : Γ ⧸ (congruence Γ n).toSubgroup) :
    alphaW hΓ m v j (lvlMap h γ) = alphaW hΓ n v j γ := by
  rw [alphaW, alphaW, ← reduceVec_lvl h, linOn_lvlMap]
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem coeff_proj_lvlMap (μ : IntegralMeasure p Γ) {m n : ℕ} (h : m ≤ n) :
    (proj ℤ_[p] Γ (congruence Γ m) μ).coeff =
      Finsupp.mapDomain (lvlMap h) (proj ℤ_[p] Γ (congruence Γ n) μ).coeff := by
  rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj (congruence_antitone h) μ]
  rfl

/-- The pushforward polynomial `∑_γ c_γ wt(γ) (1 + X)^{F γ}` of a weighted finite measure. -/
def pushPoly {Q : Type*} {σ : Type} [Fintype σ] {m : ℕ} (c : Q →₀ ℤ_[p]) (wt : Q → ZMod p)
    (F : Q → Level p σ m) : MvPolynomial σ (ZMod p) :=
  c.sum fun γ r => MvPolynomial.C (PadicInt.toZMod r * wt γ) * monPoly (F γ)

/-- **Compatibility of levels** (`layer.tex` l.54–58): the pushforward polynomials at two levels
agree modulo `X_i^{p^m}`. -/
theorem pushPoly_sub_mem_truncIdeal {Q Q' : Type*} {σ : Type} [Fintype σ] {m n : ℕ}
    (h : m ≤ n) (π : Q → Q') (c : Q →₀ ℤ_[p]) (wt : Q → ZMod p) (wt' : Q' → ZMod p)
    (F : Q → Level p σ n) (F' : Q' → Level p σ m) (hwt : ∀ γ, wt' (π γ) = wt γ)
    (hF : ∀ γ i, F' (π γ) i = ZMod.castHom (pow_dvd_pow p h) _ (F γ i)) :
    pushPoly c wt F - pushPoly (Finsupp.mapDomain π c) wt' F' ∈
      truncIdeal (k := ZMod p) (fun _ : σ => p ^ m) := by
  classical
  rw [pushPoly, pushPoly, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ r₁ r₂ => by rw [map_add, add_mul, map_add, add_mul]), Finsupp.sum, Finsupp.sum,
    ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun γ _ => ?_
  rw [hwt, ← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  rw [← Ideal.Quotient.eq]
  simp only [monPoly, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine mk_one_add_X_pow_congr i (X_pow_self_mem_truncIdeal (fun _ => p ^ m) i) ?_
  rw [hF, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_mod]

theorem coeff_pushPoly_eq {Q Q' : Type*} {σ : Type} [Fintype σ] {m n : ℕ}
    (h : m ≤ n) (π : Q → Q') (c : Q →₀ ℤ_[p]) (wt : Q → ZMod p) (wt' : Q' → ZMod p)
    (F : Q → Level p σ n) (F' : Q' → Level p σ m) (hwt : ∀ γ, wt' (π γ) = wt γ)
    (hF : ∀ γ i, F' (π γ) i = ZMod.castHom (pow_dvd_pow p h) _ (F γ i)) {ν : σ →₀ ℕ}
    (hν : ∀ i, ν i < p ^ m) :
    (pushPoly c wt F).coeff ν = (pushPoly (Finsupp.mapDomain π c) wt' F').coeff ν :=
  coeff_eq_of_sub_mem_truncIdeal (pushPoly_sub_mem_truncIdeal h π c wt wt' F F' hwt hF) hν

/-- The exponents of a pushforward polynomial at level `m` are below `p^m`. -/
theorem lt_of_mem_support_pushPoly {Q : Type*} {σ : Type} [Fintype σ] {m : ℕ}
    (c : Q →₀ ℤ_[p]) (wt : Q → ZMod p) (F : Q → Level p σ m) {ν : σ →₀ ℕ}
    (hν : ν ∈ (pushPoly c wt F).support) (i : σ) : ν i < p ^ m := by
  classical
  by_contra hge
  rw [not_lt] at hge
  refine MvPolynomial.mem_support_iff.mp hν ?_
  rw [pushPoly, Finsupp.sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [MvPolynomial.coeff_C_mul]
  refine mul_eq_zero_of_right _ (MvPolynomial.notMem_support_iff.mp fun h' => ?_)
  have := le_of_mem_support_prod_one_add_X_pow (a := fun i => (F γ i).val) h' i
  have := ZMod.val_lt (F γ i)
  omega

theorem weightedPush_eq_pushPoly (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ)
    (v x : Index k f → ℤ_[p]) (j : Index k f) :
    weightedPush hΓ μ n v x j = pushPoly (proj ℤ_[p] Γ (congruence Γ n) μ).coeff
      (alphaW hΓ n v j) (fun γ => actOn hΓ γ (reduceVec n x)) :=
  weightedPush_eq hΓ μ v x j

/-- **Stability in the level** (`layer.tex` l.54–58): coefficients below `p^m` of the weighted
pushforward do not change from level `m` on. -/
theorem coeff_weightedPush_eq (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ)
    (v x : Index k f → ℤ_[p]) (j : Index k f) {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n)
    {ν : Index k f →₀ ℕ} (hν : ∀ i, ν i < p ^ m) :
    (weightedPush hΓ μ n v x j).coeff ν = (weightedPush hΓ μ m v x j).coeff ν := by
  rw [weightedPush_eq_pushPoly, weightedPush_eq_pushPoly, coeff_proj_lvlMap μ h]
  exact coeff_pushPoly_eq h (lvlMap h) _ _ _ _ _ (fun γ => alphaW_lvlMap hΓ hm h v j γ)
    (fun γ i => by rw [← reduceVec_lvl h, actOn_lvlMap]) hν

/-! ### Nonvanishing modulo `p` at a congruence level -/

open Topology in
/-- A neighbourhood of `1` contains all matrices congruent to `1` modulo `p^n`, for large `n`. -/
theorem exists_level_subset_of_mem_nhds {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : Set (Matrix ι ι ℤ_[p])} (hs : s ∈ 𝓝 (1 : Matrix ι ι ℤ_[p])) :
    ∃ n, ∀ A : Matrix ι ι ℤ_[p], A.map (PadicInt.toZModPow n) = 1 → A ∈ s := by
  have hs' : s ∈ @nhds (ι → ι → ℤ_[p]) _ (fun i j => (1 : Matrix ι ι ℤ_[p]) i j) := hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs'
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨n, fun A hA => ?_⟩
  suffices h : (fun i j => A i j) ∈ Metric.ball (fun i j => (1 : Matrix ι ι ℤ_[p]) i j) ε from
    hball h
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [dist_pi_lt_iff hε]
  intro j
  have h1 := congrFun (congrFun hA i) j
  rw [Matrix.map_apply] at h1
  have hij : PadicInt.toZModPow n (A i j - (1 : Matrix ι ι ℤ_[p]) i j) = 0 := by
    rw [map_sub, h1]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmem : A i j - (1 : Matrix ι ι ℤ_[p]) i j ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow]
    exact RingHom.mem_ker.mpr hij
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hmem) hn

open Topology in
/-- **Congruence kernels are cofinal** among the open normal subgroups. -/
theorem exists_congruence_le (U : OpenNormalSubgroup Γ) : ∃ n, congruence Γ n ≤ U := by
  have hU : (U : Set Γ) ∈ 𝓝 (1 : Γ) := U.toOpenSubgroup.isOpen.mem_nhds U.toOpenSubgroup.one_mem
  rw [nhds_subtype, Filter.mem_comap] at hU
  obtain ⟨t, ht, hts⟩ := hU
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at ht
  obtain ⟨t', ht', htt⟩ := ht
  have ht'' : t' ∈ 𝓝 ((1 : Matrix (Index k f ⊕ Unit) (Index k f ⊕ Unit) ℤ_[p]),
      MulOpposite.op (1 : Matrix (Index k f ⊕ Unit) (Index k f ⊕ Unit) ℤ_[p])) := ht'
  obtain ⟨t1, ht1, t2, ht2, h12⟩ := mem_nhds_prod_iff.mp ht''
  have ht2' : MulOpposite.op ⁻¹' t2 ∈
      𝓝 (1 : Matrix (Index k f ⊕ Unit) (Index k f ⊕ Unit) ℤ_[p]) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds ht2
  obtain ⟨n1, hn1⟩ := exists_level_subset_of_mem_nhds ht1
  obtain ⟨n2, hn2⟩ := exists_level_subset_of_mem_nhds ht2'
  refine ⟨max n1 n2, fun g hg => hts (htt (h12 (Set.mk_mem_prod (hn1 _ ?_) (hn2 _ ?_))))⟩
  · exact congruence_antitone (le_max_left _ _) hg
  · exact congruence_antitone (le_max_right _ _) (inv_mem hg)

/-- The primitive part is nonzero modulo `p` at some congruence level. -/
theorem exists_level_toZMod_ne_zero (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0) :
    ∃ n, 1 ≤ n ∧ ∃ γ : Γ ⧸ (congruence Γ n).toSubgroup,
      PadicInt.toZMod ((proj ℤ_[p] Γ (congruence Γ n) (μ.primitivePart hμ)).coeff γ) ≠ 0 := by
  classical
  obtain ⟨U, g, hg⟩ := μ.primitivePart_nonzero_mod hμ
  obtain ⟨n', hn'⟩ := exists_congruence_le U
  refine ⟨max n' 1, le_max_right _ _, ?_⟩
  have hle : congruence Γ (max n' 1) ≤ U := (congruence_antitone (le_max_left _ _)).trans hn'
  by_contra hall
  push Not at hall
  apply hg
  rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj hle]
  change PadicInt.toZMod (Finsupp.mapDomain _
    (proj ℤ_[p] Γ (congruence Γ (max n' 1)) (μ.primitivePart hμ)).coeff g) = 0
  rw [Finsupp.mapDomain, Finsupp.sum_apply, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact hall γ
  · exact map_zero _

/-- **Choice of `v`** (`layer.tex` l.80–83): invertibility modulo `p` makes the weight
nonzero at a given class. -/
theorem exists_alphaW_ne_zero (hf : 1 ≤ f) (hΓ : IsAffineGroup G Γ) (hn : 1 ≤ n)
    (γ : Γ ⧸ (congruence Γ n).toSubgroup) :
    ∃ v : Index k f → ℤ_[p], alphaW hΓ n v (.inr ⟨0, hf⟩) γ ≠ 0 := by
  classical
  obtain ⟨h, a, hh⟩ := exists_affine_rep hΓ γ
  set e : Index k f → ℤ_[p] := Pi.single (.inr ⟨0, hf⟩) 1
  refine ⟨h⁻¹.val *ᵥ e, ?_⟩
  have hv : linOn hΓ γ (reduceVec n (h⁻¹.val *ᵥ e)) = fun i => PadicInt.toZModPow n (e i) := by
    rw [linOn_eq_mulVec hΓ γ h a hh]
    funext i
    change (h.val.map (PadicInt.toZModPow n) *ᵥ
      (PadicInt.toZModPow n ∘ (h⁻¹.val *ᵥ e))) i = _
    rw [← RingHom.map_mulVec, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mulVec]
  have h1 : ((1 : ZMod (p ^ n)).val : ZMod p) = 1 := by
    rw [← ZMod.cast_eq_val]
    exact ZMod.cast_one (dvd_pow_self p (by omega))
  rw [alphaW, hv]
  simp only [e, Pi.single_eq_same, map_one, h1]
  exact one_ne_zero

/-- **Detecting a weighted measure** (`layer.tex` l.84–107). If the weighted measure is nonzero
modulo `p` at some level, then for `x_l = p^{l d m}` with `m` large its image under
`(a, h) ↦ a + h x` is nonzero at a large level. The coefficients of the affine matrices are
the variables of `S`, and `β (a + h x) = ∑_u p^{w_u m} c_u` for `β_i = p^{i m}`; the least
exponent vector of `S` in the colexicographic order survives. -/
theorem exists_weightedPush_ne_zero (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ)
    (v : Index k f → ℤ_[p]) (j : Index k f) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (γ₀ : Γ ⧸ (congruence Γ n₀).toSubgroup)
    (hγ₀ : PadicInt.toZMod ((proj ℤ_[p] Γ (congruence Γ n₀) μ).coeff γ₀) *
      alphaW hΓ n₀ v j γ₀ ≠ 0) :
    ∃ x : Index k f → ℤ_[p], ∃ n, 1 ≤ n ∧ weightedPush hΓ μ n v x j ≠ 0 := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  -- the coordinates of the affine matrices and the measure in these coordinates
  let U := Index k f × (Index k f ⊕ Unit)
  let cn : ∀ n, Γ ⧸ (congruence Γ n).toSubgroup → Level p U n := fun n γ u =>
    quotientMatrix Γ n γ (.inl u.1) u.2
  let S : ℕ → MvPolynomial U (ZMod p) := fun n =>
    pushPoly (proj ℤ_[p] Γ (congruence Γ n) μ).coeff (alphaW hΓ n v j) (cn n)
  -- the weights `w_u`
  set d := Fintype.card (Index k f)
  let e₁ := Fintype.equivFin (Index k f)
  let w₁ : Index k f → ℕ := fun i => e₁ i
  let c₂ : Index k f ⊕ Unit → ℕ := Sum.elim (fun l => (e₁ l : ℕ) + 1) fun _ => 0
  let w₂ : Index k f ⊕ Unit → ℕ := fun l => d * c₂ l
  let wt : U → ℕ := fun u => w₁ u.1 + w₂ u.2
  have hw₁ (i : Index k f) : w₁ i < d := (e₁ i).isLt
  have hc₂ (l : Index k f ⊕ Unit) : c₂ l ≤ d := by
    rcases l with l | _
    · exact (e₁ l).isLt
    · exact Nat.zero_le _
  have hwt : Function.Injective wt := by
    rintro ⟨i, l⟩ ⟨i', l'⟩ h
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (hw₁ i)
    change w₁ i + d * c₂ l = w₁ i' + d * c₂ l' at h
    have h1 : w₁ i = w₁ i' := by
      have := congrArg (· % d) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hw₁ _)] using this
    have h2 : c₂ l = c₂ l' := by
      have := congrArg (· / d) h
      simpa [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (hw₁ _)] using this
    have hi : i = i' := e₁.injective (Fin.ext h1)
    have hl : l = l' := by
      rcases l with l | _ <;> rcases l' with l' | _
      · exact congrArg Sum.inl (e₁.injective (Fin.ext (by simpa [c₂] using h2)))
      · simp [c₂] at h2
      · simp [c₂] at h2
      · rfl
    rw [hi, hl]
  set K := d + d * d
  have hwtK (u : U) : wt u < K := by
    have := Nat.mul_le_mul_left d (hc₂ u.2)
    have := hw₁ u.1
    change w₁ u.1 + d * c₂ u.2 < d + d * d
    omega
  -- the measure on the coordinates, with variables indexed by the weights
  let T : ℕ → MvPolynomial ℕ (ZMod p) := fun n => MvPolynomial.rename wt (S n)
  have hTsupp (n : ℕ) {ν : ℕ →₀ ℕ} (hν : ν ∈ (T n).support) :
      ∃ ν', ν' ∈ (S n).support ∧ ν = Finsupp.mapDomain wt ν' := by
    rw [MvPolynomial.support_rename_of_injective hwt, Finset.mem_image] at hν
    obtain ⟨ν', h, rfl⟩ := hν
    exact ⟨ν', h, rfl⟩
  have hTK (n : ℕ) {ν : ℕ →₀ ℕ} (hν : ν ∈ (T n).support) : ∀ w ∈ ν.support, w < K := by
    obtain ⟨ν', -, rfl⟩ := hTsupp n hν
    intro w hw
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    exact hwtK u
  have hcoeffT (n : ℕ) (ν' : U →₀ ℕ) :
      (T n).coeff (Finsupp.mapDomain wt ν') = (S n).coeff ν' :=
    MvPolynomial.coeff_rename_mapDomain wt hwt _ _
  have hSc {n₁ n : ℕ} (hn₁ : 1 ≤ n₁) (h : n₁ ≤ n) {ν' : U →₀ ℕ} (hν' : ∀ u, ν' u < p ^ n₁) :
      (S n).coeff ν' = (S n₁).coeff ν' := by
    simp only [S]
    rw [coeff_proj_lvlMap μ h]
    exact coeff_pushPoly_eq h (lvlMap h) _ _ _ _ _ (fun γ => alphaW_lvlMap hΓ hn₁ h v j γ)
      (fun γ u => by simp only [cn]; rw [quotientMatrix_lvlMap]; rfl) hν'
  -- the measure is nonzero at level `n₀`
  have hinj : Function.Injective fun (γ : Γ ⧸ (congruence Γ n₀).toSubgroup) (u : U) =>
      (cn n₀ γ u).val := by
    intro a b hab
    refine quotientMatrix_injective (Matrix.ext fun r l => ?_)
    rcases r with i | ⟨⟩
    · exact ZMod.val_injective _ (congrFun hab (i, l))
    · rw [quotientMatrix_inr hΓ, quotientMatrix_inr hΓ]
  have hS0 : S n₀ ≠ 0 := by
    intro h0
    have hli := (linearIndependent_prod_one_add_X_pow (K := ZMod p) (σ := U)).comp _ hinj
    rw [linearIndependent_iff'] at hli
    have hsum : ∑ γ ∈ (proj ℤ_[p] Γ (congruence Γ n₀) μ).coeff.support,
        (PadicInt.toZMod ((proj ℤ_[p] Γ (congruence Γ n₀) μ).coeff γ) * alphaW hΓ n₀ v j γ) •
          monPoly (cn n₀ γ) = 0 := by
      simpa only [S, pushPoly, Finsupp.sum, MvPolynomial.smul_eq_C_mul] using h0
    refine hγ₀ (hli _ _ hsum γ₀ ?_)
    rw [Finsupp.mem_support_iff]
    intro h
    rw [h, map_zero, zero_mul] at hγ₀
    exact hγ₀ rfl
  have hT0 : T n₀ ≠ 0 := fun h =>
    hS0 (MvPolynomial.rename_injective wt hwt (h.trans (map_zero _).symm))
  obtain ⟨ν₀, hν₀⟩ : ∃ ν, ν ∈ (T n₀).support := by
    by_contra hne
    push Not at hne
    exact hT0 (MvPolynomial.ext _ _ fun ν => by
      simpa using MvPolynomial.notMem_support_iff.mp (hne ν))
  -- the colexicographically least exponent vector
  let A : Set (ℕ →₀ ℕ) := {ν | ∃ n, 1 ≤ n ∧ ν ∈ (T n).support}
  have hwf : WellFounded fun a b : ℕ →₀ ℕ => toColex a < toColex b :=
    InvImage.wf _ wellFounded_lt
  obtain ⟨νs, ⟨n₁, hn₁, hνs⟩, hmin⟩ := hwf.has_min A ⟨ν₀, n₀, hn₀, hν₀⟩
  set m := νs.degree + 1
  have hνsP (w : ℕ) : νs w < p ^ m :=
    (Finsupp.le_degree w νs).trans_lt ((Nat.lt_succ_self _).trans (Nat.lt_pow_self hp1))
  set E := νs.sum fun w e => (p ^ m) ^ w * e
  let x : Index k f → ℤ_[p] := fun l => (((p ^ m) ^ w₂ (.inl l) : ℕ) : ℤ_[p])
  refine ⟨x, n₁ + E + 1, by omega, fun hC => ?_⟩
  set n := n₁ + E + 1
  have hn : 1 ≤ n := by omega
  have hn₁n : n₁ ≤ n := by omega
  have hEn : E < p ^ n := (Nat.lt_pow_self hp1).trans_le (Nat.pow_le_pow_right hp0 (by omega))
  -- the coefficient of `X^E` in the image of `S`
  have hA2 : (MvPolynomial.aeval (fun w => (MvPolynomial.X () : MvPolynomial Unit (ZMod p)) ^
      (p ^ m) ^ w) (T n)).coeff (Finsupp.single () E) = (T n).coeff νs := by
    rw [coeff_aeval_X_pow_pow, Finset.sum_eq_single νs]
    · simp [E]
    · intro ν hν hne
      rw [ite_eq_right_iff]
      intro hEq
      exfalso
      have hlt : toColex νs < toColex ν :=
        lt_of_le_of_ne (not_lt.mp (hmin ν ⟨n, hn, hν⟩)) fun h => hne (toColex_inj.mp h).symm
      have := sum_pow_mul_lt_of_colex (hTK n hν) (hTK n₁ hνs) hνsP hlt
      omega
    · intro hns
      simp [E, MvPolynomial.notMem_support_iff.mp hns]
  have hA3 : (T n).coeff νs ≠ 0 := by
    obtain ⟨ν', hν', he⟩ := hTsupp n₁ hνs
    have h := MvPolynomial.mem_support_iff.mp hνs
    rw [he, hcoeffT] at h ⊢
    rwa [hSc hn₁ hn₁n fun u => lt_of_mem_support_pushPoly _ _ _ hν' u]
  -- comparison with the weighted pushforward
  have hA1 : (MvPolynomial.aeval (fun i => (MvPolynomial.X () : MvPolynomial Unit (ZMod p)) ^
      (p ^ m) ^ w₁ i) (weightedPush hΓ μ n v x j)).coeff (Finsupp.single () E) =
      (MvPolynomial.aeval (fun w => (MvPolynomial.X () : MvPolynomial Unit (ZMod p)) ^
      (p ^ m) ^ w) (T n)).coeff (Finsupp.single () E) := by
    refine coeff_eq_of_sub_mem_truncIdeal (t := fun _ : Unit => p ^ n) ?_ fun _ => by simpa
    simp only [T, S, MvPolynomial.aeval_rename]
    rw [weightedPush_eq_pushPoly, pushPoly, pushPoly, map_finsuppSum, map_finsuppSum,
      Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun γ _ => ?_
    simp only [map_mul, MvPolynomial.aeval_C]
    rw [← mul_sub]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Ideal.Quotient.eq]
    have e1 := aeval_prod_one_add_X_pow (p := p) m w₁
      (fun i => (actOn hΓ γ (reduceVec n x) i).val)
    have e2 := aeval_prod_one_add_X_pow (p := p) m wt fun u => (cn n γ u).val
    simp only [Function.comp_def]
    rw [show monPoly (actOn hΓ γ (reduceVec n x)) =
      ∏ i, (1 + MvPolynomial.X i) ^ (actOn hΓ γ (reduceVec n x) i).val from rfl, e1,
      show monPoly (cn n γ) = ∏ u, (1 + MvPolynomial.X u) ^ (cn n γ u).val from rfl, e2]
    refine mk_one_add_X_pow_congr () (X_pow_self_mem_truncIdeal (fun _ => p ^ n) ()) ?_
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    have hx (l : Index k f ⊕ Unit) : Sum.elim (reduceVec n x) (fun _ => 1) l =
        ((p : ZMod (p ^ n)) ^ m) ^ w₂ l := by
      rcases l with l | _
      · simp [reduceVec, x]
      · simp [w₂, c₂]
    simp only [actOn_apply, hx, Finset.mul_sum]
    refine Eq.trans ?_ (Fintype.sum_prod_type (fun u : Index k f × (Index k f ⊕ Unit) =>
      ((p : ZMod (p ^ n)) ^ m) ^ wt u * cn n γ u)).symm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [wt, cn, pow_add]
    ring
  rw [hA2, hC, map_zero] at hA1
  exact hA3 (hA1.symm.trans (by simp))

/-- **The witness of draft Prop 4.4** (`layer.tex` l.71–123: "Detecting a weighted measure"
and the choice of `s` and `P_j`). For a nonzero measure there are `v, x ∈ T` such that, for
all levels `n ≥ N`, the weighted pushforwards `C_j` of the primitive part have no homogeneous
components below a fixed degree `s`, and their components of degree `s` are fixed forms `P_j`,
not all zero. This is the finite-level form of `C_j ∈ 𝔽_p[[Y, Z]]` with lowest total degree
`s`: the polynomial at level `n` is the truncation of `C_j` below `p^n` in every variable. -/
theorem exists_weightedPush_witness (hf : 1 ≤ f) (hΓ : IsAffineGroup G Γ)
    (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0) :
    ∃ (v x : Index k f → ℤ_[p]) (s N : ℕ) (P : Fin f → MvPolynomial (Index k f) (ZMod p)),
      (∀ j, (P j).IsHomogeneous s) ∧ (∃ j, P j ≠ 0) ∧ ∀ n, N ≤ n → ∀ j, ∀ e ≤ s,
        MvPolynomial.homogeneousComponent e
            (weightedPush hΓ (μ.primitivePart hμ) n v x (.inr j)) =
          if e = s then P j else 0 := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  set μ' := μ.primitivePart hμ
  obtain ⟨n₀, hn₀, γ₀, hγ₀⟩ := exists_level_toZMod_ne_zero μ hμ
  obtain ⟨v, hv⟩ := exists_alphaW_ne_zero hf hΓ hn₀ γ₀
  set j₀ : Fin f := ⟨0, hf⟩
  obtain ⟨x, n₂, hn₂, hC⟩ := exists_weightedPush_ne_zero hΓ μ' v (.inr j₀) hn₀ γ₀
    (mul_ne_zero hγ₀ hv)
  let C : ℕ → Fin f → MvPolynomial (Index k f) (ZMod p) := fun n j =>
    weightedPush hΓ μ' n v x (.inr j)
  obtain ⟨ν₀, hν₀⟩ : ∃ ν, ν ∈ (C n₂ j₀).support := by
    by_contra hne
    push Not at hne
    exact hC (MvPolynomial.ext _ _ fun ν => by
      simpa using MvPolynomial.notMem_support_iff.mp (hne ν))
  have hν₀lt (i : Index k f) : ν₀ i < p ^ n₂ :=
    lt_of_mem_support_pushPoly (proj ℤ_[p] Γ (congruence Γ n₂) μ').coeff
      (alphaW hΓ n₂ v (.inr j₀)) (fun γ => actOn hΓ γ (reduceVec n₂ x))
      (by rw [← weightedPush_eq_pushPoly]; exact hν₀) i
  set D := ν₀.degree
  set N := n₂ + D
  have hDN : D < p ^ N := (Nat.lt_pow_self hp1).trans_le (Nat.pow_le_pow_right hp0 (by omega))
  have hstab (n : ℕ) (hn : N ≤ n) (j : Fin f) (e : ℕ) (he : e ≤ D) :
      MvPolynomial.homogeneousComponent e (C n j) =
        MvPolynomial.homogeneousComponent e (C N j) := by
    ext ν
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hν
    · exact coeff_weightedPush_eq hΓ μ' v x _ (by omega) hn fun i =>
        ((Finsupp.le_degree i ν).trans (hν.le.trans he)).trans_lt hDN
    · rfl
  have hν₀N : (C N j₀).coeff ν₀ ≠ 0 := by
    rw [coeff_weightedPush_eq hΓ μ' v x _ hn₂ (by omega) hν₀lt]
    exact MvPolynomial.mem_support_iff.mp hν₀
  have hex : ∃ e, e ≤ D ∧ ∃ j, MvPolynomial.homogeneousComponent e (C N j) ≠ 0 := by
    refine ⟨D, le_rfl, j₀, fun h => hν₀N ?_⟩
    have := congrArg (fun y : MvPolynomial (Index k f) (ZMod p) => y.coeff ν₀) h
    simpa [MvPolynomial.coeff_homogeneousComponent, D] using this
  refine ⟨v, x, Nat.find hex, N,
    fun j => MvPolynomial.homogeneousComponent (Nat.find hex) (C N j),
    fun j => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_, ?_⟩
  · obtain ⟨-, j, hj⟩ := Nat.find_spec hex
    exact ⟨j, hj⟩
  · intro n hn j e he
    rw [show weightedPush hΓ μ' n v x (.inr j) = C n j from rfl,
      hstab n hn j e (he.trans (Nat.find_spec hex).1)]
    split_ifs with hes
    · rw [hes]
    · by_contra hne
      exact Nat.find_min hex (lt_of_le_of_ne he hes)
        ⟨he.trans (Nat.find_spec hex).1, j, hne⟩

/-- **Draft Prop 4.4 from the witness** (`layer.tex` l.124–194: forcing exact order,
invariants in a truncated polynomial ring, lifting the leading terms). Given the witness of
`exists_weightedPush_witness`, the rank bound holds with constants independent of `b, n`. -/
theorem splitRank_of_witness (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0)
    (v x : Index k f → ℤ_[p]) (s N : ℕ) (P : Fin f → MvPolynomial (Index k f) (ZMod p))
    (hP : ∀ j, (P j).IsHomogeneous s) (hne : ∃ j, P j ≠ 0)
    (hw : ∀ n, N ≤ n → ∀ j, ∀ e ≤ s,
      MvPolynomial.homogeneousComponent e
          (weightedPush hΓ (μ.primitivePart hμ) n v x (.inr j)) =
        if e = s then P j else 0) :
    ∃ C b₀ : ℕ, 0 < C ∧ 1 ≤ b₀ ∧ ∀ b n : ℕ, b₀ ≤ b → ∀ hbn : b < n,
      p ^ ((k + 1) * b + f * n) ≤ C * newRank (splitMap hΓ μ hμ hbn.le) := by
  classical
  have hp2 := (Fact.out : p.Prime).two_le
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, s < p ^ l := ⟨s, Nat.lt_pow_self (by omega)⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, 4 * s < p ^ b₁ := ⟨4 * s, Nat.lt_pow_self (by omega)⟩
  set d := Fintype.card (Index k f)
  set N' := Fintype.card (Index k f → ZMod p) * p ^ l
  refine ⟨4 ^ d * N' ^ d, max (max N 1) b₁, by positivity, le_max_of_le_left (le_max_right _ _),
    fun b n hb hbn => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
  have hbN : N ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
  have hbb₁ : b₁ ≤ b := le_trans (le_max_right _ _) hb
  have hn : 1 ≤ n := by omega
  have hbn' : b ≤ n - 1 := by omega
  set μ' := μ.primitivePart hμ
  set q := p ^ (n - 1)
  set t := truncOrders p k f b n
  have hpb : 4 * s < p ^ b := lt_of_lt_of_le hb₁ (Nat.pow_le_pow_right hp0 hbb₁)
  have hqb : p ^ b ≤ q := Nat.pow_le_pow_right hp0 hbn'
  have hsq : s < q := by omega
  have hpn : p ^ n = p * q := by rw [← pow_succ']; congr 1; omega
  have hpb' : p ^ b = p * p ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have h2b : 2 * p ^ (b - 1) ≤ p ^ b := by rw [hpb']; exact Nat.mul_le_mul_right _ hp2
  have h2q : 2 * q ≤ p ^ n := by rw [hpn]; exact Nat.mul_le_mul_right _ hp2
  have hdeg : ∀ j, ∀ ν ∈ (P j).support, ∀ x, ν x ≤ s :=
    fun j ν hν x => exponent_le_of_isHomogeneous (hP j) hν x
  set PL := leadingForm q P
  have hPL : PL ≠ 0 := leadingForm_ne_zero hsq hdeg hne
  have hPLhom : PL.IsHomogeneous (q + s) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (MvPolynomial.isHomogeneous_X_pow _ _).mul (hP j)
  have hfinT := finite_quotient_truncIdeal (k := ZMod p) t
  -- (I) the counting step
  have hcount : p ^ ((k + 1) * b + f * n) ≤ 4 ^ d *
      Module.finrank (ZMod p) ((Ideal.map (Ideal.Quotient.mk (truncIdeal t))
        (Ideal.span {PL})).restrictScalars (ZMod p)) := by
    let bd : Index k f → ℕ := Sum.elim (fun i => t (.inl i) - s) fun _ => p ^ n - q - s
    have key := prod_le_finrank_map_span hPL t bd (by
      intro ν hν i
      obtain ⟨h1, h2⟩ := exponent_le_of_mem_support_leadingForm hdeg hν
      rcases i with i | j
      · have := h1 i
        have ht : 2 * s < t (.inl i) := by
          rcases i with _ | _ <;> simp [t, truncOrders, splitTrunc] <;> omega
        simp only [bd, Sum.elim_inl]
        omega
      · have := h2 j
        simp only [bd, Sum.elim_inr, t, truncOrders, splitTrunc]
        omega)
    have hprod : p ^ ((k + 1) * b + f * n) = ∏ i : Index k f,
        p ^ (Sum.elim (fun _ => b) (fun _ => n) i : ℕ) := by
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
        Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Fintype.card_sum, ← pow_mul,
        ← pow_add]
      congr 1
      ring
    rw [hprod]
    refine le_trans ?_ (Nat.mul_le_mul_left _ key)
    rw [show 4 ^ d * ∏ i, bd i = ∏ i, 4 * bd i by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]]
    refine Finset.prod_le_prod fun i _ => ?_
    rcases i with (_ | i) | j
    · simp only [bd, Sum.elim_inl, t, truncOrders, splitTrunc]
      omega
    · simp only [bd, Sum.elim_inl, Sum.elim_inr, t, truncOrders, splitTrunc]
      omega
    · simp only [bd, Sum.elim_inr]
      omega
  -- (II) the invariants
  have hinv := finrank_leading_le t l PL
  -- (III) the independence of the outputs
  have hind : Module.finrank (ZMod p) (leadingInvImage t l PL) ≤
      newRank (splitMap hΓ μ hμ hbn.le) := by
    obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent (ZMod p)
      ((fun Q => Ideal.Quotient.mk (truncIdeal t) (PL * Q ^ p ^ l)) '' homInv)
    have : Finite B := hBli.finite
    let _ : Fintype B := Fintype.ofFinite B
    have hcard : Module.finrank (ZMod p) (leadingInvImage t l PL) = Fintype.card B := by
      rw [leadingInvImage, ← hBspan, ← finrank_span_eq_card hBli, Subtype.range_coe]
    rw [hcard]
    have hmem (y : B) : ∃ Q, Q ∈ homInv ∧
        Ideal.Quotient.mk (truncIdeal t) (PL * Q ^ p ^ l) = y := hBsub y.2
    choose Qf hQf hQeq using hmem
    choose rf hrf using fun y => (hQf y).1
    let inp : B → newLayer p (Index k f) n := fun y =>
      ⟨input (reduceVec n x) (p ^ (n - 1) • reduceVec n v) (liftInput (inputPoly l (Qf y))),
        input_mem_newLayer _ _ (fun i => by
          rw [Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
          _⟩
    have hO : LinearIndependent (ZMod p) fun y => Ideal.Quotient.mk (truncIdeal t)
        (outputPoly hΓ μ' (reduceVec n x) (reduceVec n v) l (Qf y)) := by
      refine linearIndependent_of_leading t _ (fun y => PL * Qf y ^ p ^ l)
        (fun y => q + s + rf y * p ^ l) (fun y => hPLhom.mul ((hrf y).pow _)) (fun y => ?_) ?_
      · exact outputPoly_sub_mem_fil hΓ hn hbn' μ' v x s l P hsq hl hP (hw n (hbN.trans hbn.le))
          (hQf y) (hrf y)
      · convert hBli using 1
        funext y
        exact hQeq y
    have : Module.Finite ℤ_[p] (Coeff p b) :=
      (AdjoinRoot.powerBasis' (Polynomial.cyclotomic.monic (p ^ b) ℤ_[p])).finite
    let F : newLayer p (Index k f) n → TruncRing p k f b n :=
      (thetaMap b n hb1) ∘ fun z => splitMap hΓ μ hμ hbn.le z
    have hle := finrank_span_le_modPRank (p := p)
      (fun z : newLayer p (Index k f) n => splitMap hΓ μ hμ hbn.le z) (thetaMap b n hb1)
    have hF (y : B) : Ideal.Quotient.mk (truncIdeal t)
        (outputPoly hΓ μ' (reduceVec n x) (reduceVec n v) l (Qf y)) = F (inp y) :=
      (Phi_rho_input_eq hΓ hb1 hbn.le μ' _ _ l (Qf y)).symm
    have hO' : LinearIndependent (ZMod p) fun y =>
        (⟨F (inp y), Submodule.subset_span ⟨inp y, rfl⟩⟩ :
          Submodule.span (ZMod p) (Set.range F)) := by
      refine LinearIndependent.of_comp (Submodule.span (ZMod p) (Set.range F)).subtype ?_
      convert hO using 1
      funext y
      exact (hF y).symm
    exact hO'.fintype_card_le_finrank.trans hle
  calc p ^ ((k + 1) * b + f * n)
      ≤ 4 ^ d * Module.finrank (ZMod p) ((Ideal.map (Ideal.Quotient.mk (truncIdeal t))
          (Ideal.span {PL})).restrictScalars (ZMod p)) := hcount
    _ ≤ 4 ^ d * (N' ^ d * Module.finrank (ZMod p) (leadingInvImage t l PL)) :=
        Nat.mul_le_mul_left _ hinv
    _ ≤ 4 ^ d * (N' ^ d * newRank (splitMap hΓ μ hμ hbn.le)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hind)
    _ = 4 ^ d * N' ^ d * newRank (splitMap hΓ μ hμ hbn.le) := by ring

/-- **Rank uniform in both levels** (draft Proposition 4.4, `prop:splitrank`,
`layer.tex`, needs further decomposition). For every nonzero integral measure
on `T ⋊ G`, the normalized output on the new layer has rank modulo `p` at
least `p^(cb+fn) / C` for all `n > b ≥ b₀`, where `c = k + 1`. -/
theorem splitRank (hf : 1 ≤ f) (hG : IsClosed (G : Set (Matrix (Index k f) (Index k f) ℤ_[p])ˣ))
    (hΓ : IsAffineGroup G Γ) (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0) :
    ∃ C b₀ : ℕ, 0 < C ∧ 1 ≤ b₀ ∧ ∀ b n : ℕ, b₀ ≤ b → ∀ hbn : b < n,
      p ^ ((k + 1) * b + f * n) ≤ C * newRank (splitMap hΓ μ hμ hbn.le) := by
  -- The closedness of `G` is not needed in the finite-level argument.
  have _ : IsClosed (G : Set (Matrix (Index k f) (Index k f) ℤ_[p])ˣ) := hG
  obtain ⟨v, x, s, N, P, hP, hne, hw⟩ := exists_weightedPush_witness hf hΓ μ hμ
  exact splitRank_of_witness hΓ μ hμ v x s N P hP hne hw

end Rank

end SectionConjecture.PartI.SplitRank

end
