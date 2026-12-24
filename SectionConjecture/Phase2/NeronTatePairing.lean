import SectionConjecture.Standard.WeilHeight
import SectionConjecture.AbelianVarieties.Cube.Heights
import SectionConjecture.AbelianVarieties.NeronTate.Tate
import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.Masser.S9.Bridge.Laws

/-!
# The Néron–Tate pairing over an algebraic field

`SectionConjecture.Standard.WeilHeight` and `AbelianVarieties.Cube` prove the Weil height
machine and the height consequences of the theorem of the cube for an abelian variety over a
number field `F ⊆ ℂ_[p]`, on the points over `F̄ ⊆ ℂ_[p]`. Their proofs only use that the
field of the points is algebraic over `ℚ`. Here they are repeated for an abelian variety over
a field `k` algebraic over `ℚ`, on its `k`-points. Tate's limit then gives the quadratic part
`q` of the Néron–Tate height, and its polarization is the Néron–Tate pairing used in §2 of
*The Abelian Zilber–Pink Conjecture* (24 September 2026). Functoriality of Weil heights
under endomorphisms (`exists_weilHeight_endo_le`) comes from the complete systems of laws
of `Masser.Bridge` and a relation bound for forms of higher degree.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture
open Filter Topology
open scoped MonObj

noncomputable section

namespace SectionConjecture.Phase2

open Scheme LineBundle PSpace Standard AV
open SectionConjecture.AV.AbVarProd SectionConjecture.AV.Parallelogram

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] (A : AbVar k)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- A generating family does not vanish identically at a point. -/
theorem eval_ne_zero_k {σ : Type} {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}
    (hs : L.Generates s) (y : A.Point k) : (fun i => (AV.schemePt y).eval (s i)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hs.exists_isUnit (AV.schemePt y).support
  refine Function.ne_iff.mpr ⟨i, ?_⟩
  rw [Scheme.pt.eval_def]
  exact (hi.map (AV.schemePt y).evalOs).ne_zero

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The residue map at a `k`-point is the identity of `k`. -/
theorem toRingHom_pt_schemePt_k (y : A.Point k) :
    (A.sch.hom.pt (AV.schemePt y)).toRingHom = algebraMap k k := by
  have : A.sch.hom.pt (AV.schemePt y) = Sp.pt (algebraMap k k) :=
    Scheme.pt.ext (Over.w (Additive.toMul y))
  rw [this, Sp.toRingHom_pt]

/-- The Segre identity for Weil heights on `k`-points (`Standard.weilHeight_mul`). -/
theorem weilHeight_mul_k {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hs : L.Generates s) (ht : M.Generates t) (y : A.Point k) :
    AV.weilHeight (fun i : σ × τ => s i.1 * t i.2) y =
      AV.weilHeight s y + AV.weilHeight t y := by
  have key := projectiveHeight_mul_tuple (K := k) (eval_ne_zero_k A hs y)
    (eval_ne_zero_k A ht y)
  unfold AV.weilHeight
  rw [← key]
  congr 1
  funext a
  exact map_mul _ _ _

/-- The core inequality of the Weil height machine on `k`-points
(`Standard.exists_weilHeight_le_of_isClosedImmersion`). -/
theorem exists_weilHeight_le_of_isClosedImmersion_k {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {w : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hw : L.Generates w) (ht : M.Generates t) (e : M.Isomorphic L)
    [IsClosedImmersion (prod.lift A.sch.hom hw.hom)] :
    ∃ C : ℝ, ∀ y : A.Point k, AV.weilHeight t y ≤ AV.weilHeight w y + C := by
  have : CompactSpace A.sch.left :=
    (quasiCompact_iff_compactSpace A.sch.hom).mp inferInstance
  have : QuasiSeparatedSpace A.sch.left := quasiSeparatedSpace_of_quasiSeparated A.sch.hom
  obtain ⟨u, rfl⟩ := isomorphic_iff.mp e
  obtain ⟨N, G, hG, hrel⟩ := exists_rel_uniform hw A.sch.hom (t := fun j => u.val * t j)
    fun j => reg_principalLine_mul.mpr (ht.reg j)
  obtain ⟨C, hC⟩ := exists_projectiveHeight_le_of_rel (K := k) (N := N) (G := G) hG
  refine ⟨C, fun y => ?_⟩
  unfold AV.weilHeight
  set x := AV.schemePt y
  have hu : x.eval u.val ≠ 0 := ((u.isUnit.map x.eval)).ne_zero
  have hT : (fun j => x.eval (u.val * t j)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (eval_ne_zero_k A ht y)
    exact Function.ne_iff.mpr ⟨j, by simpa [map_mul] using mul_ne_zero hu hj⟩
  have key := hC (fun i => x.eval (w i)) (fun j => x.eval (u.val * t j))
    (eval_ne_zero_k A hw y) hT fun i j => by
      rw [← map_pow, ← map_mul, hrel i j, Scheme.pt.eval_polyRaw, toRingHom_pt_schemePt_k]
      rfl
  simp only [map_mul] at key
  rwa [Arith.projectiveHeight_mul (Set.finite_range _) hu] at key

/-- Generating families of isomorphic line bundles give Weil heights with bounded
difference on `k`-points (`Standard.exists_abs_weilHeight_sub_le`). -/
theorem exists_abs_weilHeight_sub_le_k {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hs : L.Generates s) (ht : M.Generates t) (e : L.Isomorphic M) :
    ∃ C : ℝ, ∀ y : A.Point k, |AV.weilHeight s y - AV.weilHeight t y| ≤ C := by
  have := AbVar.isProjective A
  obtain ⟨P, hP⟩ := IsProjective.exists_isVeryAmple A.sch.hom
  obtain ⟨n, _, g, hg, -⟩ := hP.exists_closed
  have hu := generates_pull_X g
  have key : ∀ {σ τ : Type} [Finite σ] [Finite τ] {L M : A.sch.left.Line}
      {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw} (hs : L.Generates s)
      (ht : M.Generates t), M.Isomorphic L → ∃ C : ℝ, ∀ y : A.Point k,
        AV.weilHeight t y ≤ AV.weilHeight s y + C := by
    intro σ τ _ _ L M s t hs ht e
    have : IsClosedImmersion (prod.lift A.sch.hom (hs.mul hu).hom) := by
      rw [Generates.hom_mul hs hu, generates_pull_X_hom]
      have := isImmersion_prod_lift_segre A.sch.hom hs.hom g
      exact isClosedImmersion_of_isImmersion _ _
    obtain ⟨C, hC⟩ := exists_weilHeight_le_of_isClosedImmersion_k A (hs.mul hu) (ht.mul hu)
      (e.mul (.refl _))
    refine ⟨C, fun y => ?_⟩
    have := hC y
    rw [weilHeight_mul_k A hs hu y, weilHeight_mul_k A ht hu y] at this
    linarith
  obtain ⟨C₁, h₁⟩ := key hs ht e.symm
  obtain ⟨C₂, h₂⟩ := key ht hs e
  refine ⟨max C₁ C₂, fun y => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [h₂ y, le_max_right C₁ C₂]
  · linarith [h₁ y, le_max_left C₁ C₂]

variable {A} {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

/-- `h(y+z) + h(y-z) = 2 h(y) + h(z) + h(-z) + O(1)` on `k`-points
(`AV.Parallelogram.exists_abs_add_sub_le`). -/
theorem exists_abs_add_sub_le_k (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y z : A.Point k,
      |AV.weilHeight s (y + z) + AV.weilHeight s (y - z) - 2 * AV.weilHeight s y -
        AV.weilHeight s z - AV.weilHeight s (-z)| ≤ C := by
  have hm := hs.pull (p₁ * p₂ : (prod A).sch ⟶ A.sch).left
  have hd := hs.pull (p₁ * p₂⁻¹ : (prod A).sch ⟶ A.sch).left
  have h₁ := hs.pull (p₁ : (prod A).sch ⟶ A.sch).left
  have h₂ := hs.pull (p₂ : (prod A).sch ⟶ A.sch).left
  have hn := hs.pull (p₂⁻¹ : (prod A).sch ⟶ A.sch).left
  obtain ⟨C, hC⟩ := exists_abs_weilHeight_sub_le_k (prod A) (hm.mul hd)
    (((h₁.mul h₁).mul h₂).mul hn) (pullback_add_sub A L)
  refine ⟨C, fun y z => ?_⟩
  have := hC (pt y z)
  rw [weilHeight_mul_k (prod A) hm hd, weilHeight_mul_k (prod A) ((h₁.mul h₁).mul h₂) hn,
    weilHeight_mul_k (prod A) (h₁.mul h₁) h₂, weilHeight_mul_k (prod A) h₁ h₁] at this
  have a1 : AV.weilHeight (fun i => (p₁ * p₂ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
      (pt y z) = AV.weilHeight s (y + z) := by
    rw [weilHeight_pull', pt_add]
  have a2 : AV.weilHeight (fun i => (p₁ * p₂⁻¹ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
      (pt y z) = AV.weilHeight s (y - z) := by
    rw [weilHeight_pull', pt_sub]
  have a3 : AV.weilHeight (fun i => (p₁ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
      (pt y z) = AV.weilHeight s y := by
    rw [weilHeight_pull', pt_p₁]
  have a4 : AV.weilHeight (fun i => (p₂ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
      (pt y z) = AV.weilHeight s z := by
    rw [weilHeight_pull', pt_p₂]
  have a5 : AV.weilHeight (fun i => (p₂⁻¹ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
      (pt y z) = AV.weilHeight s (-z) := by
    rw [weilHeight_pull']
    congr 1
    change Additive.ofMul (Additive.toMul (pt y z) ≫ p₂⁻¹) =
      Additive.ofMul (Additive.toMul z)⁻¹
    rw [GrpObj.comp_inv, toMul_pt_p₂]
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- `h(2y) = 3 h(y) + h(-y) + O(1)` on `k`-points (`AV.exists_abs_two_nsmul_le`). -/
theorem exists_abs_two_nsmul_le_k (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point k,
      |AV.weilHeight s (2 • y) - 3 * AV.weilHeight s y - AV.weilHeight s (-y)| ≤ C := by
  have ht := hs.pull (𝟙 A.sch * 𝟙 A.sch).left
  have hi := hs.pull (GrpObj.inv : A.sch ⟶ A.sch).left
  have hu := ((hs.mul hs).mul hs).mul hi
  rw [← pow_three'] at hu
  obtain ⟨C, hC⟩ := exists_abs_weilHeight_sub_le_k A ht hu (pullback_two A L)
  refine ⟨C, fun y => ?_⟩
  have := hC y
  rw [weilHeight_mul_k A ((hs.mul hs).mul hs) hi, weilHeight_mul_k A (hs.mul hs) hs,
    weilHeight_mul_k A hs hs] at this
  have e2 : (Additive.ofMul (Additive.toMul y ≫ (𝟙 A.sch * 𝟙 A.sch)) : A.Point k) =
      2 • y := by
    rw [MonObj.comp_mul, Category.comp_id]
    exact (two_nsmul _).symm
  have ei : (Additive.ofMul (Additive.toMul y ≫ (GrpObj.inv : A.sch ⟶ A.sch)) :
      A.Point k) = -y := by
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
    rfl
  have a1 : AV.weilHeight (fun i => (𝟙 A.sch * 𝟙 A.sch).left.rawMap (s i)) y =
      AV.weilHeight s (2 • y) := by
    rw [weilHeight_pull']
    exact congrArg (AV.weilHeight s) e2
  have a2 : AV.weilHeight (fun i => (GrpObj.inv : A.sch ⟶ A.sch).left.rawMap (s i)) y =
      AV.weilHeight s (-y) := by
    rw [weilHeight_pull', ei]
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- Tate's limit on `k`-points: the quadratic part of the Néron–Tate height
(`Standard.exists_neronTate_eq`). -/
theorem exists_neronTate_k (hs : L.Generates s) :
    ∃ q : A.Point k → ℝ,
      (∀ x, Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • x) / 4 ^ n) atTop
        (𝓝 (q x))) ∧
      (∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) ∧
      ∃ C' : ℝ, ∀ x, |2 * q x - AV.weilHeight s x - AV.weilHeight s (-x)| ≤ C' := by
  obtain ⟨C₁, h₁⟩ := exists_abs_add_sub_le_k hs
  obtain ⟨C₂, h₂⟩ := exists_abs_two_nsmul_le_k hs
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h₂ 0)
  refine AV.tate_limit (fun x => AV.weilHeight s x) (2 * C₁ + C₂) (fun x y => ?_)
    (fun x => (h₂ x).trans (by linarith))
  have a := h₁ x y
  have b := h₁ (-x) (-y)
  have e1 : -x + -y = -(x + y) := (neg_add x y).symm
  have e2 : -x - -y = -(x - y) := by abel
  rw [e1, e2, neg_neg] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The polarization of a function satisfying the parallelogram law is a symmetric
biadditive form. -/
theorem exists_biadditive_of_parallelogram {P : Type*} [AddCommGroup P] (q : P → ℝ)
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    ∃ B : P →+ P →+ ℝ, (∀ x y, B x y = B y x) ∧ ∀ x, B x x = 2 * q x := by
  have h0 : q 0 = 0 := by
    have := hq 0 0
    simp only [add_zero, sub_zero] at this
    linarith
  have heven (x : P) : q (-x) = q x := by
    have := hq 0 x
    simp only [zero_add, zero_sub] at this
    linarith
  let F (x y : P) : ℝ := (q (x + y) - q (x - y)) / 2
  have hneg (z y : P) : F (-z) y = -F z y := by
    simp only [F]
    rw [show -z + y = -(z - y) by abel, show -z - y = -(z + y) by abel, heven, heven]
    ring
  have hstar (u v y : P) : F (u + v) y + F (u - v) y = 2 * F u y := by
    have e1 := hq (u + y) v
    have e2 := hq (u - y) v
    rw [show u + y + v = u + v + y by abel, show u + y - v = u - v + y by abel] at e1
    rw [show u - y + v = u + v - y by abel, show u - y - v = u - v - y by abel] at e2
    simp only [F]
    linarith
  have hadd (u v y : P) : F (u + v) y = F u y + F v y := by
    have a := hstar u v y
    have b := hstar v u y
    rw [add_comm v u, show v - u = -(u - v) by abel, hneg] at b
    linarith
  have hsymm (x y : P) : F x y = F y x := by
    simp only [F]
    rw [add_comm x y, show x - y = -(y - x) by abel, heven]
  let B : P →+ P →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => F x y) fun y y' => by
      rw [hsymm, hadd, hsymm y x, hsymm y' x])
    fun x x' => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      exact hadd x x' y
  refine ⟨B, fun x y => hsymm x y, fun x => ?_⟩
  change (q (x + x) - q (x - x)) / 2 = 2 * q x
  have := hq x x
  rw [sub_self, h0] at this ⊢
  linarith

section HeightBounds

open Real Arith

/-- The relation bound in degree `N + c`: if `W i ^ N * T j = G (i, j) (W)` with `G`
homogeneous of degree `N + c`, then `h(T) ≤ c h(W) + C`, with `C` depending only on `G`
(generalizing `Standard.exists_projectiveHeight_le_of_rel`). -/
theorem exists_projectiveHeight_le_of_rel_pow {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {σ τ : Type*} [Finite σ] [Finite τ] {N c : ℕ}
    {G : σ × τ → MvPolynomial σ K} (hG : ∀ k, (G k).IsHomogeneous (N + c)) :
    ∃ C : ℝ, ∀ (W : σ → K) (T : τ → K), W ≠ 0 → T ≠ 0 →
      (∀ i j, W i ^ N * T j = MvPolynomial.eval W (G (i, j))) →
      projectiveHeight T ≤ c * projectiveHeight W + C := by
  have : Fintype (σ × τ) := Fintype.ofFinite _
  let a : (σ × τ) × (σ →₀ ℕ) → K := fun b => (G b.1).coeff b.2
  have ha : (Set.range a).Finite := by
    refine (Set.finite_iUnion fun k : σ × τ =>
      (AddMonoidAlgebra.coeff (G k)).finite_range).subset ?_
    rintro _ ⟨⟨k, d⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, d, rfl⟩
  let B : ℝ := 1 + ∑ k, ((G k).support.card : ℝ)
  have hB : 0 < B := by positivity
  refine ⟨log B + projectiveHeight a, fun W T hW hT hrel => ?_⟩
  have fW : (Set.range W).Finite := Set.finite_range W
  have fT : (Set.range T).Finite := Set.finite_range T
  let f : Emb K → ℝ := fun v => v.arch (log B) + (v.logs a + c * v.logs W)
  have hf : Emb.light f :=
    (Emb.light_arch _).add ((Emb.light_logs ha).add ((Emb.light_logs fW).const_mul _))
  have hmean : Emb.mean K f = log B + projectiveHeight a + c * projectiveHeight W := by
    simp only [f]
    rw [Emb.mean_add, Emb.mean_add, Emb.mean_arch, Emb.mean_logs ha, Emb.mean_const_mul,
      Emb.mean_logs fW, add_assoc]
  rw [show (c : ℝ) * projectiveHeight W + (log B + projectiveHeight a) = Emb.mean K f by
    rw [hmean]; ring]
  refine Emb.projectiveHeight_le fT hT hf fun v j => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hW
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => v.abv (W i))
  have hpos : 0 < ⨆ i, v.abv (W i) :=
    (v.abv.pos hi).trans_le (Finite.le_ciSup (fun i => v.abv (W i)) i)
  have hWi : v.abv (W i₀) = exp (v.logs W) := by
    rw [Emb.logs, ← hi₀, exp_log (hi₀ ▸ hpos)]
  have he : ((G (i₀, j)).support.card : ℝ) ≤ exp (log B) := by
    rw [exp_log hB]
    have := Finset.single_le_sum (f := fun k => ((G k).support.card : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ (i₀, j))
    simp only [B]
    linarith
  have hval := Standard.Emb.abv_eval_le v (hG (i₀, j)) (W := W)
    (fun d => v.abv_le_exp_logs ha ((i₀, j), d)) (v.abv_le_exp_logs fW) he
  rw [← hrel, map_mul, map_pow, hWi, ← exp_nat_mul] at hval
  have : v.arch (log B) + (v.logs a + ↑(N + c) * v.logs W) =
      ↑N * v.logs W + f v := by
    simp only [f]
    push_cast
    ring
  rw [this, exp_add] at hval
  exact le_of_mul_le_mul_left hval (exp_pos _)

end HeightBounds

/-- **Functoriality of Weil heights** under an endomorphism, used for the operator bounds
in §2, `lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`02-sequences.tex`, lines 51–60). Let `s` generate a very ample `L` with `φ_s` an
immersion and let `g` be represented by a morphism `u`. Then `h_s ∘ g` is a Weil height of
`u^* L`, and `L^n ⊗ u^* L⁻¹` is globally generated for large `n`, so
`h_s (g x) ≤ n h_s (x) + O(1)` (Hindry–Silverman, *Diophantine Geometry*, Theorem B.3.2(b)
and (e); Bombieri–Gubler, *Heights in Diophantine Geometry*, Theorem 2.4.11).
Here the sections `e l * u^* s j` of `L^n`, times a power of `s i`, are forms in `s`
(`Masser.Bridge.exists_rel_uniform_pow`), and the relation bound
`exists_projectiveHeight_le_of_rel_pow` applies. -/
theorem exists_weilHeight_endo_le [IsAlgClosed k] (hs : L.Generates s)
    (himm : IsImmersion (prod.lift A.sch.hom hs.hom))
    (g : A.Point k →+ A.Point k) (hg : Represented g) :
    ∃ C : ℝ, ∀ x, AV.weilHeight s (g x) ≤ C * (1 + AV.weilHeight s x) := by
  obtain ⟨u, hu⟩ := hg
  have : CompactSpace A.sch.left :=
    (quasiCompact_iff_compactSpace A.sch.hom).mp inferInstance
  have : QuasiSeparatedSpace A.sch.left := quasiSeparatedSpace_of_quasiSeparated A.sch.hom
  have : IsClosedImmersion (prod.lift A.sch.hom hs.hom) :=
    isClosedImmersion_of_isImmersion _ _
  have ht := hs.pull u.left
  have hH : L.IsAmple :=
    (isVeryAmple_iff.mpr ⟨σ, inferInstance, s, hs, inferInstance⟩ :
      L.IsVeryAmple A.sch.hom).isAmple
  obtain ⟨c, hc⟩ := (hH.eventually_globallyGenerated_mul (u.left.lineMap L)⁻¹).exists
  obtain ⟨J, _, e, he⟩ := hc.exists_generates
  have hreg : ∀ lk : J × σ, (L ^ c).Reg (e lk.1 * u.left.rawMap (s lk.2)) := fun lk => by
    have := (he.reg lk.1).mul (ht.reg lk.2)
    rwa [inv_mul_cancel_right] at this
  obtain ⟨N, G, hG, hrel⟩ := Masser.Bridge.exists_rel_uniform_pow hs A.sch.hom c hreg
  obtain ⟨C, hC⟩ := exists_projectiveHeight_le_of_rel_pow (K := k) hG
  refine ⟨c + |C|, fun y => ?_⟩
  have hT : (fun lk : J × σ => (AV.schemePt y).eval (e lk.1) *
      (AV.schemePt y).eval (u.left.rawMap (s lk.2))) ≠ 0 := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (eval_ne_zero_k A he y)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (eval_ne_zero_k A ht y)
    exact Function.ne_iff.mpr ⟨(l, i), mul_ne_zero hl hi⟩
  have key := hC (fun i => (AV.schemePt y).eval (s i)) _ (eval_ne_zero_k A hs y) hT
    fun i lk => by
      rw [← map_mul, ← map_pow, ← map_mul, hrel i lk, Scheme.pt.eval_polyRaw,
        toRingHom_pt_schemePt_k]
      rfl
  rw [projectiveHeight_mul_tuple (eval_ne_zero_k A he y) (eval_ne_zero_k A ht y)] at key
  have h0 := Arith.projectiveHeight_nonneg (fun l => (AV.schemePt y).eval (e l))
  have key' : AV.weilHeight (fun i => u.left.rawMap (s i)) y ≤
      c * AV.weilHeight s y + C := by
    unfold AV.weilHeight
    linarith
  rw [weilHeight_pull'] at key'
  have hgy : (Additive.ofMul (Additive.toMul y ≫ u) : A.Point k) = g y := (hu y).symm
  rw [hgy] at key'
  have hw := weilHeight_nonneg s y
  have hcC := le_abs_self C
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) hw]

/-- **Néron–Tate pairing**, §2 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `02-sequences.tex`, lines 13–25 and the proof of `lemma:real-calculus`).
Take sections `s` of a very ample bundle `L` giving an immersion and the quadratic part
`q` of the Néron–Tate height of `L`. Its polarization is biadditive, symmetric and
positive semidefinite with `⟨x, x⟩ = 2 q(x) = h_L(x) + h_L(-x) + O(1)`; functoriality
of heights compares it with `h_L` and bounds it under represented endomorphisms. -/
theorem exists_neronTatePairing [IsAlgClosed k] (G : AbVar k) :
    ∃ (σ : Type) (_ : Finite σ) (L : G.sch.left.Line) (s : σ → G.sch.left.Raw)
      (hs : L.Generates s), IsImmersion (prod.lift G.sch.hom hs.hom) ∧
      ∃ B : G.Point k →+ G.Point k →+ ℝ, (∀ x y, B x y = B y x) ∧ (∀ x, 0 ≤ B x x) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ x, B x x ≤ c * (1 + AV.weilHeight s x) ∧
          AV.weilHeight s x ≤ c * (1 + B x x)) ∧
        ∀ g : G.Point k →+ G.Point k, Represented g →
          ∃ C : ℝ, ∀ x, B (g x) (g x) ≤ C * B x x := by
  have := AbVar.isProjective G
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple G.sch.hom
  obtain ⟨σ, hσ, s, hs, hi⟩ := LineBundle.isVeryAmple_iff.mp hL
  obtain ⟨q, hlim, hpar, C', hC'⟩ := exists_neronTate_k hs
  obtain ⟨B, hsym, hBq⟩ := exists_biadditive_of_parallelogram q hpar
  have hq0 (x : G.Point k) : 0 ≤ q x :=
    ge_of_tendsto' (hlim x) fun n => div_nonneg (weilHeight_nonneg _ _) (by positivity)
  have hfun (g : G.Point k →+ G.Point k) (hg : Represented g) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x, AV.weilHeight s (g x) ≤ D * (1 + AV.weilHeight s x) := by
    obtain ⟨D, hD⟩ := exists_weilHeight_endo_le hs hi g hg
    refine ⟨max D 0, le_max_right _ _, fun x => (hD x).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (weilHeight_nonneg _ _))
  obtain ⟨D, hD0, hD⟩ := hfun (-AddMonoidHom.id _) Represented.id.neg
  refine ⟨σ, hσ, L, s, hs, hi, B, hsym, fun x => by rw [hBq]; linarith [hq0 x],
    ⟨1 + D + |C'|, by positivity, fun x => ?_⟩, fun g hg => ?_⟩
  · have h1 := abs_le.mp (hC' x)
    have hn := hD x
    simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at hn
    have hw := weilHeight_nonneg s x
    have hw' := weilHeight_nonneg s (-x)
    have hc := le_abs_self C'
    have hc' := neg_abs_le C'
    rw [hBq]
    constructor <;> nlinarith [hq0 x, mul_nonneg hD0 hw, mul_nonneg (abs_nonneg C') hw,
      mul_nonneg hD0 (hq0 x), mul_nonneg (abs_nonneg C') (hq0 x)]
  · obtain ⟨E, hE0, hE⟩ := hfun g hg
    refine ⟨E, fun x => ?_⟩
    rw [hBq, hBq]
    have h4 : Tendsto (fun n : ℕ => ((4 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hr := (h4.add (hlim x)).const_mul E
    rw [zero_add] at hr
    have hle : q (g x) ≤ E * q x := by
      refine le_of_tendsto_of_tendsto' (hlim (g x)) hr fun n => ?_
      have hp : (0 : ℝ) < 4 ^ n := by positivity
      rw [← map_nsmul]
      have := hE ((2 ^ n : ℕ) • x)
      calc AV.weilHeight s (g ((2 ^ n : ℕ) • x)) / 4 ^ n
          ≤ E * (1 + AV.weilHeight s ((2 ^ n : ℕ) • x)) / 4 ^ n :=
            div_le_div_of_nonneg_right this hp.le
        _ = E * ((4 ^ n)⁻¹ + AV.weilHeight s ((2 ^ n : ℕ) • x) / 4 ^ n) := by
          field_simp
    linarith

end SectionConjecture.Phase2
