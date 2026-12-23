import SectionConjecture.Masser.S0.Embedded

/-!
# S7b. Translations on an embedded group variety

Let `E` be an embedded commutative group variety (`Masser.ProjGroup`). A complete system of
addition laws `F_j` of bidegree `(a, b)` gives, for a fixed `g`, forms
`F_j(·, g)` of degree `a` representing the translation `x ↦ x + g`.

* `S7b.AddLawData`, `S7b.lawData`: a chosen complete system of addition laws;
* `S7b.AddLawData.pull`: the pull-back `q ↦ q(F_j(·, g))`, homogeneous of degree `a·d`;
* `S7b.AddLawData.eval_add_eq_zero_iff`: `q(x + g) = 0 ↔ ∀ j, (pull j g q)(x) = 0`;
* `S7b.zariski`: the Zariski topology on `E.G`, induced by `ι` (a def, used as a local
  instance);
* `S7b.addRightHomeo`: translations are homeomorphisms for it;
* `S7b.exists_finset_zeroLocus_eq`: a set of forms of one degree has the zero locus of
  a finite subset.
-/

open MvPolynomial

namespace SectionConjecture.Masser

noncomputable section

namespace S7b

variable {σ : Type} [Fintype σ]

/-- The weights of bihomogeneity in `σ ⊕ σ`. -/
abbrev biWeight (σ : Type) : σ ⊕ σ → ℕ × ℕ :=
  Sum.elim (fun _ => ((1 : ℕ), (0 : ℕ))) fun _ => ((0 : ℕ), (1 : ℕ))

/-- A complete system of addition laws of `E` (the data of `E.addLaw`). -/
structure AddLawData (E : ProjGroup σ) where
  /-- The index type. -/
  J : Type
  [fintype : Fintype J]
  /-- The degree in the first variable. -/
  a : ℕ
  /-- The degree in the second variable. -/
  b : ℕ
  /-- The laws. -/
  F : J → σ → MvPolynomial (σ ⊕ σ) ℂ
  isWH : ∀ j i, (F j i).IsWeightedHomogeneous (biWeight σ) (a, b)
  cover : ∀ x y : E.G, ∃ j, (fun i => eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j i)) ≠ 0
  represents : ∀ x y j (h : (fun i => eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j i)) ≠ 0),
    PS.mk _ h = E.ι (x + y)

attribute [instance] AddLawData.fintype

theorem nonempty_addLawData (E : ProjGroup σ) : Nonempty (AddLawData E) := by
  obtain ⟨J, hJ, a, b, F, -, hW, hc, hr⟩ := E.addLaw
  exact ⟨@AddLawData.mk σ _ E J hJ a b F hW hc hr⟩

/-- A chosen complete system of addition laws. -/
def lawData (E : ProjGroup σ) : AddLawData E := Classical.choice (nonempty_addLawData E)

namespace AddLawData

variable {E : ProjGroup σ} (L : AddLawData E)

/-- The law `F_j(·, g)`, with the second variable specialised at `g`. -/
def spec (j : L.J) (g : E.G) (i : σ) : MvPolynomial σ ℂ :=
  aeval (Sum.elim X fun k => C ((E.ι g).rep k)) (L.F j i)

theorem eval_spec (j : L.J) (g : E.G) (i : σ) (v : σ → ℂ) :
    eval v (L.spec j g i) = eval (Sum.elim v (E.ι g).rep) (L.F j i) := by
  rw [spec, ← aeval_eq_eval, ← aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
  congr 1
  funext k
  rcases k with k | k <;> simp

omit [Fintype σ] in
/-- Specialising the second variable of a form of bidegree `(a, b)` gives a form of
degree `a`. -/
theorem isHomogeneous_aeval_sumElim {φ : MvPolynomial (σ ⊕ σ) ℂ} {a b : ℕ}
    (hφ : φ.IsWeightedHomogeneous (biWeight σ) (a, b)) (c : σ → ℂ) :
    (aeval (Sum.elim X fun k => C (c k)) φ : MvPolynomial σ ℂ).IsHomogeneous a := by
  rw [aeval_eq_bind₁, bind₁, aeval_def, eval₂_eq]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hw : Finsupp.weight (biWeight σ) d = (a, b) := hφ (mem_support_iff.mp hd)
  have hprod : (∏ k ∈ d.support, (Sum.elim X fun k => C (c k) : σ ⊕ σ → MvPolynomial σ ℂ) k ^
      d k).IsHomogeneous (∑ k ∈ d.support, (biWeight σ k).1 * d k) := by
    refine IsHomogeneous.prod _ _ _ fun k _ => ?_
    rcases k with k | k
    · simpa using (isHomogeneous_X ℂ k).pow (d (Sum.inl k))
    · simpa using (isHomogeneous_C σ (c k)).pow (d (Sum.inr k))
  have ha : ∑ k ∈ d.support, (biWeight σ k).1 * d k = a := by
    have := congrArg Prod.fst hw
    rw [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [ha] at hprod
  simpa using hprod.C_mul (φ.coeff d)

theorem isHomogeneous_spec (j : L.J) (g : E.G) (i : σ) : (L.spec j g i).IsHomogeneous L.a :=
  isHomogeneous_aeval_sumElim (L.isWH j i) _

/-- The pull-back of `q` along the translation by `g`, through the law `j`. -/
def pull (j : L.J) (g : E.G) (q : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  bind₁ (L.spec j g) q

theorem isHomogeneous_pull (j : L.J) (g : E.G) {q : MvPolynomial σ ℂ} {d : ℕ}
    (hq : q.IsHomogeneous d) : (L.pull j g q).IsHomogeneous (L.a * d) := by
  rw [pull, ← aeval_eq_bind₁]
  exact hq.aeval _ fun i => L.isHomogeneous_spec j g i

theorem eval_pull (j : L.J) (g : E.G) (q : MvPolynomial σ ℂ) (v : σ → ℂ) :
    eval v (L.pull j g q) =
      eval (fun i => eval (Sum.elim v (E.ι g).rep) (L.F j i)) q := by
  rw [pull, ← aeval_eq_eval, aeval_bind₁]
  simp only [aeval_eq_eval, L.eval_spec]

/-- **Translation by `g` through the laws.** A form `q` vanishes at `x + g` if and only if
all pull-backs `q(F_j(·, g))` vanish at `x`. -/
theorem eval_add_eq_zero_iff {q : MvPolynomial σ ℂ} {d : ℕ} (hq : q.IsHomogeneous d)
    (x g : E.G) :
    eval (E.ι (x + g)).rep q = 0 ↔ ∀ j, eval (E.ι x).rep (L.pull j g q) = 0 := by
  simp only [L.eval_pull]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, rfl⟩ : ∃ c, q = C c :=
      ⟨q.coeff 0, totalDegree_eq_zero_iff_eq_C.mp
        (Nat.le_zero.mp hq.totalDegree_le)⟩
    obtain ⟨j, -⟩ := L.cover x g
    simp only [eval_C]
    exact ⟨fun h _ => h, fun h => h j⟩
  · have h00 : eval (0 : σ → ℂ) q = 0 := by
      have := eval_smul_of_isHomogeneous hq (0 : ℂ) (0 : σ → ℂ)
      simpa [zero_pow hd.ne'] using this
    constructor
    · intro h j
      by_cases h0 : (fun i => eval (Sum.elim (E.ι x).rep (E.ι g).rep) (L.F j i)) = 0
      · rw [h0, h00]
      · exact (PS.eval_rep_eq_zero_iff hq (L.represents x g j h0)).mp h
    · intro h
      obtain ⟨j, hj⟩ := L.cover x g
      exact (PS.eval_rep_eq_zero_iff hq (L.represents x g j hj)).mpr (h j)

end AddLawData

/-! ## Finitely many forms suffice -/

omit [Fintype σ] in
/-- A set of forms of one degree has the zero locus of a finite subset. -/
theorem exists_finset_zeroLocus_eq [Finite σ] {S : Set (MvPolynomial σ ℂ)} {m : ℕ}
    (hS : ∀ q ∈ S, q.IsHomogeneous m) :
    ∃ f : Finset (MvPolynomial σ ℂ), ↑f ⊆ S ∧ PS.zeroLocus ↑f = PS.zeroLocus S := by
  have hle : Submodule.span ℂ S ≤ homogeneousSubmodule σ ℂ m :=
    Submodule.span_le.mpr fun q hq => (mem_homogeneousSubmodule m q).mpr (hS q hq)
  obtain ⟨f, hfS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (Submodule.FG.of_le (homogeneousSubmodule_fg σ ℂ m) hle)
  refine ⟨f, hfS, subset_antisymm (fun x hx q hq => ?_) (PS.zeroLocus_anti hfS)⟩
  have hker : Submodule.span ℂ (f : Set (MvPolynomial σ ℂ)) ≤
      LinearMap.ker (aeval x.rep).toLinearMap :=
    Submodule.span_le.mpr fun p hp => by simpa using hx p hp
  have := hker (hspan ▸ Submodule.subset_span hq)
  simpa using this

/-! ## The Zariski topology on `E.G` -/

/-- The Zariski topology on `E.G`, induced by `ι`. -/
@[instance_reducible]
def zariski (E : ProjGroup σ) : TopologicalSpace E.G :=
  TopologicalSpace.induced E.ι inferInstance

attribute [local instance] zariski

variable {E : ProjGroup σ}

theorem isInducing_ι : Topology.IsInducing E.ι := ⟨rfl⟩

theorem isEmbedding_ι : Topology.IsEmbedding E.ι := ⟨isInducing_ι, E.injective⟩

theorem continuous_ι : Continuous E.ι := isInducing_ι.continuous

/-- Closed subsets of `E.G` are the preimages of zero loci of forms. -/
theorem isClosed_iff {A : Set E.G} :
    IsClosed A ↔ ∃ S : Set (MvPolynomial σ ℂ), (∀ p ∈ S, ∃ n, p.IsHomogeneous n) ∧
      A = E.ι ⁻¹' PS.zeroLocus S := by
  rw [isInducing_ι.isClosed_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨S, hS, rfl⟩ := PS.isClosed_iff.mp ht
    exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨_, PS.isClosed_zeroLocus hS, rfl⟩

theorem isClosed_preimage_zeroLocus {S : Set (MvPolynomial σ ℂ)}
    (hS : ∀ p ∈ S, ∃ n, p.IsHomogeneous n) : IsClosed (E.ι ⁻¹' PS.zeroLocus S) :=
  isClosed_iff.mpr ⟨S, hS, rfl⟩

namespace AddLawData

variable (L : AddLawData E)

/-- The pull-backs of a set of forms along the translation by `g`. -/
def pullSet (g : E.G) (S : Set (MvPolynomial σ ℂ)) : Set (MvPolynomial σ ℂ) :=
  ⋃ j, L.pull j g '' S

theorem isHomogeneous_pullSet (g : E.G) {S : Set (MvPolynomial σ ℂ)}
    (hS : ∀ p ∈ S, ∃ n, p.IsHomogeneous n) : ∀ p ∈ L.pullSet g S, ∃ n, p.IsHomogeneous n := by
  intro p hp
  simp only [pullSet, Set.mem_iUnion, Set.mem_image] at hp
  obtain ⟨j, q, hq, rfl⟩ := hp
  obtain ⟨n, hn⟩ := hS q hq
  exact ⟨_, L.isHomogeneous_pull j g hn⟩

theorem preimage_add_zeroLocus (g : E.G) {S : Set (MvPolynomial σ ℂ)}
    (hS : ∀ p ∈ S, ∃ n, p.IsHomogeneous n) :
    (fun x => x + g) ⁻¹' (E.ι ⁻¹' PS.zeroLocus S) =
      E.ι ⁻¹' PS.zeroLocus (L.pullSet g S) := by
  ext x
  simp only [Set.mem_preimage, PS.zeroLocus, Set.mem_ofPred_eq, pullSet, Set.mem_iUnion,
    Set.mem_image]
  constructor
  · rintro h _ ⟨j, q, hq, rfl⟩
    obtain ⟨n, hn⟩ := hS q hq
    exact (L.eval_add_eq_zero_iff hn x g).mp (h q hq) j
  · intro h q hq
    obtain ⟨n, hn⟩ := hS q hq
    exact (L.eval_add_eq_zero_iff hn x g).mpr fun j => h _ ⟨j, q, hq, rfl⟩

end AddLawData

/-! ## Translations are homeomorphisms -/

theorem continuous_add_right (g : E.G) : Continuous fun x : E.G => x + g := by
  refine continuous_iff_isClosed.mpr fun A hA => ?_
  obtain ⟨S, hS, rfl⟩ := isClosed_iff.mp hA
  rw [(lawData E).preimage_add_zeroLocus g hS]
  exact isClosed_preimage_zeroLocus ((lawData E).isHomogeneous_pullSet g hS)

/-- The translation by `g` as a homeomorphism of `E.G`. -/
def addRightHomeo (g : E.G) : E.G ≃ₜ E.G where
  toEquiv := Equiv.addRight g
  continuous_toFun := continuous_add_right g
  continuous_invFun := (continuous_add_right (-g)).congr fun x => by simp

@[simp]
theorem addRightHomeo_apply (g x : E.G) : addRightHomeo g x = x + g := rfl

theorem image_add_right_eq_preimage (g : E.G) (A : Set E.G) :
    (fun x => x + g) '' A = (fun x => x + -g) ⁻¹' A := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨x + -g, h, by simp⟩⟩

theorem IsClosed.image_add_right {A : Set E.G} (hA : IsClosed A) (g : E.G) :
    IsClosed ((fun x => x + g) '' A) := by
  rw [image_add_right_eq_preimage]
  exact hA.preimage (continuous_add_right _)

theorem IsIrreducible.image_add_right {A : Set E.G} (hA : IsIrreducible A) (g : E.G) :
    IsIrreducible ((fun x => x + g) '' A) :=
  hA.image _ (continuous_add_right g).continuousOn

/-! ## Zeros of translates -/

/-- The points `x` with `P(x + τ) = 0` for all `τ ∈ T`. -/
def shiftZeros (T : Set E.G) (P : MvPolynomial σ ℂ) : Set E.G :=
  {x | ∀ τ ∈ T, eval (E.ι (x + τ)).rep P = 0}

/-- `shiftZeros T P` is cut out in `E.G` by finitely many forms of degree `a · deg P`. -/
theorem exists_finset_shiftZeros_eq (T : Set E.G) {P : MvPolynomial σ ℂ} {m : ℕ}
    (hP : P.IsHomogeneous m) :
    ∃ f : Finset (MvPolynomial σ ℂ), (∀ q ∈ f, q.IsHomogeneous ((lawData E).a * m)) ∧
      shiftZeros T P = E.ι ⁻¹' PS.zeroLocus ↑f := by
  set L := lawData E
  set S : Set (MvPolynomial σ ℂ) := {q | ∃ j, ∃ τ ∈ T, q = L.pull j τ P}
  have hS : ∀ q ∈ S, q.IsHomogeneous (L.a * m) := by
    rintro q ⟨j, τ, -, rfl⟩
    exact L.isHomogeneous_pull j τ hP
  obtain ⟨f, hfS, hf⟩ := exists_finset_zeroLocus_eq hS
  refine ⟨f, fun q hq => hS q (hfS hq), ?_⟩
  rw [hf]
  ext x
  simp only [shiftZeros, Set.mem_ofPred_eq, Set.mem_preimage, PS.zeroLocus, S]
  constructor
  · rintro h _ ⟨j, τ, hτ, rfl⟩
    exact (L.eval_add_eq_zero_iff hP x τ).mp (h τ hτ) j
  · intro h τ hτ
    exact (L.eval_add_eq_zero_iff hP x τ).mpr fun j => h _ ⟨j, τ, hτ, rfl⟩

theorem isClosed_shiftZeros (T : Set E.G) {P : MvPolynomial σ ℂ} {m : ℕ}
    (hP : P.IsHomogeneous m) : IsClosed (shiftZeros T P) := by
  obtain ⟨f, hf, he⟩ := exists_finset_shiftZeros_eq T hP
  rw [he]
  exact isClosed_preimage_zeroLocus fun q hq => ⟨_, hf q hq⟩


end S7b

end

end SectionConjecture.Masser
