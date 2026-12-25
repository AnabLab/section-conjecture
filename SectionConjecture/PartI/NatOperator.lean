import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Natural operators on continuous functions and successive approximation

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.219–251). The cochains with coefficients in a
topological module `M` over `R = ℤ_p[[Γ]]` are the continuous functions `C(X, M)` on a compact
space `X`, and their differentials are natural in `M`. The manuscript argues "by induction through
the finite vector spaces `𝔪^b/𝔪^{b+1}`" and passes to the limit. Here this is done for a pair of
composable natural operators: if the pair is exact for the residue module `k`, then it is exact
for finite discrete `p`-primary modules (`ExactOn.of_finite`), hence for compact modules with a
countable basis of open submodules with `p`-primary quotients (`ExactOn.of_isGood`). This holds
for `ℤ_p[[Γ]]`, its open left ideals and `ℤ_p[Γ/N]` at the same time, which is the compatibility
with completed change of scalars.
-/

noncomputable section

namespace SectionConjecture.PartI.BoundedModel

open Topology

/-- Postcomposition of a continuous function with a continuous linear map. -/
def post {R X M N : Type} [Ring R] [TopologicalSpace X] [AddCommGroup M] [TopologicalSpace M]
    [Module R M] [AddCommGroup N] [TopologicalSpace N] [Module R N] (f : M →L[R] N)
    (c : C(X, M)) : C(X, N) :=
  ⟨fun x ↦ f (c x), f.continuous.comp c.continuous⟩

@[simp] theorem post_apply {R X M N : Type} [Ring R] [TopologicalSpace X] [AddCommGroup M]
    [TopologicalSpace M] [Module R M] [AddCommGroup N] [TopologicalSpace N] [Module R N]
    (f : M →L[R] N) (c : C(X, M)) (x : X) : post f c x = f (c x) := rfl

variable (R : Type) [Ring R] [TopologicalSpace R]

/-- An additive operator `C(X, M) → C(Y, M)`, natural in the topological `R`-module `M`. The
differentials of the continuous cochains are of this form. -/
structure NatOp (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The operator with coefficients in `M`. -/
  app (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
    [ContinuousSMul R M] : C(X, M) →+ C(Y, M)
  /-- Naturality in the coefficients. -/
  app_post {M N : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [Module R M] [ContinuousSMul R M] [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [Module R N] [ContinuousSMul R N] (f : M →L[R] N) (c : C(X, M)) :
    app N (post f c) = post f (app M c)

variable {R} {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- The composite of two natural operators vanishes. -/
def IsComplex (T₀ : NatOp R X₀ X₁) (T₁ : NatOp R X₁ X₂) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
    [ContinuousSMul R M] (c : C(X₀, M)), T₁.app M (T₀.app M c) = 0

/-- Exactness of a pair of natural operators with coefficients in `M`. -/
def ExactOn (T₀ : NatOp R X₀ X₁) (T₁ : NatOp R X₁ X₂) (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M] : Prop :=
  ∀ x : C(X₁, M), T₁.app M x = 0 → ∃ y : C(X₀, M), T₀.app M y = x

variable (R) in
/-- Every nonzero finite discrete `p`-primary module contains the module `k`. For
`R = ℤ_p[[Γ]]` with `Γ` pro-`p` this holds for `k = 𝔽_p`. -/
def HasSimple (p : ℕ) (k : Type) [AddCommGroup k] [Module R k] : Prop :=
  ∀ (Q : Type) [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [Module R Q] [ContinuousSMul R Q] [Finite Q] [Nontrivial Q],
    (∃ n : ℕ, ∀ q : Q, p ^ n • q = 0) → ∃ j : k →ₗ[R] Q, Function.Injective j

variable (R) in
/-- Compact modules with a countable basis of open submodules whose quotients are killed by a
power of `p`. -/
structure IsGood (p : ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M] [Module R M] : Prop where
  compact : CompactSpace M
  t2 : T2Space M
  exists_basis : ∃ F : ℕ → Submodule R M, F 0 = ⊤ ∧ (∀ k, IsOpen (F k : Set M)) ∧ Antitone F ∧
    (∀ U ∈ 𝓝 (0 : M), ∃ k, (F k : Set M) ⊆ U) ∧ ∀ k, ∃ n : ℕ, ∀ m : M, p ^ n • m ∈ F k

section Lifting

omit [TopologicalSpace R]

variable {X M N : Type} [TopologicalSpace X] [AddCommGroup M] [TopologicalSpace M]
  [Module R M] [AddCommGroup N] [TopologicalSpace N] [Module R N]

/-- Continuous functions lift along surjections onto discrete modules. -/
theorem exists_post_eq [DiscreteTopology N] (f : M →L[R] N) (hf : Function.Surjective f)
    (c : C(X, N)) : ∃ c' : C(X, M), post f c' = c :=
  ⟨⟨fun x ↦ Function.surjInv hf (c x),
    (continuous_of_discreteTopology (f := Function.surjInv hf)).comp c.continuous⟩,
    ContinuousMap.ext fun x ↦ Function.surjInv_eq hf (c x)⟩

/-- A continuous function with values in the image of an embedding factors. -/
theorem exists_post_eq_of_mem_range (f : M →L[R] N) (hf : IsInducing f) (c : C(X, N))
    (hc : ∀ x, c x ∈ Set.range f) : ∃ c' : C(X, M), post f c' = c := by
  choose g hg using hc
  exact ⟨⟨g, hf.continuous_iff.mpr (c.continuous.congr fun x ↦ (hg x).symm)⟩,
    ContinuousMap.ext hg⟩

theorem post_injective (f : M →L[R] N) (hf : Function.Injective f) :
    Function.Injective (post (X := X) f) := fun _ _ h ↦
  ContinuousMap.ext fun x ↦ hf (DFunLike.congr_fun h x)

end Lifting

section Devissage

variable {T₀ : NatOp R X₀ X₁} {T₁ : NatOp R X₁ X₂}

/-- One step of the approximation: a cocycle with values in `M` whose image in the discrete
quotient `N` is a coboundary is, up to a coboundary, a cocycle with values in the kernel. -/
theorem exists_sub_mem_ker (hT : IsComplex T₀ T₁) {M N : Type} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [Module R N]
    [ContinuousSMul R N] [DiscreteTopology N] (g : M →L[R] N) (hg : Function.Surjective g)
    (hN : ExactOn T₀ T₁ N) (x : C(X₁, M)) (hx : T₁.app M x = 0) :
    ∃ y : C(X₀, M), T₁.app M (x - T₀.app M y) = 0 ∧ post g (x - T₀.app M y) = 0 := by
  obtain ⟨z, hz⟩ := hN (post g x) (by rw [T₁.app_post, hx]; ext; simp)
  obtain ⟨y, rfl⟩ := exists_post_eq g hg z
  refine ⟨y, by rw [map_sub, hx, hT, sub_zero], ?_⟩
  rw [T₀.app_post] at hz
  ext s
  have := DFunLike.congr_fun hz s
  simp only [post_apply] at this
  simp [this]

/-- Exactness passes to extensions with discrete quotient. -/
theorem ExactOn.of_extension (hT : IsComplex T₀ T₁) {A M N : Type} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [Module R A] [ContinuousSMul R A]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
    [ContinuousSMul R M] [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [Module R N] [ContinuousSMul R N] [DiscreteTopology N] (f : A →L[R] M)
    (hf : IsEmbedding f) (g : M →L[R] N) (hg : Function.Surjective g)
    (hfg : ∀ m, g m = 0 → m ∈ Set.range f) (hA : ExactOn T₀ T₁ A) (hN : ExactOn T₀ T₁ N) :
    ExactOn T₀ T₁ M := by
  intro x hx
  obtain ⟨y, hy, hy'⟩ := exists_sub_mem_ker hT g hg hN x hx
  obtain ⟨z, hz⟩ := exists_post_eq_of_mem_range f hf.isInducing _
    fun s ↦ hfg _ (DFunLike.congr_fun hy' s)
  obtain ⟨w, hw⟩ := hA z (post_injective f hf.injective (by
    rw [← T₁.app_post, hz, hy]; ext; simp))
  refine ⟨y + post f w, ?_⟩
  rw [map_add, T₀.app_post, hw, hz, add_sub_cancel]

variable {p : ℕ} {k : Type} [AddCommGroup k] [TopologicalSpace k] [DiscreteTopology k]
  [Module R k] [ContinuousSMul R k] [Nontrivial k]

/-- Dévissage: exactness for `k` gives exactness for finite discrete `p`-primary modules. -/
theorem ExactOn.of_finite (hT : IsComplex T₀ T₁) (hs : HasSimple R p k) (hk : ExactOn T₀ T₁ k)
    (Q : Type) [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [Module R Q] [ContinuousSMul R Q] [Finite Q] (hQ : ∃ n : ℕ, ∀ q : Q, p ^ n • q = 0) :
    ExactOn T₀ T₁ Q := by
  induction h : Nat.card Q using Nat.strong_induction_on generalizing Q with
  | _ m ih =>
  subst h
  rcases subsingleton_or_nontrivial Q with hQ0 | hQ0
  · exact fun x _ ↦ ⟨0, ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨j, hj⟩ := hs Q hQ
  let W : Submodule R Q := LinearMap.range j
  have : DiscreteTopology (Q ⧸ W) :=
    QuotientAddGroup.discreteTopology (N := W.toAddSubgroup) (isOpen_discrete _)
  let f : k →L[R] Q := ⟨j, continuous_of_discreteTopology⟩
  let g : Q →L[R] Q ⧸ W := ⟨W.mkQ, continuous_of_discreteTopology⟩
  have : Finite (Q ⧸ W) := Finite.of_surjective _ W.mkQ_surjective
  have hWne : Nontrivial W := (LinearEquiv.ofInjective j hj).toEquiv.symm.nontrivial
  have hcard : Nat.card (Q ⧸ W) < Nat.card Q := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W.toAddSubgroup
    have h2 : 1 < Nat.card W := Finite.one_lt_card
    have h3 : 0 < Nat.card (Q ⧸ W) := Nat.card_pos
    exact h1.symm ▸ lt_mul_of_one_lt_right h3 h2
  refine ExactOn.of_extension hT f (IsClosedEmbedding.of_continuous_injective_isClosedMap
    f.continuous hj fun _ _ ↦ isClosed_discrete _).isEmbedding g W.mkQ_surjective
    (fun m hm ↦ (Submodule.Quotient.mk_eq_zero W).mp hm) hk (ih _ hcard (Q ⧸ W) ?_ rfl)
  obtain ⟨n, hn⟩ := hQ
  refine ⟨n, fun q ↦ ?_⟩
  obtain ⟨q, rfl⟩ := W.mkQ_surjective q
  rw [← map_nsmul, hn, map_zero]

/-- One step in the filtration of a good module. -/
private theorem exists_step (hT : IsComplex T₀ T₁) (hs : HasSimple R p k) (hk : ExactOn T₀ T₁ k)
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
    [ContinuousSMul R M] [CompactSpace M] (V W : Submodule R M) (hV : IsOpen (V : Set M))
    (hW : IsOpen (W : Set M)) (hp : ∃ n : ℕ, ∀ m : M, p ^ n • m ∈ W)
    (x : C(X₁, M)) (hx : T₁.app M x = 0) (hxV : ∀ s, x s ∈ V) :
    ∃ y : C(X₀, M), (∀ s, y s ∈ V) ∧ T₁.app M (x - T₀.app M y) = 0 ∧
      ∀ s, (x - T₀.app M y) s ∈ W := by
  let W' : Submodule R V := W.comap V.subtype
  have hW' : IsOpen (W' : Set V) := hW.preimage continuous_subtype_val
  have : CompactSpace V := isCompact_iff_compactSpace.mp
    (AddSubgroup.isClosed_of_isOpen V.toAddSubgroup hV).isCompact
  have : DiscreteTopology (V ⧸ W') :=
    QuotientAddGroup.discreteTopology (N := W'.toAddSubgroup) hW'
  have : CompactSpace (V ⧸ W') := Quotient.compactSpace
  have : Finite (V ⧸ W') := finite_of_compact_of_discrete
  have hQ : ExactOn T₀ T₁ (V ⧸ W') := by
    refine ExactOn.of_finite hT hs hk _ ?_
    obtain ⟨n, hn⟩ := hp
    refine ⟨n, fun q ↦ ?_⟩
    obtain ⟨q, rfl⟩ := W'.mkQ_surjective q
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero W').mpr (by simpa [W'] using hn q)
  let ι : V →L[R] M := ⟨V.subtype, continuous_subtype_val⟩
  let g : V →L[R] V ⧸ W' := ⟨W'.mkQ, continuous_quot_mk⟩
  have hι : Function.Injective ι := Subtype.val_injective
  let x' : C(X₁, V) := ⟨fun s ↦ ⟨x s, hxV s⟩, by fun_prop⟩
  have hx' : post ι x' = x := rfl
  obtain ⟨y, hy, hy'⟩ := exists_sub_mem_ker hT g W'.mkQ_surjective hQ x'
    (post_injective ι hι (by rw [← T₁.app_post, hx', hx]; ext; simp))
  have e : x - T₀.app M (post ι y) = post ι (x' - T₀.app V y) := by
    rw [T₀.app_post]
    ext s
    rfl
  refine ⟨post ι y, fun s ↦ (y s).2, ?_, fun s ↦ ?_⟩
  · rw [e, T₁.app_post, hy]; ext; simp
  · rw [e]
    exact (Submodule.Quotient.mk_eq_zero W').mp (DFunLike.congr_fun hy' s)

/-- **Successive approximation**: exactness for `k` gives exactness for compact modules with a
countable basis of open submodules with `p`-primary quotients. -/
theorem ExactOn.of_isGood (hT : IsComplex T₀ T₁) (hs : HasSimple R p k) (hk : ExactOn T₀ T₁ k)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
    [ContinuousSMul R M] (hM : IsGood R p M) : ExactOn T₀ T₁ M := by
  intro x hx
  have := hM.compact
  have := hM.t2
  obtain ⟨F, hF0, hFo, hFa, hFb, hFp⟩ := hM.exists_basis
  let St (n : ℕ) := {x : C(X₁, M) // T₁.app M x = 0 ∧ ∀ s, x s ∈ F n}
  have step (n : ℕ) (x : St n) : ∃ y : C(X₀, M), (∀ s, y s ∈ F n) ∧
      T₁.app M (x.1 - T₀.app M y) = 0 ∧ ∀ s, (x.1 - T₀.app M y) s ∈ F (n + 1) :=
    exists_step hT hs hk (F n) (F (n + 1)) (hFo n) (hFo _) (hFp _) x.1 x.2.1 x.2.2
  choose y hy1 hy2 hy3 using step
  let xs : (n : ℕ) → St n := Nat.rec ⟨x, hx, fun s ↦ by rw [hF0]; trivial⟩
    fun n x ↦ ⟨x.1 - T₀.app M (y n x), hy2 n x, hy3 n x⟩
  let Y (n : ℕ) : C(X₀, M) := ∑ i ∈ Finset.range n, y i (xs i)
  have hxs (n : ℕ) : (xs n).1 = x - T₀.app M (Y n) := by
    induction n with
    | zero => simp [Y, xs]
    | succ n ih =>
      change (xs n).1 - T₀.app M (y n (xs n)) = _
      rw [ih]
      simp only [Y, Finset.sum_range_succ, map_add]
      abel
  -- the partial sums are Cauchy, uniformly in the point
  have hY (m n : ℕ) (hmn : m ≤ n) (s : X₀) : Y n s - Y m s ∈ F m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : Y (n + 1) s - Y m s = (Y n s - Y m s) + y n (xs n) s := by
        simp only [Y, Finset.sum_range_succ, ContinuousMap.add_apply]
        abel
      rw [this]
      exact add_mem ih (hFa hmn (hy1 n (xs n) s))
  have hlim (s : X₀) : ∃ a : M, ∀ m, a - Y m s ∈ F m := by
    have hc (m : ℕ) : IsClosed {b : M | b - Y m s ∈ F m} :=
      (AddSubgroup.isClosed_of_isOpen (F m).toAddSubgroup (hFo m)).preimage
        (continuous_id.sub continuous_const)
    obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m ↦ {b : M | b - Y m s ∈ F m}) (fun m b hb ↦ by
        have : b - Y m s = (b - Y (m + 1) s) + (Y (m + 1) s - Y m s) := by abel
        change b - Y m s ∈ F m
        rw [this]
        exact add_mem (hFa m.le_succ hb) (hY m _ m.le_succ s))
      (fun m ↦ ⟨Y m s, by simp⟩) (hc 0).isCompact hc
    exact ⟨a, fun m ↦ Set.mem_iInter.mp ha m⟩
  choose z hz using hlim
  have hzc : Continuous z := by
    refine continuous_iff_continuousAt.mpr fun s₀ ↦ tendsto_sub_nhds_zero_iff.mp fun U hU ↦ ?_
    obtain ⟨m, hm⟩ := hFb U hU
    have ho : IsOpen {s | Y m s - Y m s₀ ∈ F m} :=
      (hFo m).preimage ((Y m).continuous.sub continuous_const)
    refine Filter.mem_map.mpr <| Filter.mem_of_superset (ho.mem_nhds
      (show Y m s₀ - Y m s₀ ∈ F m by simp)) fun s hs ↦ hm ?_
    have : z s - z s₀ = (z s - Y m s) + (Y m s - Y m s₀) - (z s₀ - Y m s₀) := by abel
    change z s - z s₀ ∈ F m
    rw [this]
    exact sub_mem (add_mem (hz s m) hs) (hz s₀ m)
  let Z : C(X₀, M) := ⟨z, hzc⟩
  -- operators preserve functions with values in a submodule
  have hval (m : ℕ) (s : X₁) : T₀.app M (Z - Y m) s ∈ F m := by
    let ι : F m →L[R] M := ⟨(F m).subtype, continuous_subtype_val⟩
    let w : C(X₀, F m) := ⟨fun s ↦ ⟨(Z - Y m) s, hz s m⟩, by fun_prop⟩
    have hw : post ι w = Z - Y m := rfl
    rw [← hw, T₀.app_post]
    exact (T₀.app (F m) w s).2
  refine ⟨Z, ContinuousMap.ext fun s ↦ ?_⟩
  have hmem (m : ℕ) : T₀.app M Z s - x s ∈ F m := by
    have h1 := (xs m).2.2 s
    rw [hxs] at h1
    have h2 := hval m s
    rw [map_sub] at h2
    have : T₀.app M Z s - x s =
        (T₀.app M Z - T₀.app M (Y m)) s - (x - T₀.app M (Y m)) s := by
      simp only [ContinuousMap.sub_apply]
      abel
    rw [this]
    exact sub_mem h2 h1
  by_contra hne
  obtain ⟨m, hm⟩ := hFb {T₀.app M Z s - x s}ᶜ
    (isOpen_compl_singleton.mem_nhds fun h ↦ hne (sub_eq_zero.mp h.symm))
  exact hm (hmem m) rfl

end Devissage

section Sum

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Glue continuous functions on the two parts of a disjoint union. -/
def glue {M : Type} [TopologicalSpace M] (c : C(X, M)) (d : C(Y, M)) : C(X ⊕ Y, M) :=
  ⟨Sum.elim c d, c.continuous.sumElim d.continuous⟩

/-- Restriction to the first part. -/
def fstPart {M : Type} [TopologicalSpace M] (c : C(X ⊕ Y, M)) : C(X, M) :=
  ⟨fun x ↦ c (.inl x), c.continuous.comp continuous_inl⟩

/-- Restriction to the second part. -/
def sndPart {M : Type} [TopologicalSpace M] (c : C(X ⊕ Y, M)) : C(Y, M) :=
  ⟨fun x ↦ c (.inr x), c.continuous.comp continuous_inr⟩

section

variable {M : Type} [TopologicalSpace M]

@[simp] theorem fstPart_apply (c : C(X ⊕ Y, M)) (x : X) : fstPart c x = c (.inl x) := rfl
@[simp] theorem sndPart_apply (c : C(X ⊕ Y, M)) (x : Y) : sndPart c x = c (.inr x) := rfl
@[simp] theorem glue_inl (c : C(X, M)) (d : C(Y, M)) (x : X) : glue c d (.inl x) = c x := rfl
@[simp] theorem glue_inr (c : C(X, M)) (d : C(Y, M)) (x : Y) : glue c d (.inr x) = d x := rfl
@[simp] theorem fstPart_glue (c : C(X, M)) (d : C(Y, M)) : fstPart (glue c d) = c := rfl
@[simp] theorem sndPart_glue (c : C(X, M)) (d : C(Y, M)) : sndPart (glue c d) = d := rfl

theorem glue_parts (c : C(X ⊕ Y, M)) : glue (fstPart c) (sndPart c) = c :=
  ContinuousMap.ext (by rintro (x | x) <;> rfl)

theorem glue_eq_zero_iff [Zero M] (c : C(X, M)) (d : C(Y, M)) :
    glue c d = 0 ↔ c = 0 ∧ d = 0 :=
  ⟨fun h ↦ ⟨ContinuousMap.ext fun x ↦ DFunLike.congr_fun h (.inl x),
    ContinuousMap.ext fun x ↦ DFunLike.congr_fun h (.inr x)⟩,
    fun ⟨h, h'⟩ ↦ by subst h h'; exact ContinuousMap.ext (by rintro (x | x) <;> rfl)⟩

end

/-- The operator into a disjoint union with the given components. -/
def NatOp.intoSum (S : NatOp R X Y) (T : NatOp R X Z) : NatOp R X (Y ⊕ Z) where
  app M _ _ _ _ _ :=
    { toFun c := glue (S.app M c) (T.app M c)
      map_zero' := by ext (x | x) <;> simp
      map_add' c d := by ext (x | x) <;> simp }
  app_post f c := by ext (x | x) <;> simp [S.app_post, T.app_post]

/-- The operator out of a disjoint union with the given components. -/
def NatOp.outSum (S : NatOp R X Z) (T : NatOp R Y Z) : NatOp R (X ⊕ Y) Z where
  app M _ _ _ _ _ :=
    { toFun c := S.app M (fstPart c) + T.app M (sndPart c)
      map_zero' := by
        rw [show fstPart (0 : C(X ⊕ Y, M)) = 0 from rfl,
          show sndPart (0 : C(X ⊕ Y, M)) = 0 from rfl, map_zero, map_zero, add_zero]
      map_add' c d := by
        rw [show fstPart (c + d) = fstPart c + fstPart d from rfl,
          show sndPart (c + d) = sndPart c + sndPart d from rfl, map_add, map_add]
        abel }
  app_post f c := by
    have h1 := S.app_post f (fstPart c)
    have h2 := T.app_post f (sndPart c)
    ext x
    have h1 := DFunLike.congr_fun h1 x
    have h2 := DFunLike.congr_fun h2 x
    simp only [post_apply] at h1 h2
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMap.add_apply, post_apply, map_add,
      ← h1, ← h2]
    rfl

/-- The zero operator. -/
def NatOp.zero : NatOp R X Y where
  app _ _ _ _ _ _ := 0
  app_post f c := by ext; simp

@[simp] theorem NatOp.intoSum_app (S : NatOp R X Y) (T : NatOp R X Z) (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M]
    (c : C(X, M)) : (S.intoSum T).app M c = glue (S.app M c) (T.app M c) := rfl

@[simp] theorem NatOp.outSum_app (S : NatOp R X Z) (T : NatOp R Y Z) (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M]
    (c : C(X ⊕ Y, M)) : (S.outSum T).app M c = S.app M (fstPart c) + T.app M (sndPart c) := rfl

@[simp] theorem NatOp.zero_app (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M]
    (c : C(X, M)) : (NatOp.zero : NatOp R X Y).app M c = 0 := rfl

end Sum

section Lin

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {a : ℕ}

/-- The combination `x ↦ ∑ⱼ eⱼ(x) vⱼ` of functions `eⱼ` with values in `R` and coefficients in
a left module: the element of `C(X, R)ᵃ ⊗ M` in the notation of the draft. -/
def lin {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
    [ContinuousSMul R M] (e : Fin a → C(X, R)) (v : Fin a → M) : C(X, M) :=
  ⟨fun x ↦ ∑ j, e j x • v j, by fun_prop⟩

section

variable {M N : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
  [ContinuousSMul R M] [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [Module R N] [ContinuousSMul R N]

theorem lin_apply (e : Fin a → C(X, R)) (v : Fin a → M) (x : X) :
    lin e v x = ∑ j, e j x • v j := rfl

theorem lin_add (e : Fin a → C(X, R)) (v w : Fin a → M) : lin e (v + w) = lin e v + lin e w := by
  ext x; simp [lin_apply, Finset.sum_add_distrib]

theorem lin_zero (e : Fin a → C(X, R)) : lin e (0 : Fin a → M) = 0 := by
  ext x; simp [lin_apply]

theorem zero_lin (v : Fin a → M) : lin (0 : Fin a → C(X, R)) v = 0 := by
  ext x; simp [lin_apply]

theorem lin_single (e : Fin a → C(X, R)) (j : Fin a) (m : M) (x : X) :
    lin e (Pi.single j m) x = e j x • m := by
  classical
  rw [lin_apply, Finset.sum_eq_single j] <;> simp +contextual

theorem post_lin (f : M →L[R] N) (e : Fin a → C(X, R)) (v : Fin a → M) :
    post f (lin e v) = lin e fun j ↦ f (v j) := by
  ext x; simp [lin_apply]

/-- Natural operators are linear for right multiplication by coefficients. -/
theorem NatOp.app_lin [IsTopologicalRing R] (T : NatOp R X Y) (e : Fin a → C(X, R))
    (v : Fin a → M) : T.app M (lin e v) = lin (fun j ↦ T.app R (e j)) v := by
  have h (j : Fin a) : T.app M (post (ContinuousLinearMap.toSpanSingleton R (v j)) (e j)) =
      post (ContinuousLinearMap.toSpanSingleton R (v j)) (T.app R (e j)) := T.app_post _ _
  have h1 : lin e v = ∑ j, post (ContinuousLinearMap.toSpanSingleton R (v j)) (e j) := by
    ext x; simp [lin_apply]
  rw [h1, map_sum]
  simp only [h]
  ext x; simp [lin_apply]

end

/-- Right multiplication by a finite family of functions, as a natural operator. -/
def NatOp.ofLin (e : Fin a → C(X, R)) : NatOp R (Fin a) X where
  app _ _ _ _ _ _ :=
    { toFun v := lin e v
      map_zero' := lin_zero e
      map_add' v w := lin_add e v w }
  app_post f v := (post_lin f e v).symm

@[simp] theorem NatOp.ofLin_app (e : Fin a → C(X, R)) (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M]
    (v : C(Fin a, M)) : (NatOp.ofLin e).app M v = lin e v := rfl

end Lin

section Step

variable {X₃ : Type} [TopologicalSpace X₃] [IsTopologicalRing R] {p : ℕ} {k : Type}
  [AddCommGroup k] [TopologicalSpace k] [DiscreteTopology k] [Module R k] [ContinuousSMul R k]
  [Nontrivial k]

omit [TopologicalSpace R] [IsTopologicalRing R] in
/-- An open submodule of a good module is good. -/
theorem IsGood.of_isOpen {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [Module R M] (hM : IsGood R p M) (V : Submodule R M)
    (hV : IsOpen (V : Set M)) : IsGood R p V := by
  have := hM.compact
  have := hM.t2
  obtain ⟨F, hF0, hFo, hFa, hFb, hFp⟩ := hM.exists_basis
  refine ⟨isCompact_iff_compactSpace.mp
    (AddSubgroup.isClosed_of_isOpen V.toAddSubgroup hV).isCompact, inferInstance,
    fun n ↦ (F n).comap V.subtype, by simp [hF0], fun n ↦ (hFo n).preimage continuous_subtype_val,
    fun m n h ↦ Submodule.comap_mono (hFa h), fun U hU ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨U', hU', hU'U⟩ := (mem_nhds_subtype _ _ _).mp hU
    obtain ⟨n, hn⟩ := hFb U' hU'
    exact ⟨n, fun x hx ↦ hU'U (hn hx)⟩
  · obtain ⟨m, hm⟩ := hFp n
    exact ⟨m, fun x ↦ by simpa using hm x⟩

omit [TopologicalSpace R] [IsTopologicalRing R] [ContinuousSMul R k] [Nontrivial k] in
/-- A finite discrete `p`-primary module is good. -/
theorem IsGood.of_finite [Finite k] (hk : ∃ n : ℕ, ∀ x : k, p ^ n • x = 0) : IsGood R p k := by
  refine ⟨inferInstance, inferInstance, fun n ↦ if n = 0 then ⊤ else ⊥, by simp,
    fun _ ↦ isOpen_discrete _, fun m n h ↦ ?_, fun U hU ↦ ⟨1, ?_⟩, fun n ↦ ?_⟩
  · by_cases hm : m = 0
    · simp [hm]
    · simp [hm, show n ≠ 0 by omega]
  · simpa using mem_of_mem_nhds hU
  · obtain ⟨m, hm⟩ := hk
    exact ⟨m, fun x ↦ by simp [hm]⟩

/-- The cohomology of `T₀, T₁` with coefficients in `k` has finitely many classes. -/
def FiniteClasses (T₀ : NatOp R X₀ X₁) (T₁ : NatOp R X₁ X₂) (k : Type) [AddCommGroup k]
    [TopologicalSpace k] [IsTopologicalAddGroup k] [Module R k] [ContinuousSMul R k] : Prop :=
  ∃ (a : ℕ) (c : Fin a → C(X₁, k)), ∀ x : C(X₁, k), T₁.app k x = 0 →
    ∃ j y, x = c j + T₀.app k y

/-- **Lifting a basis of the cohomology** (draft §5, Lemma 5.2, splitglobal.tex l.236–251). Let
the complex be exact at `X₂` with good coefficients and have finitely many classes at `X₁`
modulo `𝔪`. Then finitely many integral cocycles `eⱼ` on `X₁` make the enlarged complex exact at
`X₁` with all good coefficients. A cocycle modulo `𝔪` lifts to an integral cochain, whose
differential has values in `𝔪` and is the differential of a cochain with values in `𝔪`. -/
theorem exists_lift_classes {T₀ : NatOp R X₀ X₁} {T₁ : NatOp R X₁ X₂} {T₂ : NatOp R X₂ X₃}
    (h01 : IsComplex T₀ T₁) (h12 : IsComplex T₁ T₂) (hs : HasSimple R p k) (hR : IsGood R p R)
    (q : R →L[R] k) (hq : Function.Surjective q)
    (hex : ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
      [Module R M] [ContinuousSMul R M], IsGood R p M → ExactOn T₁ T₂ M)
    (hfin : FiniteClasses T₀ T₁ k) :
    ∃ (a : ℕ) (e : Fin a → C(X₁, R)), (∀ j, T₁.app R (e j) = 0) ∧
      ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
        [ContinuousSMul R M], IsGood R p M →
        ExactOn (T₀.outSum (NatOp.ofLin e)) T₁ M := by
  classical
  obtain ⟨a, c, hc⟩ := hfin
  let 𝔪 : Submodule R R := LinearMap.ker q.toLinearMap
  have h𝔪 : IsOpen (𝔪 : Set R) := (isOpen_discrete ({0} : Set k)).preimage q.continuous
  have hlift (j : Fin a) : ∃ e : C(X₁, R), T₁.app R e = 0 ∧
      (T₁.app k (c j) = 0 → post q e = c j) := by
    by_cases hj : T₁.app k (c j) = 0
    · obtain ⟨e₀, he₀⟩ := exists_post_eq q hq (c j)
      let ι : 𝔪 →L[R] R := ⟨𝔪.subtype, continuous_subtype_val⟩
      have hι : Function.Injective ι := Subtype.val_injective
      obtain ⟨x, hx⟩ := exists_post_eq_of_mem_range ι IsInducing.subtypeVal (T₁.app R e₀)
        fun s ↦ by
          have h : post q (T₁.app R e₀) = 0 := by rw [← T₁.app_post, he₀, hj]
          exact ⟨⟨_, DFunLike.congr_fun h s⟩, rfl⟩
      obtain ⟨y, hy⟩ := hex 𝔪 (hR.of_isOpen 𝔪 h𝔪) x (post_injective ι hι (by
        rw [← T₂.app_post, hx, h12]; ext; simp))
      refine ⟨e₀ - post ι y, by rw [map_sub, T₁.app_post, hy, hx, sub_self], fun _ ↦ ?_⟩
      ext s
      have h1 := DFunLike.congr_fun he₀ s
      have h2 : q (y s).1 = 0 := (y s).2
      simp only [post_apply] at h1
      simp only [post_apply, ContinuousMap.sub_apply, map_sub, h1]
      exact (congrArg _ h2).trans (sub_zero _)
    · exact ⟨0, map_zero _, fun h ↦ absurd h hj⟩
  choose e he he' using hlift
  have h01' : IsComplex (T₀.outSum (NatOp.ofLin e)) T₁ := by
    intro M _ _ _ _ _ c
    rw [NatOp.outSum_app, map_add, h01, NatOp.ofLin_app, NatOp.app_lin, zero_add]
    simp only [he]
    exact zero_lin _
  have hk : ExactOn (T₀.outSum (NatOp.ofLin e)) T₁ k := by
    intro x hx
    obtain ⟨j, y, rfl⟩ := hc x hx
    have hj : T₁.app k (c j) = 0 := by rwa [map_add, h01, add_zero] at hx
    refine ⟨glue y (⟨Pi.single j (q 1), continuous_of_discreteTopology⟩ : C(Fin a, k)), ?_⟩
    rw [NatOp.outSum_app, fstPart_glue, sndPart_glue, add_comm]
    congr 1
    ext s
    have := DFunLike.congr_fun (he' j hj) s
    rw [post_apply] at this
    refine (lin_single e j (q 1) s).trans ?_
    rw [← map_smul, smul_eq_mul, mul_one, this]
  exact ⟨a, e, he, fun M _ _ _ _ _ hM ↦ ExactOn.of_isGood h01' hs hk M hM⟩

end Step

section Lattice

variable {X₀ X₁ Y : Type} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace Y]

/-- A lifting property with coefficients in `M`: every `x` killed by `T₁` has `F x` in the image
of `T₀`. Exactness is the case `F = id`. -/
def LiftOn (T₀ : NatOp R X₀ Y) (F : NatOp R X₁ Y) (T₁ : NatOp R X₁ X₂) (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M] : Prop :=
  ∀ x : C(X₁, M), T₁.app M x = 0 → ∃ y : C(X₀, M), T₀.app M y = F.app M x

omit [TopologicalSpace R] in
theorem post_comp {X M N P : Type} [TopologicalSpace X] [AddCommGroup M] [TopologicalSpace M]
    [Module R M] [AddCommGroup N] [TopologicalSpace N] [Module R N] [AddCommGroup P]
    [TopologicalSpace P] [Module R P] (f : M →L[R] N) (g : N →L[R] P) (c : C(X, M)) :
    post g (post f c) = post (g.comp f) c := rfl

/-- **Rationalization** (draft §5, Lemma 5.2, splitglobal.tex l.249–251): a lifting property
passes from a lattice `ι : M_ℤ → M_ℚ` to `M_ℚ` when the cochains live on compact spaces, since
continuous maps from a compact set have bounded image. Here `t` is multiplication by `p` and `t'`
its inverse. -/
theorem LiftOn.of_lattice [CompactSpace X₁] {T₀ : NatOp R X₀ Y} {F : NatOp R X₁ Y}
    {T₁ : NatOp R X₁ X₂} {MZ MQ : Type} [AddCommGroup MZ] [TopologicalSpace MZ]
    [IsTopologicalAddGroup MZ] [Module R MZ] [ContinuousSMul R MZ] [AddCommGroup MQ]
    [TopologicalSpace MQ] [IsTopologicalAddGroup MQ] [Module R MQ] [ContinuousSMul R MQ]
    (ι : MZ →L[R] MQ) (hι : IsOpenEmbedding ι) (t t' : MQ →L[R] MQ) (htt : t'.comp t = .id R MQ)
    (hti : ∀ z, t (ι z) ∈ Set.range ι) (hsp : ∀ y, ∃ a : ℕ, (t ^ a) y ∈ Set.range ι)
    (h : LiftOn T₀ F T₁ MZ) : LiftOn T₀ F T₁ MQ := by
  intro x hx
  have hmono (s : X₁) : Monotone fun a : ℕ ↦ (t ^ a) (x s) ∈ Set.range ι := by
    refine monotone_nat_of_le_succ fun a ha ↦ ?_
    obtain ⟨z, hz⟩ := ha
    obtain ⟨z', hz'⟩ := hti z
    exact ⟨z', by rw [hz', hz, pow_succ']; rfl⟩
  have hopen (a : ℕ) : IsOpen {s | (t ^ a) (x s) ∈ Set.range ι} :=
    hι.isOpen_range.preimage ((t ^ a).continuous.comp x.continuous)
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun a : ℕ ↦ {s | (t ^ a) (x s) ∈ Set.range ι})
    hopen (fun s _ ↦ Set.mem_iUnion.mpr (hsp (x s)))
  set a := S.sup id
  have hall (s : X₁) : (t ^ a) (x s) ∈ Set.range ι := by
    obtain ⟨b, hb, hbs⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ s))
    exact hmono s (Finset.le_sup (f := id) hb) hbs
  obtain ⟨x', hx'⟩ := exists_post_eq_of_mem_range ι hι.isInducing (post (t ^ a) x) hall
  have hx'0 : T₁.app MZ x' = 0 := post_injective ι hι.injective (by
    rw [← T₁.app_post, hx', T₁.app_post, hx]; ext; simp)
  obtain ⟨y', hy'⟩ := h x' hx'0
  have hpow : (t' ^ a).comp (t ^ a) = .id R MQ := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [pow_succ, pow_succ']
      change t' ^ a * t' * (t * t ^ a) = 1
      rw [mul_assoc, ← mul_assoc t', show t' * t = 1 from htt, one_mul]
      exact ih
  refine ⟨post ((t' ^ a).comp ι) y', ?_⟩
  rw [← post_comp, T₀.app_post, T₀.app_post, hy', ← F.app_post, ← F.app_post, hx', post_comp,
    hpow]
  rfl

/-- The identity operator. -/
def NatOp.id : NatOp R X₁ X₁ where
  app _ _ _ _ _ _ := AddMonoidHom.id _
  app_post _ _ := rfl

theorem liftOn_id_iff {T₀ : NatOp R X₀ X₁} {T₁ : NatOp R X₁ X₂} {M : Type} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M] :
    LiftOn T₀ NatOp.id T₁ M ↔ ExactOn T₀ T₁ M := Iff.rfl

end Lattice

end SectionConjecture.PartI.BoundedModel
