import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Joint eigenvalues of two commuting endomorphisms

Linear algebra for the homotheties of Lemma 8.1 (`lem:avoid`) and Proposition 11.1
(`eq:matrix`). The eigenvalues of `X` are enumerated once. Every `Y` commuting with `X`
then has a matching enumeration, and different `Y` need not commute with each other.
-/

namespace SectionConjecture.Standard

universe u

section Powers

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private theorem pow_apply_of_apply_eq_smul {f : Module.End k V} {c : k} {x : V}
    (h : f x = c • x) (n : ℕ) : (f ^ n) x = c ^ n • x := by
  induction n with
  | zero => simp only [pow_zero, Module.End.one_apply, one_smul]
  | succ n ih =>
    rw [pow_succ' f, Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ c]

private theorem pow_apply_mkQ {W : Submodule k V} {f : Module.End k V}
    {g : Module.End k (V ⧸ W)} (h : ∀ x, g (W.mkQ x) = W.mkQ (f x)) (n : ℕ) (x : V) :
    (g ^ n) (W.mkQ x) = W.mkQ ((f ^ n) x) := by
  induction n with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ' g, pow_succ' f, Module.End.mul_apply, Module.End.mul_apply, ih, h]

end Powers

/-- An enumeration of the image of a multiset lifts to an enumeration of the multiset. -/
theorem exists_enumeration_lift {ι α β : Type*} [Nonempty α] (g : α → β) (l : ι → β)
    (t : Finset ι) : ∀ s : Multiset α, t.val.map l = s.map g →
      ∃ p : ι → α, t.val.map p = s ∧ ∀ i ∈ t, g (p i) = l i := by
  classical
  induction t using Finset.cons_induction with
  | empty =>
    intro s hs
    have h0 : s.map g = 0 := hs.symm
    exact ⟨fun _ ↦ Classical.arbitrary α, (Multiset.map_eq_zero.mp h0).symm,
      fun i hi ↦ by simp at hi⟩
  | cons i t hi ih =>
    intro s hs
    change Multiset.map l (i ::ₘ t.val) = s.map g at hs
    rw [Multiset.map_cons] at hs
    obtain ⟨x, hx, hgx⟩ : ∃ x ∈ s, g x = l i :=
      Multiset.mem_map.mp (by rw [← hs]; exact Multiset.mem_cons_self _ _)
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons, hgx] at hs
    obtain ⟨p, hp, hpl⟩ := ih s' ((Multiset.cons_inj_right _).mp hs)
    have hne : ∀ j ∈ t, j ≠ i := fun j hj h ↦ hi (h ▸ hj)
    refine ⟨Function.update p i x, ?_, fun j hj ↦ ?_⟩
    · change Multiset.map (Function.update p i x) (i ::ₘ t.val) = x ::ₘ s'
      rw [Multiset.map_cons, Function.update_self]
      exact congrArg (Multiset.cons x) ((Multiset.map_congr rfl fun j hj ↦
        Function.update_of_ne (hne j hj) _ _).trans hp)
    · rcases Finset.mem_cons.mp hj with rfl | hj
      · rw [Function.update_self, hgx]
      · rw [Function.update_of_ne (hne j hj), hpl j hj]

section Charpoly

variable {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- A subspace on which `f` is the scalar `c` splits off a power of `T - c` from the
characteristic polynomial. The other factor comes from the quotient. -/
theorem charpoly_eq_mul_of_scalar (W : Submodule k V) (f : Module.End k V) (c : k)
    (hf : ∀ x ∈ W, f x = c • x) (g : Module.End k (V ⧸ W))
    (hg : ∀ x, g (W.mkQ x) = W.mkQ (f x)) :
    f.charpoly =
      (Polynomial.X - Polynomial.C c) ^ Module.finrank k W * g.charpoly := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, LinearMap.eval_charpoly, LinearMap.eval_charpoly]
  have huW : ∀ x ∈ W, (algebraMap k (Module.End k V) t - f) x = (t - c) • x := by
    intro x hx
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply, hf x hx, sub_smul]
  have hW : W ≤ W.comap (algebraMap k (Module.End k V) t - f) := by
    intro x hx
    change (algebraMap k (Module.End k V) t - f) x ∈ W
    rw [huW x hx]
    exact W.smul_mem _ hx
  have hq : W.mapQ W (algebraMap k (Module.End k V) t - f) hW =
      algebraMap k (Module.End k (V ⧸ W)) t - g := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := W.mkQ_surjective y
    change W.mkQ (t • x - f x) = t • W.mkQ x - g (W.mkQ x)
    rw [hg, map_sub, map_smul]
  have hr : (algebraMap k (Module.End k V) t - f).restrict hW =
      (t - c) • (LinearMap.id : W →ₗ[k] W) :=
    LinearMap.ext fun x ↦ Subtype.ext (huW x x.property)
  rw [LinearMap.det_eq_det_mul_det W _ hW, hq, hr, LinearMap.det_smul, LinearMap.det_id,
    mul_one]

end Charpoly

section AlgClosed

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Two commuting endomorphisms have a nonzero joint eigenspace. -/
theorem exists_joint_eigenspace {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] {X Y : Module.End k V} (h : Commute X Y) :
    ∃ W : Submodule k V, W ≠ ⊥ ∧ ∃ a b : k,
      (∀ x ∈ W, X x = a • x) ∧ ∀ x ∈ W, Y x = b • x := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue X
  let E := X.eigenspace a
  have hYE : E ≤ E.comap Y := by
    intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    change X (Y x) = a • Y x
    have hex : X x = a • x := Module.End.mem_eigenspace_iff.mp hx
    calc
      X (Y x) = Y (X x) := congrArg (fun f : Module.End k V ↦ f x) h.eq
      _ = a • Y x := by rw [hex, map_smul]
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr ha
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue (Y.restrict hYE)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Module.End.hasEigenvalue_iff.mp hb)
  let W := X.eigenspace a ⊓ Y.eigenspace b
  have hvY : (v : V) ∈ Y.eigenspace b := Module.End.mem_eigenspace_iff.mpr
    (congrArg (fun z : E ↦ (z : V)) (Module.End.mem_eigenspace_iff.mp hv))
  have hvW : (v : V) ∈ W := ⟨v.property, hvY⟩
  have hW : W ≠ ⊥ := by
    intro hW
    apply hv0
    apply Subtype.ext
    change (v : V) = 0
    simpa only [hW, Submodule.mem_bot] using hvW
  exact ⟨W, hW, a, b, fun x hx ↦ Module.End.mem_eigenspace_iff.mp hx.1,
    fun x hx ↦ Module.End.mem_eigenspace_iff.mp hx.2⟩

/-- One multiset of pairs of eigenvalues computes the characteristic polynomial of every
word `Y ^ i * X ^ j` in two commuting endomorphisms. -/
theorem exists_joint_eigenvalues (n : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V], Module.finrank k V = n →
    ∀ X Y : Module.End k V, Commute X Y → ∃ s : Multiset (k × k), ∀ i j : ℕ,
      (Y ^ i * X ^ j).charpoly =
        ((s.map fun p ↦ p.2 ^ i * p.1 ^ j).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hn X Y hXY
    rcases subsingleton_or_nontrivial V with hV | hV
    · refine ⟨0, fun i j ↦ ?_⟩
      rw [Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero]
      exact (LinearMap.charpoly_monic _).natDegree_eq_zero.mp
        ((LinearMap.charpoly_natDegree _).trans Module.finrank_zero_of_subsingleton)
    · obtain ⟨W, hW0, a, b, hX, hY⟩ := exists_joint_eigenspace hXY
      have hlt : Module.finrank k (V ⧸ W) < n := by
        have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
        have hpos : 0 < Module.finrank k W := Module.finrank_pos_iff.mpr this
        have hd := W.finrank_quotient_add_finrank
        omega
      have hXW : W ≤ W.comap X := by
        intro x hx
        change X x ∈ W
        rw [hX x hx]
        exact W.smul_mem _ hx
      have hYW : W ≤ W.comap Y := by
        intro x hx
        change Y x ∈ W
        rw [hY x hx]
        exact W.smul_mem _ hx
      have hqX : ∀ x, W.mapQ W X hXW (W.mkQ x) = W.mkQ (X x) := fun _ ↦ rfl
      have hqY : ∀ x, W.mapQ W Y hYW (W.mkQ x) = W.mkQ (Y x) := fun _ ↦ rfl
      have hcomm : Commute (W.mapQ W X hXW) (W.mapQ W Y hYW) := by
        change W.mapQ W X hXW * W.mapQ W Y hYW = W.mapQ W Y hYW * W.mapQ W X hXW
        refine LinearMap.ext fun z ↦ ?_
        obtain ⟨x, rfl⟩ := W.mkQ_surjective z
        rw [Module.End.mul_apply, Module.End.mul_apply, hqX, hqY, hqX, hqY]
        exact congrArg (fun e : Module.End k V ↦ W.mkQ (e x)) hXY.eq
      obtain ⟨s, hs⟩ := ih _ hlt (V ⧸ W) rfl _ _ hcomm
      refine ⟨Multiset.replicate (Module.finrank k W) (a, b) + s, fun i j ↦ ?_⟩
      have hscal : ∀ x ∈ W, (Y ^ i * X ^ j) x = (b ^ i * a ^ j) • x := by
        intro x hx
        rw [Module.End.mul_apply, pow_apply_of_apply_eq_smul (hX x hx), map_smul,
          pow_apply_of_apply_eq_smul (hY x hx), smul_smul, mul_comm (a ^ j) (b ^ i)]
      have hquot : ∀ x, (W.mapQ W Y hYW ^ i * W.mapQ W X hXW ^ j) (W.mkQ x) =
          W.mkQ ((Y ^ i * X ^ j) x) := by
        intro x
        rw [Module.End.mul_apply, Module.End.mul_apply, pow_apply_mkQ hqX,
          pow_apply_mkQ hqY]
      have h := charpoly_eq_mul_of_scalar W _ _ hscal _ hquot
      rw [hs i j] at h
      refine h.trans ?_
      simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate]

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The trace is the sum of the roots of the characteristic polynomial. -/
theorem trace_eq_sum_charpoly_roots (f : Module.End k V) :
    LinearMap.trace k V f = f.charpoly.roots.sum := by
  exact Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits f.charpoly)

/-- The eigenvalues of an endomorphism can be enumerated by `Fin (finrank k V)`. -/
theorem exists_eigenvalue_enumeration (X : Module.End k V) :
    ∃ l : Fin (Module.finrank k V) → k,
      X.charpoly.roots = (Finset.univ : Finset (Fin (Module.finrank k V))).val.map l := by
  have hcard : Multiset.card X.charpoly.roots = Module.finrank k V := by
    rw [← (IsAlgClosed.splits X.charpoly).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree]
  obtain ⟨l, hl, -⟩ := exists_enumeration_lift (fun _ : k ↦ ())
    (fun _ : Fin (Module.finrank k V) ↦ ()) Finset.univ X.charpoly.roots (by
      rw [Multiset.map_const', Multiset.map_const', hcard, Finset.card_val,
        Finset.card_fin])
  exact ⟨l, hl.symm⟩

/-- Fix an enumeration `l` of the eigenvalues of `X`. Every `Y` commuting with `X` has a
matching enumeration of its eigenvalues that computes the spectrum of every word. -/
theorem exists_matching_eigenvalues {ι : Type*} [Fintype ι] {X Y : Module.End k V}
    (h : Commute X Y) (l : ι → k)
    (hl : X.charpoly.roots = (Finset.univ : Finset ι).val.map l) :
    ∃ μ : ι → k, ∀ i j : ℕ, (Y ^ i * X ^ j).charpoly.roots =
      (Finset.univ : Finset ι).val.map fun q ↦ μ q ^ i * l q ^ j := by
  obtain ⟨s, hs⟩ := exists_joint_eigenvalues _ V rfl X Y h
  have hroots (i j : ℕ) :
      (Y ^ i * X ^ j).charpoly.roots = s.map fun p ↦ p.2 ^ i * p.1 ^ j := by
    rw [hs i j, Polynomial.roots_multiset_prod_X_sub_C]
  have hX : X.charpoly.roots = s.map Prod.fst := by
    simpa only [pow_zero, pow_one, one_mul] using hroots 0 1
  obtain ⟨p, hp, hpl⟩ :=
    exists_enumeration_lift Prod.fst l Finset.univ s (hl.symm.trans hX)
  refine ⟨fun q ↦ (p q).2, fun i j ↦ ?_⟩
  rw [hroots, ← hp, Multiset.map_map]
  refine Multiset.map_congr rfl fun q _ ↦ ?_
  change (p q).2 ^ i * (p q).1 ^ j = (p q).2 ^ i * l q ^ j
  rw [hpl q (Finset.mem_univ q)]

/-- The trace form used for the homotheties of Lemma 8.1 (`lem:avoid`) and
Proposition 11.1 (`eq:matrix`). The enumeration `l` does not depend on `Y`. -/
theorem exists_eigenvalues_trace_mul_pow {ι : Type*} [Fintype ι] {X Y : Module.End k V}
    (h : Commute X Y) (l : ι → k)
    (hl : X.charpoly.roots = (Finset.univ : Finset ι).val.map l) :
    ∃ μ : ι → k, Y.charpoly.roots = (Finset.univ : Finset ι).val.map μ ∧
      LinearMap.trace k V Y = ∑ i, μ i ∧
      ∀ n : ℕ, LinearMap.trace k V (Y * X ^ n) = ∑ i, μ i * l i ^ n := by
  obtain ⟨μ, hμ⟩ := exists_matching_eigenvalues h l hl
  have htr (i j : ℕ) : LinearMap.trace k V (Y ^ i * X ^ j) =
      ∑ q, μ q ^ i * l q ^ j :=
    (trace_eq_sum_charpoly_roots _).trans (congrArg Multiset.sum (hμ i j))
  refine ⟨μ, ?_, ?_, fun n ↦ ?_⟩
  · simpa only [pow_zero, pow_one, mul_one] using hμ 1 0
  · simpa only [pow_zero, pow_one, mul_one] using htr 1 0
  · simpa only [pow_one] using htr 1 n

end AlgClosed

section BaseChange

variable {K k V : Type*} [Field K] [Field k] [Algebra K k] [IsAlgClosed k]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over an algebraically closed extension, the roots of the characteristic polynomial
are indexed by the dimension of the original vector space. -/
theorem exists_eigenvalue_enumeration_baseChange (X : Module.End K V) :
    ∃ l : Fin (Module.finrank K V) → k,
      (X.charpoly.map (algebraMap K k)).roots =
        (Finset.univ : Finset (Fin (Module.finrank K V))).val.map l := by
  let P := X.charpoly.map (algebraMap K k)
  have hcard : Multiset.card P.roots = Module.finrank K V := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    dsimp [P]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K k).injective,
      LinearMap.charpoly_natDegree]
  obtain ⟨l, hl, -⟩ := exists_enumeration_lift (fun _ : k ↦ ())
    (fun _ : Fin (Module.finrank K V) ↦ ()) Finset.univ P.roots (by
      rw [Multiset.map_const', Multiset.map_const', hcard, Finset.card_val, Finset.card_fin])
  exact ⟨l, hl.symm⟩

/-- After extending scalars to an algebraically closed field, the joint eigenvalues
compute the images of the original traces. -/
theorem exists_eigenvalues_trace_mul_pow_baseChange {ι : Type*} [Fintype ι]
    {X Y : Module.End K V} (h : Commute X Y) (l : ι → k)
    (hl : (X.charpoly.map (algebraMap K k)).roots = (Finset.univ : Finset ι).val.map l) :
    ∃ μ : ι → k,
      (Y.charpoly.map (algebraMap K k)).roots = (Finset.univ : Finset ι).val.map μ ∧
      algebraMap K k (LinearMap.trace K V Y) = ∑ i, μ i ∧
      ∀ n : ℕ, algebraMap K k (LinearMap.trace K V (Y * X ^ n)) =
        ∑ i, μ i * l i ^ n := by
  let e := Module.End.baseChangeHom K k V
  have hchar (f : Module.End K V) : (e f).charpoly = f.charpoly.map (algebraMap K k) :=
    LinearMap.charpoly_baseChange f k
  have htrace (f : Module.End K V) :
      LinearMap.trace k _ (e f) = algebraMap K k (LinearMap.trace K V f) :=
    LinearMap.trace_baseChange f k
  obtain ⟨μ, hμ, ht, hpow⟩ := exists_eigenvalues_trace_mul_pow (h.map e) l
    ((congrArg Polynomial.roots (hchar X)).trans hl)
  refine ⟨μ, (congrArg Polynomial.roots (hchar Y).symm).trans hμ,
    (htrace Y).symm.trans ht, fun n ↦ ?_⟩
  rw [← htrace, map_mul, map_pow]
  exact hpow n

end BaseChange

end SectionConjecture.Standard
