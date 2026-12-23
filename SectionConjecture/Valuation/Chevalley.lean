import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Chevalley's extension theorem

Let `K` be a field, `Ω` an algebraically closed field, `R ⊆ K` a subring and `φ : R →+* Ω`.
Then there is a valuation subring `W ⊇ R` of `K` and an extension `ψ : W →+* Ω` of `φ` whose
kernel is the maximal ideal of `W` (Atiyah–Macdonald, Thm. 5.21).

The proof follows Atiyah–Macdonald: Zorn's lemma gives a maximal pair `(B, g)` of an
`R`-subalgebra `B ⊆ K` and an `R`-algebra map `g : B → Ω`. Maximality forces `B` to be local with
maximal ideal `ker g` (extend `g` to the localization at `ker g`), and then a valuation ring
(extend `g` to `B[x]` through a maximal ideal over `ker g`, using Zariski's lemma and
`IsAlgClosed.lift`).
-/

namespace SectionConjecture

open IsLocalRing

namespace Chevalley

variable {K Ω : Type*} [Field K] [Field Ω]

/-- Extending a map `g : B →+* Ω`, killing the maximal ideal of the local ring `B`, to `B[x]`
through a maximal ideal `M` of `B[x]` over the maximal ideal of `B`. -/
lemma exists_extend_adjoin [IsAlgClosed Ω] (B : Subring K) [IsLocalRing B] (g : B →+* Ω)
    (hg : ∀ b ∈ maximalIdeal B, g b = 0) (x : K) (M : Ideal (Algebra.adjoin B {x}))
    [M.IsMaximal] (hM : maximalIdeal B ≤ M.comap (algebraMap B (Algebra.adjoin B {x}))) :
    ∃ g' : Algebra.adjoin B {x} →+* Ω, ∀ b : B, g' (algebraMap B _ b) = g b := by
  have hc : maximalIdeal B = M.comap (algebraMap B (Algebra.adjoin B {x})) :=
    (maximalIdeal.isMaximal B).eq_of_le (Ideal.comap_ne_top _ (Ideal.IsMaximal.ne_top ‹_›)) hM
  have : (M.comap (algebraMap B (Algebra.adjoin B {x}))).IsMaximal :=
    hc ▸ maximalIdeal.isMaximal B
  let k := B ⧸ M.comap (algebraMap B (Algebra.adjoin B {x}))
  let : Field k := Ideal.Quotient.field _
  let : Field (Algebra.adjoin B {x} ⧸ M) := Ideal.Quotient.field _
  let gk : k →+* Ω := Ideal.Quotient.lift _ g (fun b hb ↦ hg b (hc ▸ hb))
  let : Algebra k Ω := gk.toAlgebra
  have : Algebra.FiniteType B (Algebra.adjoin B {x}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton x)
  have : Algebra.FiniteType B (Algebra.adjoin B {x} ⧸ M) :=
    .of_surjective (Ideal.Quotient.mkₐ B M) (Ideal.Quotient.mkₐ_surjective B M)
  have : Algebra.FiniteType k (Algebra.adjoin B {x} ⧸ M) :=
    .of_restrictScalars_finiteType B _ _
  have := finite_of_finite_type_of_isJacobsonRing k (Algebra.adjoin B {x} ⧸ M)
  have : Algebra.IsIntegral k (Algebra.adjoin B {x} ⧸ M) := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic k (Algebra.adjoin B {x} ⧸ M) := Algebra.IsIntegral.isAlgebraic
  let l := IsAlgClosed.lift (R := k) (S := Algebra.adjoin B {x} ⧸ M) (M := Ω)
  refine ⟨l.toRingHom.comp (Ideal.Quotient.mk M), fun b ↦ ?_⟩
  change l (algebraMap k (Algebra.adjoin B {x} ⧸ M) (Ideal.Quotient.mk _ b)) = g b
  rw [l.commutes]
  rfl

variable {R : Subring K} [Algebra R Ω]

/-- The extension order on pairs `(A, f)` of an `R`-subalgebra `A ⊆ K` and `f : A →ₐ[R] Ω`. -/
def Extends (a b : Σ A : Subalgebra R K, A →ₐ[R] Ω) : Prop :=
  ∃ h : a.1 ≤ b.1, ∀ x : a.1, b.2 (Subalgebra.inclusion h x) = a.2 x

/-- The extension order is transitive. -/
lemma extends_trans {a b c : Σ A : Subalgebra R K, A →ₐ[R] Ω} (hab : Extends a b)
    (hbc : Extends b c) : Extends a c :=
  ⟨hab.1.trans hbc.1, fun x ↦ (hbc.2 (Subalgebra.inclusion hab.1 x)).trans (hab.2 x)⟩

/-- Every nonempty chain of pairs has an upper bound: the union with the glued map. -/
lemma exists_extends_of_isChain (c : Set (Σ A : Subalgebra R K, A →ₐ[R] Ω))
    (hc : IsChain Extends c) (hne : c.Nonempty) :
    ∃ ub, ∀ a ∈ c, Extends a ub := by
  have : Nonempty c := hne.to_subtype
  have key : ∀ (i j : c) (hij : i.1.1 ≤ j.1.1) (x : i.1.1),
      j.1.2 (Subalgebra.inclusion hij x) = i.1.2 x := by
    intro i j hij x
    rcases eq_or_ne i j with rfl | hne
    · rfl
    rcases hc i.2 j.2 (fun h ↦ hne (Subtype.ext h)) with h | h
    · exact h.2 x
    · exact (h.2 ⟨x, hij x.2⟩).symm
  have dir : Directed (· ≤ ·) (fun i : c ↦ i.1.1) := by
    intro i j
    rcases eq_or_ne i j with rfl | hne
    · exact ⟨i, le_rfl, le_rfl⟩
    rcases hc i.2 j.2 (fun h ↦ hne (Subtype.ext h)) with h | h
    · exact ⟨j, h.1, le_rfl⟩
    · exact ⟨i, le_rfl, h.1⟩
  have hf : ∀ (i j : c) (h : i.1.1 ≤ j.1.1), i.1.2 = j.1.2.comp (Subalgebra.inclusion h) :=
    fun i j h ↦ AlgHom.ext fun x ↦ (key i j h x).symm
  refine ⟨⟨⨆ i : c, i.1.1, Subalgebra.iSupLift _ dir (fun i ↦ i.1.2) hf _ le_rfl⟩,
    fun a ha ↦ ?_⟩
  refine ⟨le_iSup (fun i : c ↦ i.1.1) ⟨a, ha⟩, fun x ↦ ?_⟩
  exact Subalgebra.iSupLift_inclusion _ (dir := dir) (hf := hf) (i := ⟨a, ha⟩) x _

/-- A maximal pair `m` admits no proper extension, even to a subring containing it. -/
lemma le_of_isMax {m : Σ A : Subalgebra R K, A →ₐ[R] Ω} (hm : ∀ a, Extends m a → Extends a m)
    {T : Subring K} (hT : m.1.toSubring ≤ T) (g : T →+* Ω)
    (hg : ∀ x : m.1, g ⟨x, hT x.2⟩ = m.2 x) : T ≤ m.1.toSubring := by
  let A : Subalgebra R K := { T with algebraMap_mem' := fun r ↦ hT (m.1.algebraMap_mem r) }
  let f : A →ₐ[R] Ω :=
    { g with commutes' := fun r ↦ (hg (algebraMap R m.1 r)).trans (m.2.commutes r) }
  exact (hm ⟨A, f⟩ ⟨hT, hg⟩).1

/-- In a maximal pair `(B, g)`, every `b ∈ B` with `g b ≠ 0` is invertible in `B`:
`g` extends to the localization of `B` at `ker g`. -/
lemma inv_mem_of_isMax {m : Σ A : Subalgebra R K, A →ₐ[R] Ω}
    (hm : ∀ a, Extends m a → Extends a m) (b : m.1) (hb : m.2 b ≠ 0) : (b : K)⁻¹ ∈ m.1 := by
  let g : m.1.toSubring →+* Ω := m.2.toRingHom
  let P := RingHom.ker g
  have : P.IsPrime := RingHom.ker_isPrime g
  let L := (LocalSubring.ofPrime m.1.toSubring P).toSubring
  have hu : ∀ y : P.primeCompl, IsUnit (g y) := fun y ↦ isUnit_iff_ne_zero.mpr y.2
  let g' : L →+* Ω := IsLocalization.lift (M := P.primeCompl) (S := L) hu
  have hL := le_of_isMax hm (LocalSubring.le_ofPrime m.1.toSubring P) g'
    (fun x ↦ IsLocalization.lift_eq (M := P.primeCompl) (S := L) hu x)
  have hbP : (b : m.1.toSubring) ∈ P.primeCompl := hb
  have hbu := IsLocalization.map_units L (⟨b, hbP⟩ : P.primeCompl)
  have hb0 : (b : K) ≠ 0 := fun h ↦ hb (by rw [show b = 0 from Subtype.ext h, map_zero])
  have e : ((hbu.unit⁻¹ : Lˣ) : L) * algebraMap m.1.toSubring L b = 1 := hbu.unit.inv_mul
  have e' : (((hbu.unit⁻¹ : Lˣ) : L) : K) * b = 1 := congrArg Subtype.val e
  rw [← eq_inv_of_mul_eq_one_left e']
  exact hL (hbu.unit⁻¹ : Lˣ).1.2

/-- In a maximal pair `(B, g)`, the units of `B` are the elements not killed by `g`. -/
lemma isUnit_iff_of_isMax {m : Σ A : Subalgebra R K, A →ₐ[R] Ω}
    (hm : ∀ a, Extends m a → Extends a m) (b : m.1) : IsUnit b ↔ m.2 b ≠ 0 := by
  refine ⟨fun h ↦ (h.map m.2).ne_zero, fun hb ↦ ?_⟩
  have hb0 : (b : K) ≠ 0 := fun h ↦ hb (by rw [show b = 0 from Subtype.ext h, map_zero])
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨_, inv_mem_of_isMax hm b hb⟩, Subtype.ext (mul_inv_cancel₀ hb0)⟩

/-- In a maximal pair `(B, g)`, the ring `B` is local (with maximal ideal `ker g`). -/
lemma isLocalRing_of_isMax {m : Σ A : Subalgebra R K, A →ₐ[R] Ω}
    (hm : ∀ a, Extends m a → Extends a m) : IsLocalRing m.1.toSubring := by
  refine .of_nonunits_add fun a b ha hb ↦ ?_
  have ha' : m.2 a = 0 := not_not.mp fun h ↦ ha ((isUnit_iff_of_isMax hm a).mpr h)
  have hb' : m.2 b = 0 := not_not.mp fun h ↦ hb ((isUnit_iff_of_isMax hm b).mpr h)
  exact fun h ↦ (isUnit_iff_of_isMax hm (a + b)).mp h (by rw [map_add, ha', hb', add_zero])

/-- In a maximal pair `(B, g)`, the subring `B` is a valuation ring: if `x ∉ B` then `g` cannot
be extended to `B[x]`, so `x⁻¹` is integral over `B`, and `g` extends to `B[x⁻¹]` by lying over. -/
lemma mem_or_inv_mem_of_isMax [IsAlgClosed Ω] {m : Σ A : Subalgebra R K, A →ₐ[R] Ω}
    (hm : ∀ a, Extends m a → Extends a m) (x : K) : x ∈ m.1 ∨ x⁻¹ ∈ m.1 := by
  have := isLocalRing_of_isMax hm
  let B := m.1.toSubring
  have hg : ∀ b ∈ maximalIdeal B, m.2 b = 0 := fun b hb ↦
    not_not.mp fun h ↦ hb ((isUnit_iff_of_isMax hm b).mpr h)
  have key : ∀ y : K, ∀ M : Ideal (Algebra.adjoin B {y}), M.IsMaximal →
      maximalIdeal B ≤ M.comap (algebraMap B (Algebra.adjoin B {y})) → y ∈ B := by
    intro y M hM hle
    obtain ⟨g', hg'⟩ := exists_extend_adjoin B m.2.toRingHom hg y M hle
    have hBT : B ≤ (Algebra.adjoin B {y}).toSubring :=
      fun b hb ↦ Subalgebra.algebraMap_mem _ (⟨b, hb⟩ : B)
    exact le_of_isMax hm (T := (Algebra.adjoin B {y}).toSubring) hBT g' hg'
      (Algebra.self_mem_adjoin_singleton B y)
  have hint : ∀ y : K, IsIntegral B y → y ∈ B := by
    intro y hy
    have : Algebra.IsIntegral B (Algebra.adjoin B {y}) := Algebra.IsIntegral.adjoin (by simpa)
    obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
      (S := Algebra.adjoin B {y}) (maximalIdeal B) (le_maximalIdeal (by simp))
    exact key y Q hQ e.ge
  refine or_iff_not_imp_left.mpr fun hx ↦ hint _ ?_
  have hx0 : x ≠ 0 := fun e ↦ hx (e ▸ zero_mem _)
  let := invertibleOfNonzero hx0
  have hmap : (maximalIdeal B).map (algebraMap B (Algebra.adjoin B {x})) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    exact hx (key x M hM (Ideal.map_le_iff_le_comap.mp hle))
  have ⟨p, hp, hpx⟩ :=
    Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top x _
    (maximalIdeal.isMaximal B).ne_top (top_unique <| hmap.ge.trans le_sup_left)
  have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
  exact ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], by simpa using .inr hpx⟩

end Chevalley

open Chevalley in
/-- Chevalley's extension theorem (Atiyah–Macdonald, Thm 5.21; Stacks 00IA-style). -/
theorem ValuationSubring.exists_extend {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω]
    (R : Subring K) (φ : R →+* Ω) :
    ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ : W →+* Ω),
      (∀ x : R, ψ ⟨x, h x.2⟩ = φ x) ∧ ∀ x : W, ψ x ≠ 0 → IsUnit x := by
  let := φ.toAlgebra
  have : Nonempty (Σ A : Subalgebra R K, A →ₐ[R] Ω) :=
    ⟨⟨⊥, (Algebra.ofId R Ω).comp
      (Algebra.botEquivOfInjective (R := R) (A := K) Subtype.val_injective).toAlgHom⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded (r := Extends (R := R) (Ω := Ω))
    (fun c hc hne ↦ exists_extends_of_isChain c hc hne) extends_trans
  let W : ValuationSubring K := { m.1.toSubring with mem_or_inv_mem' := mem_or_inv_mem_of_isMax hm }
  refine ⟨W, fun x hx ↦ m.1.algebraMap_mem (⟨x, hx⟩ : R), m.2.toRingHom, fun x ↦ m.2.commutes x,
    fun x hx ↦ ?_⟩
  have hx0 : (x : K) ≠ 0 := fun h ↦ hx (by rw [show x = 0 from Subtype.ext h, map_zero])
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨_, inv_mem_of_isMax hm x hx⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

end SectionConjecture
