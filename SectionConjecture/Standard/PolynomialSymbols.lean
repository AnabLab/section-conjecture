import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Lifting through an ideal filtration with polynomial associated graded

For the uniform Iwasawa algebra in draft §5, Lemma 5.2. Apply the Hilbert basis
theorem to the ideal of leading forms of a left ideal. The homogeneous component of
any element of this ideal lifts in the indicated degree. Compactness and separation
then show that finitely many lifts generate the original left ideal.
-/

namespace SectionConjecture.Standard

open MvPolynomial
variable {A k : Type*} [Ring A] [Field k] [Algebra k A] {d : ℕ} (I : Ideal A) [I.IsTwoSided]

/-- The properties of a polynomial associated graded algebra needed for
lifting finite generation and detecting products. The inputs to a symbol
are elements of the filtered algebra, with their filtration bound. -/
structure PolynomialSymbols (k : Type*) [Field k] [Algebra k A] (I : Ideal A)
    [I.IsTwoSided] (d : ℕ) where
  symbol : ∀ n : ℕ, (I ^ n).restrictScalars k →ₗ[k] MvPolynomial (Fin d) k
  homogeneous : ∀ n a, (symbol n a).IsHomogeneous n
  onto : ∀ n (f : MvPolynomial (Fin d) k), f.IsHomogeneous n → ∃ a, symbol n a = f
  kernel : ∀ n a, symbol n a = 0 ↔ a.val ∈ I ^ (n + 1)
  product : ∀ m n a b, ∃ c, symbol (m + n) c = symbol m a * symbol n b ∧
    c.val = (a.val : A) * b.val

namespace PolynomialSymbols

variable {I} (s : PolynomialSymbols k I d)

private def forms (L : Ideal A) : Set (MvPolynomial (Fin d) k) :=
  {f | ∃ n : ℕ, ∃ a : (I ^ n).restrictScalars k, a.val ∈ L ∧ s.symbol n a = f}

private theorem lift_component (L : Ideal A) (n : ℕ)
    {f : MvPolynomial (Fin d) k} (hf : f ∈ Ideal.span (s.forms L)) :
    ∃ a : (I ^ n).restrictScalars k, a.val ∈ L ∧ s.symbol n a = homogeneousComponent n f := by
  let Q (g : MvPolynomial (Fin d) k) :=
    ∃ a : (I ^ n).restrictScalars k, a.val ∈ L ∧ s.symbol n a = homogeneousComponent n g
  have hadd {f g : MvPolynomial (Fin d) k} (hf : Q f) (hg : Q g) : Q (f + g) := by
    obtain ⟨a, ha, ea⟩ := hf
    obtain ⟨b, hb, eb⟩ := hg
    exact ⟨a + b, L.add_mem ha hb, by rw [map_add, ea, eb, map_add]⟩
  suffices ∀ g, Q (g * f) by simpa only [one_mul] using this 1
  change f ∈ Submodule.span (MvPolynomial (Fin d) k) (s.forms L) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, b, hb, rfl⟩ := hf
    intro g
    induction g using MvPolynomial.induction_on' with
    | monomial u c =>
      have hu := isHomogeneous_monomial (d := u) c rfl
      obtain ⟨a, ha⟩ := s.onto _ _ hu
      obtain ⟨z, hz, he⟩ := s.product _ _ a b
      rw [ha] at hz
      have hh := hu.mul (s.homogeneous m b)
      dsimp only [Q]
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hh)]
      split_ifs with h
      · subst n
        exact ⟨z, he.symm ▸ L.mul_mem_left _ hb, hz⟩
      · exact ⟨0, L.zero_mem, map_zero _⟩
    | add f g hf hg =>
      rw [add_mul]
      exact hadd hf hg
  | zero =>
    intro g
    rw [mul_zero]
    exact ⟨0, L.zero_mem, by rw [map_zero, map_zero]⟩
  | add f g _ _ hf hg =>
    intro a
    rw [mul_add]
    exact hadd (hf a) (hg a)
  | smul a f _ h =>
    intro g
    rw [smul_eq_mul, ← mul_assoc]
    exact h _

include s in
private theorem exists_finite_lifts (L : Ideal A) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → A), Ideal.span (Set.range v) ≤ L ∧
      Ideal.span (s.forms L) ≤ Ideal.span (s.forms (Ideal.span (Set.range v))) := by
  classical
  let : IsNoetherian (MvPolynomial (Fin d) k) (MvPolynomial (Fin d) k) :=
    MvPolynomial.isNoetherianRing_fin
  obtain ⟨t, ht, he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Fin d) k) (s.forms L)).mp
      (IsNoetherian.noetherian _)
  have he' : Ideal.span (s.forms L) = Ideal.span (↑t : Set (MvPolynomial (Fin d) k)) := he
  have ha (i : t) : ∃ n : ℕ, ∃ a : (I ^ n).restrictScalars k,
      a.val ∈ L ∧ s.symbol n a = i.val := ht i.property
  choose n a ha' ha'' using ha
  let e := Fintype.equivFin t
  let v (i : Fin (Fintype.card t)) := (a (e.symm i)).val
  refine ⟨_, inferInstance, v, Ideal.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ha' _
  · rw [he']
    refine Ideal.span_le.mpr fun f hf ↦ Ideal.subset_span ?_
    let i : t := ⟨f, hf⟩
    refine ⟨n i, a i, Ideal.subset_span ⟨e i, ?_⟩, ha'' i⟩
    exact congrArg (fun j ↦ (a j).val) (e.symm_apply_apply i)

private theorem improve (L : Ideal A) (M : Ideal A)
    (h : Ideal.span (s.forms L) ≤ Ideal.span (s.forms M))
    (n : ℕ) {y : A} (hy : y ∈ L) (hy' : y ∈ I ^ n) :
    ∃ z ∈ M, y - z ∈ I ^ (n + 1) := by
  let b : (I ^ n).restrictScalars k := ⟨y, hy'⟩
  have hb : s.symbol n b ∈ Ideal.span (s.forms L) := Ideal.subset_span ⟨n, b, hy, rfl⟩
  obtain ⟨a, ha, he⟩ := s.lift_component M n (h hb)
  rw [homogeneousComponent_eq_self (s.homogeneous n b)] at he
  exact ⟨a.val, ha, (s.kernel n (b - a)).mp (by rw [map_sub, he, sub_self])⟩

include s in
/-- In a compact Hausdorff ring with separated filtration by closed ideal powers,
a polynomial associated graded algebra implies left Noetherianity. -/
theorem isNoetherianRing [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    [CompactSpace A] (hcl : ∀ n : ℕ, IsClosed (↑(I ^ n) : Set A))
    (hsep : ∀ a : A, (∀ n : ℕ, a ∈ I ^ n) → a = 0)
    (hfg : ∀ (ι : Type) [Fintype ι] (v : ι → A), IsClosed (Ideal.span (Set.range v) : Set A)) :
    IsNoetherianRing A := by
  constructor
  intro L
  obtain ⟨ι, _, v, hle, hforms⟩ := s.exists_finite_lifts L
  let M := Ideal.span (Set.range v)
  have he : L = M := by
    refine le_antisymm ?_ hle
    intro x hx
    let T (n : ℕ) := (M : Set A) ∩ {a | x - a ∈ I ^ n}
    have hT (n : ℕ) : IsClosed (T n) :=
      (hfg ι v).inter ((hcl n).preimage (continuous_const.sub continuous_id))
    have hne (n : ℕ) : (T n).Nonempty := by
      induction n with
      | zero => exact ⟨0, M.zero_mem, by simp [Submodule.pow_zero]⟩
      | succ n ih =>
        obtain ⟨a, ha, ha'⟩ := ih
        obtain ⟨b, hb, hb'⟩ := s.improve L M hforms n (L.sub_mem hx (hle ha)) ha'
        exact ⟨a + b, M.add_mem ha hb, by simpa only [Set.mem_ofPred, sub_add_eq_sub_sub] using hb'⟩
    obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      (fun _ _ h ↦ ⟨h.1, Ideal.pow_le_pow_right (Nat.le_succ _) h.2⟩)
      hne (hT 0).isCompact hT
    have ha' := Set.mem_iInter.mp ha
    exact (sub_eq_zero.mp (hsep (x - a) fun n ↦ (ha' n).2)).symm ▸ (ha' 0).1
  rw [he]
  exact Submodule.fg_span (Set.finite_range _)

private theorem exists_last_step {P : ℕ → Prop} (h0 : P 0) (h : ¬ ∀ n : ℕ, P n) :
    ∃ n : ℕ, P n ∧ ¬ P (n + 1) := by
  by_contra! h'
  exact h (fun n ↦ Nat.rec h0 (fun m ↦ h' m) n)

include s in
/-- A nonzero leading form cannot be annihilated by another nonzero leading form. -/
theorem isDomain [Nontrivial A] (hsep : ∀ a : A, (∀ n : ℕ, a ∈ I ^ n) → a = 0) :
    IsDomain A := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial A).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x y he
  by_contra! h
  obtain ⟨m, hm, hm'⟩ := exists_last_step (P := fun n ↦ x ∈ I ^ n)
    (by simp [Submodule.pow_zero]) (mt (hsep x) h.1)
  obtain ⟨n, hn, hn'⟩ := exists_last_step (P := fun n ↦ y ∈ I ^ n)
    (by simp [Submodule.pow_zero]) (mt (hsep y) h.2)
  obtain ⟨c, hc, hxy⟩ := s.product m n ⟨x, hm⟩ ⟨y, hn⟩
  have hc' : c = 0 := Subtype.ext (hxy.trans he)
  rw [hc', map_zero] at hc
  exact mul_ne_zero (mt (s.kernel _ _).mp hm') (mt (s.kernel _ _).mp hn') hc.symm

end PolynomialSymbols

end SectionConjecture.Standard
