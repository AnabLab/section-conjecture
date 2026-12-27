import SectionConjecture.Phase2.MinimalProducts.Small

/-!
# Admissible products in homogeneous coordinates

The admissible products of §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`05-minimal.tex`, lines 97–126), described by the homogeneous prime ideals of their cones. A factor
`p i l` contains the ideal `p₀ l` of the parent and vanishes at the marked point `y i l`. Its ideal
is stable under the automorphisms of `k` over `K i`, the fields `K i` contain `K₀` and have bounded
degree, the factors are cut out by forms of bounded degree, and the points of height `O(H i l)`
are dense in them.

A choice with the largest sum of codimensions among all choices on all subsequences satisfies the
cut exclusion `prop:minimal-products` (1), if a violating hypersurface gives an admissible choice
of larger codimension on a subsequence (`exists_avoidsCuts_of_descent`).
-/

open MvPolynomial Filter OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

variable {k σ : Type} [Field k] [Fintype σ] [CharZero k] {t : ℕ}

/-- The ideal `p` is stable under the automorphisms of `k` over `K`. -/
def IsStable (K : IntermediateField ℚ k) (p : Ideal (MvPolynomial σ k)) : Prop :=
  ∀ τ : k ≃ₐ[K] k, ∀ P ∈ p, map (τ : k →+* k) P ∈ p

/-- **Admissible products** in homogeneous coordinates (`05-minimal.tex`, lines 104–115). -/
structure Admissible (y : ℕ → Fin t → σ → k) (H : ℕ → Fin t → ℝ) (K₀ : IntermediateField ℚ k)
    (p₀ : Fin t → Ideal (MvPolynomial σ k)) where
  /-- The ideals of the cones over the factors. -/
  p : ℕ → Fin t → Ideal (MvPolynomial σ k)
  prime : ∀ i l, (p i l).IsPrime
  hom : ∀ i l, IsHom (p i l)
  le : ∀ i l, p₀ l ≤ p i l
  mem : ∀ i l, y i l ∈ zeroLocus k (p i l)
  /-- The fields of definition. -/
  K : ℕ → IntermediateField ℚ k
  base_le : ∀ i, K₀ ≤ K i
  finite : ∀ i, FiniteDimensional ℚ (K i)
  bounded : ∃ B : ℕ, ∀ i, Module.finrank ℚ (K i) ≤ B
  stable : ∀ i l, IsStable (K i) (p i l)
  cutBy : ∃ D : ℕ, ∀ i l, CutBy D (p i l)
  small : ∃ C : ℝ, ∀ i l, Small (p i l) (C * H i l)

namespace Admissible

variable {y : ℕ → Fin t → σ → k} {H : ℕ → Fin t → ℝ} {K₀ : IntermediateField ℚ k}
  {p₀ : Fin t → Ideal (MvPolynomial σ k)}

/-- Restriction to a subsequence. -/
def comp (A : Admissible y H K₀ p₀) (v : ℕ → ℕ) : Admissible (y ∘ v) (H ∘ v) K₀ p₀ where
  p := A.p ∘ v
  prime i := A.prime (v i)
  hom i := A.hom (v i)
  le i := A.le (v i)
  mem i := A.mem (v i)
  K := A.K ∘ v
  base_le i := A.base_le (v i)
  finite i := A.finite (v i)
  bounded := A.bounded.imp fun _ h i => h (v i)
  stable i := A.stable (v i)
  cutBy := A.cutBy.imp fun _ h i => h (v i)
  small := A.small.imp fun _ h i => h (v i)

/-- The cut exclusion, `prop:minimal-products` (1) (`05-minimal.tex`, lines 136–140): a form of
bounded degree over an extension of `K i` of bounded degree which vanishes at a marked point lies
in the ideal of its factor. -/
def AvoidsCuts (A : Admissible y H K₀ p₀) : Prop :=
  ∀ D B : ℕ, ∀ᶠ i in atTop, ∀ (l : Fin t) (L : IntermediateField (A.K i) k),
    FiniteDimensional (A.K i) L → Module.finrank (A.K i) L ≤ B →
    ∀ e ≤ D, ∀ P : MvPolynomial σ k, P.IsHomogeneous e →
      (∃ Q : MvPolynomial σ L, map L.val.toRingHom Q = P) → eval (y i l) P = 0 → P ∈ A.p i l

omit [Fintype σ] in
theorem AvoidsCuts.comp {A : Admissible y H K₀ p₀} (h : A.AvoidsCuts) {v : ℕ → ℕ}
    (hv : StrictMono v) : (A.comp v).AvoidsCuts :=
  fun D B => hv.tendsto_atTop.eventually (h D B)

/-- The sum of the heights of the factors with index `i`. -/
noncomputable def heightSum (A : Admissible y H K₀ p₀) (i : ℕ) : ℕ :=
  ∑ l, (A.p i l).height.toNat

omit [CharZero k] in
theorem height_toNat_le [IsAlgClosed k] (p : Ideal (MvPolynomial σ k)) [p.IsPrime] :
    p.height.toNat ≤ Fintype.card σ := by
  obtain ⟨r, hr⟩ := exists_height_add p
  have h1 : p.height ≠ ⊤ := fun h => by simp [h] at hr
  have h2 : p.height = (p.height.toNat : ℕ∞) := (ENat.natCast_toNat h1).symm
  rw [h2] at hr
  have : (p.height.toNat + r : ℕ) = Fintype.card σ := by exact_mod_cast hr
  omega

omit [CharZero k] in
theorem height_toNat_lt [IsAlgClosed k] {p q : Ideal (MvPolynomial σ k)} [q.IsPrime]
    (h : p.height < q.height) : p.height.toNat < q.height.toNat := by
  obtain ⟨r, hr⟩ := exists_height_add q
  have h1 : q.height ≠ ⊤ := fun h => by simp [h] at hr
  have h2 : p.height ≠ ⊤ := ne_top_of_lt h
  rw [← ENat.natCast_toNat h1, ← ENat.natCast_toNat h2] at h
  exact_mod_cast h

omit [CharZero k] in
theorem height_toNat_mono [IsAlgClosed k] {p q : Ideal (MvPolynomial σ k)} [q.IsPrime]
    (h : p.height ≤ q.height) : p.height.toNat ≤ q.height.toNat := by
  obtain ⟨r, hr⟩ := exists_height_add q
  have h1 : q.height ≠ ⊤ := fun h => by simp [h] at hr
  exact ENat.toNat_le_toNat h h1

end Admissible

open Admissible

variable [IsAlgClosed k]

/-- **The minimal choice** (`05-minimal.tex`, lines 117–126 and 156–203). Among the admissible
choices on all subsequences, take one whose factors have the largest sum of codimensions. It
satisfies the cut exclusion, provided that a choice violating it gives an admissible choice of
larger codimension on a subsequence. -/
theorem exists_avoidsCuts_of_descent (y : ℕ → Fin t → σ → k) (H : ℕ → Fin t → ℝ)
    (K₀ : IntermediateField ℚ k) (p₀ : Fin t → Ideal (MvPolynomial σ k))
    (A₀ : Admissible y H K₀ p₀)
    (hdesc : ∀ u : ℕ → ℕ, StrictMono u → ∀ A : Admissible (y ∘ u) (H ∘ u) K₀ p₀,
      ¬ A.AvoidsCuts → ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ A' : Admissible (y ∘ u ∘ v) (H ∘ u ∘ v) K₀ p₀,
        (∀ i l, (A.p (v i) l).height ≤ (A'.p i l).height) ∧
          ∃ l, ∀ i, (A.p (v i) l).height < (A'.p i l).height) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ A : Admissible (y ∘ u) (H ∘ u) K₀ p₀, A.AvoidsCuts := by
  classical
  let S : Set ℕ := {m | ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ A : Admissible (y ∘ u) (H ∘ u) K₀ p₀,
    ∀ i, m ≤ A.heightSum i}
  have hbdd : BddAbove S := by
    refine ⟨t * Fintype.card σ, ?_⟩
    rintro m ⟨u, -, A, hA⟩
    refine (hA 0).trans ?_
    have h1 : A.heightSum 0 ≤ ∑ _l : Fin t, Fintype.card σ :=
      Finset.sum_le_sum fun l _ => have := A.prime 0 l; height_toNat_le _
    simpa using h1
  have hne : S.Nonempty := ⟨0, id, strictMono_id, A₀, fun _ => Nat.zero_le _⟩
  obtain ⟨u, hu, A, hA⟩ := Nat.sSup_mem hne hbdd
  refine ⟨u, hu, A, ?_⟩
  by_contra hcut
  obtain ⟨v, hv, A', hle, l, hlt⟩ := hdesc u hu A hcut
  have hmem : sSup S + 1 ∈ S := by
    refine ⟨u ∘ v, hu.comp hv, A', fun i => ?_⟩
    refine (Nat.succ_le_of_lt ((hA (v i)).trans_lt ?_))
    refine Finset.sum_lt_sum (fun l' _ => ?_) ⟨l, Finset.mem_univ _, ?_⟩
    · have := A'.prime i l'
      exact height_toNat_mono (hle i l')
    · have := A'.prime i l
      exact height_toNat_lt (hlt i)
  exact absurd (le_csSup hbdd hmem) (by omega)

/-- After a further extraction the heights of the factors do not depend on the index. -/
theorem exists_height_const {y : ℕ → Fin t → σ → k} {H : ℕ → Fin t → ℝ}
    {K₀ : IntermediateField ℚ k} {p₀ : Fin t → Ideal (MvPolynomial σ k)}
    (A : Admissible y H K₀ p₀) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ c : Fin t → ℕ, ∀ i l, (A.p (v i) l).height = c l := by
  classical
  let f : ℕ → Fin t → Fin (Fintype.card σ + 1) := fun i l =>
    ⟨(A.p i l).height.toNat, Nat.lt_succ_of_le (have := A.prime i l; height_toNat_le _)⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  have hfr : ∃ᶠ i in atTop, f i = c := Nat.frequently_atTop_iff_infinite.mpr
    (Set.infinite_coe_iff.mp hc)
  obtain ⟨v, hv, hvc⟩ := extraction_of_frequently_atTop hfr
  refine ⟨v, hv, fun l => c l, fun i l => ?_⟩
  have h1 := congrArg (fun g => (g l : ℕ)) (hvc i)
  simp only [f] at h1
  obtain ⟨r, hr⟩ := have := A.prime (v i) l; exists_height_add (A.p (v i) l)
  have h2 : (A.p (v i) l).height ≠ ⊤ := fun h => by simp [h] at hr
  show _ = ((c l : ℕ) : ℕ∞)
  rw [← h1, ENat.natCast_toNat h2]

omit [CharZero k] in
/-- A homogeneous prime ideal with a nonzero zero has height less than the number of variables. -/
theorem exists_height_add_one {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) : ∃ d : ℕ, p.height + d + 1 = Fintype.card σ := by
  obtain ⟨r, hr⟩ := exists_height_add p
  obtain ⟨v, hv, hv0⟩ := hne
  rcases r with _ | d
  · refine absurd (noZero_of_section (J := p) (t := fun _ => 0) (m := 0) hh ?_ hv
      fun i hi => absurd hi (Nat.not_lt_zero i)) hv0
    intro q hq
    have h1 : section' p (fun _ => 0) 0 = p := by simp [section']
    rw [h1, Ideal.minimalPrimes_eq_subsingleton_self] at hq
    rw [Set.mem_singleton_iff.mp hq]
    exact .inr (by simpa using hr.ge)
  · exact ⟨d, by rw [← hr, add_assoc]; norm_cast⟩

/-- **Extraction with constant values** where a condition holds along the whole subsequence:
if the values `F i l` with `g i l` lie in a finite set for every `l`, then on a subsequence, every
`l` for which `g` holds everywhere has constant values. -/
theorem exists_subseq_const {α : Type*} (F : ℕ → Fin t → α) (g : ℕ → Fin t → Prop)
    (hfin : ∀ l, ((fun i => F i l) '' {i | g i l}).Finite) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ l, (∀ i, g (v i) l) → ∀ i, F (v i) l = F (v 0) l := by
  classical
  have key (s : Finset (Fin t)) : ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ l ∈ s,
      (∀ i, ¬ g (v i) l) ∨ ∀ i, F (v i) l = F (v 0) l := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert l s hl ih =>
      obtain ⟨v, hv, hvs⟩ := ih
      have hpres (w : ℕ → ℕ) (l' : Fin t) (h : (∀ i, ¬ g (v i) l') ∨ ∀ i, F (v i) l' = F (v 0) l') :
          (∀ i, ¬ g (v (w i)) l') ∨ ∀ i, F (v (w i)) l' = F (v (w 0)) l' :=
        h.imp (fun h i => h (w i)) fun h i => (h (w i)).trans (h (w 0)).symm
      by_cases hfr : ∃ᶠ i in atTop, ¬ g (v i) l
      · obtain ⟨w, hw, hwg⟩ := extraction_of_frequently_atTop hfr
        refine ⟨v ∘ w, hv.comp hw, fun l' hl' => ?_⟩
        rcases Finset.mem_insert.mp hl' with rfl | hl'
        · exact .inl hwg
        · exact hpres w l' (hvs l' hl')
      · rw [not_frequently] at hfr
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hfr.mono fun _ h => not_not.mp h)
        let φ : ℕ → (fun i => F i l) '' {i | g i l} := fun i =>
          ⟨F (v (i + M)) l, v (i + M), hM _ (by omega), rfl⟩
        have := (hfin l).to_subtype
        obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber φ
        have hfr' : ∃ᶠ i in atTop, φ i = a := Nat.frequently_atTop_iff_infinite.mpr
          (Set.infinite_coe_iff.mp ha)
        obtain ⟨w, hw, hwa⟩ := extraction_of_frequently_atTop hfr'
        refine ⟨v ∘ (fun i => w i + M), hv.comp fun a b h => by simp [hw h],
          fun l' hl' => ?_⟩
        rcases Finset.mem_insert.mp hl' with rfl | hl'
        · refine .inr fun i => ?_
          have h1 := congrArg Subtype.val ((hwa i).trans (hwa 0).symm)
          exact h1
        · exact hpres (fun i => w i + M) l' (hvs l' hl')
  obtain ⟨v, hv, hvs⟩ := key Finset.univ
  refine ⟨v, hv, fun l hl => ?_⟩
  rcases hvs l (Finset.mem_univ l) with h | h
  · exact absurd (hl 0) (h 0)
  · exact h

end SectionConjecture.Phase2.MinimalProducts
