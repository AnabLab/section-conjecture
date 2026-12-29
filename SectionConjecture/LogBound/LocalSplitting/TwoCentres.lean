import SectionConjecture.LogBound.LocalSplitting.Substitution
import SectionConjecture.LogBound.PadicMatch.Base
import SectionConjecture.LogBound.MarkedCharts.Restrict

/-!
# The two centres at a receiver

Proof-InternalSpecialization §1, `trmark.tex` l.119–141, `trperiod.tex` l.982–1013. The arc
calculation expands the markings at the lift `q_a` of `T`, and substitutes
`x_a(t, e, Δ) = Q_a(t, e) + ξ_A(Δ)`. The common calculation expands them at the lift `q_b` of
`T + l(Q_ϖ)`, and substitutes `x_b(Δ) = Q_ϖ + ξ_A(Δ)`. Since `Q_a(t*, e*) = Q_ϖ`, putting the time
and error roots equal to `a = (t*, e*)` turns the arc increment `u(x_a) - u(q_a)` of a chart
coordinate into `u(q_b) - u(q_a)` plus the common increment `u(x_b) - u(q_b)`. So the two
calculations are compared through their base maps and their values at the centre, followed by
one deck element per vertex (`PadicMatch.puiseux_ext`, `PadicMatch.existsUnique_push_eq`). The
substituted series themselves are not equal.

* `coeff_run_zero`, `run_support_nonneg`, `run_eq_rename_inr`: the substitution keeps the
  constant term and nonnegative exponents. A series in the kept variables is only renamed.
* `spec_base_eq`: **the base maps agree after specialization**. The inputs are the re-centred
  increments of the moved coordinates, the equal centre values of the kept coordinates, and the
  nearby lift `q_b`: the constant terms of the specialized arc expansion are `σ ∘ q_b`.
* `spec_line_eq`: the line coordinates `c + u(z^e)` then agree, for the same cusp polynomial.
* `exists_remark_spec_eq`: re-marking each arc marking by one deck element makes its
  specialization equal to the common marking.
* `evalM_phase_gate_spec_eq`: **the evaluated moving identity at every phased argument**, for
  two marking families with equal specializations. This is the input `eqM` of
  `FullRows.leafGate_matched`.
* `exists_remark_evalM_phase_eq`: everything together, from the vertex data of the two
  calculations.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize PadicMatch

/-! ## Constant terms, signs and kept variables under the substitution -/

section Run

variable {J J' K : Type} [Field K] [Fintype J] [DecidableEq J] [DecidableEq J'] [Fintype J']
  (s : Subst J J' K)

/-- The substitution keeps the constant term. -/
theorem coeff_run_zero (f : Puiseux J K) : (s.run f).coeff 0 = f.coeff 0 := by
  rw [Subst.run, HahnSeries.SummableFamily.coeff_hsum, finsum_eq_single _ 0]
  · change (s.term f 0).coeff 0 = f.coeff 0
    simp [Subst.term, Subst.prodU]
  · intro i hi
    change (s.term f i).coeff 0 = 0
    by_contra h
    obtain ⟨hk, hm⟩ := s.mem_box (a := 0) (HahnSeries.mem_support _ _ |>.mpr h)
    refine hi (funext fun j => ?_)
    by_cases hj : j ∈ s.moved
    · have := hm j hj
      simp only [Pi.zero_apply, Finset.sum_const_zero] at this
      exact le_antisymm this.2 this.1
    · simpa using hk j hj

/-- The substitution keeps nonnegative exponents. -/
theorem run_support_nonneg {f : Puiseux J K} (hf : ∀ i ∈ f.support, 0 ≤ i) :
    ∀ a ∈ (s.run f).support, 0 ≤ a := by
  intro a ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset ha)
  obtain ⟨hif, -, c, hc, rfl⟩ := s.support_term hi
  exact add_nonneg (s.rename_nonneg (hf i hif)) (s.heavy_prodU i c hc).1

end Run

section Kept

variable {V A B K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] (s : Subst V (A ⊕ B) K) (s' : Subst V B K)

omit [Fintype A] [Fintype B] in
/-- The renaming of the arc substitution is the common one, in the common variables. -/
theorem rename_eq_pad (hm : s.moved = s'.moved) (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v))
    (i : V → ℤ) : s.rename i = pad (Function.Embedding.inr : B ↪ A ⊕ B) (s'.rename i) := by
  funext x
  cases x with
  | inl x =>
    rw [pad_off _ _ (by rintro ⟨y, hy⟩; exact Sum.inr_ne_inl hy), Subst.rename_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_compl] at hj
    exact absurd (hj.2.symm.trans (hι j hj.1)) Sum.inl_ne_inr
  | inr y =>
    change _ = pad (Function.Embedding.inr : B ↪ A ⊕ B) (s'.rename i) (Function.Embedding.inr y)
    rw [pad_apply, Subst.rename_apply, Subst.rename_apply, ← hm]
    refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨hj, Sum.inr_injective ((hι j hj).symm.trans h)⟩
    · rintro ⟨hj, h⟩
      exact ⟨hj, (hι j hj).trans (congrArg Sum.inr h)⟩

/-- **A series in the kept variables is only renamed**, so the arc substitution of it is the
common one in the common variables. -/
theorem run_eq_rename_inr (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)) {g : Puiseux V K}
    (hg : ∀ i ∈ g.support, ∀ j ∈ s.moved, i j = 0) :
    s.run g = rename (Function.Embedding.inr : B ↪ A ⊕ B) (s'.run g) := by
  have hterm : ∀ i, s.term g i = rename Function.Embedding.inr (s'.term g i) := by
    intro i
    by_cases hi : i ∈ g.support
    · have h0 : ∀ j ∈ s.moved, i j = 0 := hg i hi
      have hp : s.prodU i = 1 := Finset.prod_eq_one fun j hj => by rw [h0 j hj]; simp
      have hp' : s'.prodU i = 1 := Finset.prod_eq_one fun j hj => by rw [h0 j (hm ▸ hj)]; simp
      have hn : ∀ j ∈ s.moved, 0 ≤ i j := fun j hj => (h0 j hj).ge
      have hn' : ∀ j ∈ s'.moved, 0 ≤ i j := fun j hj => (h0 j (hm ▸ hj)).ge
      rw [Subst.term, Subst.term, ite_eq_left hn, ite_eq_left hn', hp, hp', mul_one, mul_one,
        rename_single, rename_eq_pad s s' hm hι]
    · have hc : g.coeff i = 0 := by simpa using hi
      simp [Subst.term, hc]
  ext d
  rw [Subst.run, HahnSeries.SummableFamily.coeff_hsum]
  by_cases hd : d ∈ Set.range (pad (Function.Embedding.inr : B ↪ A ⊕ B))
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_rename, Subst.run, HahnSeries.SummableFamily.coeff_hsum]
    refine finsum_congr fun i => ?_
    change (s.term g i).coeff _ = (s'.term g i).coeff k
    rw [hterm, coeff_rename]
  · rw [coeff_rename_off _ _ hd]
    refine (finsum_congr fun i => ?_).trans finsum_zero
    change (s.term g i).coeff d = 0
    rw [hterm, coeff_rename_off _ _ hd]

variable {W : Type} [NormedField W] (σ : K →+* W) (a : A → W)

/-- For a series in the kept variables, the specialized arc substitution is the common one with
mapped coefficients. -/
theorem spec_run_kept (hm : s.moved = s'.moved) (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v))
    {g : Puiseux V K} (hg : ∀ i ∈ g.support, ∀ j ∈ s.moved, i j = 0) :
    spec σ a (s.run g) = up σ (s'.run g) := by
  rw [run_eq_rename_inr s s' hm hι hg, spec_rename_inr]

end Kept

/-- The series all of whose exponents vanish on a given set of variables. -/
def vanishRing {J K : Type} [Field K] (T : Set J) : Subring (Puiseux J K) where
  carrier := {f | ∀ i ∈ f.support, ∀ j ∈ T, i j = 0}
  zero_mem' := by simp
  one_mem' := by
    intro i hi j _
    have : i = 0 := by
      by_contra h
      simp [h] at hi
    simp [this]
  add_mem' hf hg i hi := (HahnSeries.support_add_subset _ _ hi).elim (hf i) (hg i)
  neg_mem' hf i hi := hf i (by simpa using hi)
  mul_mem' := by
    intro f g hf hg i hi j hj
    obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset hi
    simp [hf a ha j hj, hg b hb j hj]

/-! ## The base maps of the two calculations -/

section Base

variable {S : Bottom} (U : Coords S)

/-- A variable of the chart as a Puiseux series. -/
theorem sew_X {J K : Type} [Finite J] [DecidableEq J] [Field K] (x : J) :
    sew J K (MvPowerSeries.X x) = HahnSeries.single (Pi.single x 1) 1 := by
  have h : Sew.extend J (Finsupp.single x 1) = Pi.single x 1 := by
    funext k
    by_cases hk : k = x
    · subst hk
      simp [Sew.extend]
    · simp [Sew.extend, hk]
  rw [MvPowerSeries.X_def, sew_monomial, h]

/-- The Taylor expansion of a coordinate: its value at the centre plus its variable. -/
theorem baseSeries_u (q : S.A →+* qbar) (j : Fin (U.g + 1)) :
    U.baseSeries q (U.u j) =
      HahnSeries.C (q (U.u j)) + HahnSeries.single (Pi.single (some j) 1) 1 := by
  rw [← sew_X, Coords.baseSeries, RingHom.comp_apply, RingHom.comp_apply,
    (U.isTaylor_taylor q).2 j]
  simp [MvPowerSeries.rename_C, MvPowerSeries.rename_X, sew_C]

/-- The constant term of the Taylor expansion is the value at the centre. -/
theorem baseSeries_coeff_zero (q : S.A →+* qbar) (x : S.A) :
    (U.baseSeries q x).coeff 0 = q x := by
  rw [Coords.baseSeries, RingHom.comp_apply, RingHom.comp_apply, coeff_zero_sew]
  simp [MvPowerSeries.constantCoeff_rename, (U.isTaylor_taylor q).1 x]

/-- The Taylor expansion has no negative exponents. -/
theorem baseSeries_nonneg (q : S.A →+* qbar) (x : S.A) :
    ∀ i ∈ (U.baseSeries q x).support, 0 ≤ i := by
  intro i hi
  by_contra h
  exact hi (coeff_sew_of_not_nonneg _ h)

theorem baseSeries_rooted {J' : Type} [Fintype J'] [DecidableEq J'] (q : S.A →+* qbar)
    (s : Subst U.Var J' qbar) (x : S.A) : U.baseSeries q x ∈ s.Rooted :=
  fun i hi j _ => baseSeries_nonneg U q x i hi j

/-- A polynomial in a power of the cusp root has exponents only in the cusp root. -/
theorem eval₂_zRoot_mem {T : Set U.Var} (hT : none ∉ T) (e : ℕ) (u : Polynomial qbar) :
    u.eval₂ HahnSeries.C (U.zRoot ^ e) ∈ vanishRing T := by
  have hz : U.zRoot ∈ vanishRing T := by
    intro i hi v hv
    have hi' := HahnSeries.support_single_subset hi
    rw [Set.mem_singleton_iff] at hi'
    rw [hi']
    exact Pi.single_eq_of_ne (fun (h : v = none) => hT (h ▸ hv)) _
  have hC : ∀ r : qbar, (HahnSeries.C r : Puiseux U.Var qbar) ∈ vanishRing T := by
    intro r i hi v _
    rw [HahnSeries.C_apply] at hi
    have hi' := HahnSeries.support_single_subset hi
    rw [Set.mem_singleton_iff] at hi'
    simp [hi']
  induction u using Polynomial.induction_on with
  | C r => simpa using hC r
  | add p r hp hr => simpa [Polynomial.eval₂_add] using (vanishRing T).add_mem hp hr
  | monomial n r _ =>
    simpa [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] using
      (vanishRing T).mul_mem (hC r) ((vanishRing T).pow_mem ((vanishRing T).pow_mem hz e) _)

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {W : Type} [NormedField W] [CompleteSpace W] (σ : qbar →+* W) (a : A → W)

omit [DecidableEq A] [Fintype B] [DecidableEq B] [CompleteSpace W] in
theorem spec_support_nonneg {g : Puiseux (A ⊕ B) qbar} (hg : ∀ i ∈ g.support, 0 ≤ i) :
    ∀ k ∈ (spec σ a g).support, 0 ≤ k := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := support_specCoeff_subset σ a g hk
  exact fun y => hg i hi (Sum.inr y)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [CompleteSpace W] in
theorem up_support_nonneg {J : Type} {g : Puiseux J qbar} (hg : ∀ i ∈ g.support, 0 ≤ i) :
    ∀ k ∈ (up σ g).support, 0 ≤ k := by
  intro k hk
  refine hg k ?_
  rw [HahnSeries.mem_support] at hk ⊢
  intro h
  exact hk (by rw [coeff_up, h, map_zero])

/-- **The base maps of the two calculations agree after specialization.** The arc expansion is
at the centre `qa` and substituted by `s`, the common one at `qb` and substituted by `s'`, with
the same kept variables. The inputs: specializing the arc increment of each moved coordinate
gives `u(qb) - u(qa)` plus the common increment (`Q_a(t*, e*) = Q_ϖ`); the kept coordinates have
the same centre values; and `qb` is the nearby lift, so the constant terms of the specialized arc
expansion are `σ ∘ qb`. -/
theorem spec_base_eq {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0) (qa qb : S.A →+* qbar)
    (s : Subst U.Var (A ⊕ B) qbar) (s' : Subst U.Var B qbar) (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v))
    (hconv : ∀ x, Absolute σ (Sum.elim a b₀) (s.run (U.baseSeries qa x)))
    (hU : ∀ j, some j ∈ s.moved → spec σ a (s.U (some j)) =
      HahnSeries.C (σ (qb (U.u j)) - σ (qa (U.u j))) + up σ (s'.U (some j)))
    (hkept : ∀ j, some j ∉ s.moved → qa (U.u j) = qb (U.u j))
    (hlift : ∀ x, (spec σ a (s.run (U.baseSeries qa x))).coeff 0 = σ (qb x)) (x : S.A) :
    spec σ a (s.run (U.baseSeries qa x)) = up σ (s'.run (U.baseSeries qb x)) := by
  let f : S.A →+* Puiseux B W := (specHom σ a hb₀).comp
    ((s.hom.comp ((U.baseSeries qa).codRestrict _ (baseSeries_rooted U qa s))).codRestrict _
      hconv)
  let f' : S.A →+* Puiseux B W := (up σ).comp
    (s'.hom.comp ((U.baseSeries qb).codRestrict _ (baseSeries_rooted U qb s')))
  have hnn := baseSeries_nonneg U
  have key : f = f' := by
    refine puiseux_ext U (fun x => spec_support_nonneg σ a (run_support_nonneg s (hnn qa x)))
      (fun x => up_support_nonneg σ (run_support_nonneg s' (hnn qb x))) (fun j => ?_)
      (fun x => ?_)
    · change spec σ a (s.run (U.baseSeries qa (U.u j))) = up σ (s'.run (U.baseSeries qb (U.u j)))
      have hrun : s.run (U.baseSeries qa (U.u j)) = HahnSeries.C (qa (U.u j)) +
          s.run (HahnSeries.single (Pi.single (some j) 1) 1) := by
        rw [baseSeries_u, Subst.run_add, Subst.run_C]
      have hrun' : s'.run (U.baseSeries qb (U.u j)) = HahnSeries.C (qb (U.u j)) +
          s'.run (HahnSeries.single (Pi.single (some j) 1) 1) := by
        rw [baseSeries_u, Subst.run_add, Subst.run_C]
      have hX : Absolute σ (Sum.elim a b₀)
          (s.run (HahnSeries.single (Pi.single (some j) 1) 1)) := by
        have h : s.run (U.baseSeries qa (U.u j)) - HahnSeries.C (qa (U.u j)) ∈
            absoluteRing σ (Sum.elim a b₀) :=
          (absoluteRing σ (Sum.elim a b₀)).sub_mem (hconv (U.u j)) (absolute_C _)
        rw [hrun, add_sub_cancel_left] at h
        exact h
      rw [hrun, hrun', spec_add hb₀ (absolute_C _) hX, spec_C, map_add, up_C]
      by_cases hj : some j ∈ s.moved
      · rw [Subst.run_single_moved s hj, Subst.run_single_moved s' (hm ▸ hj), hU j hj,
          ← add_assoc, ← map_add HahnSeries.C, add_sub_cancel]
      · rw [spec_run_kept s s' σ a hm hι, hkept j hj]
        intro i hi v hv
        have hi' := HahnSeries.support_single_subset hi
        rw [Set.mem_singleton_iff] at hi'
        rw [hi']
        exact Pi.single_eq_of_ne (fun (h : v = some j) => hj (h ▸ hv)) _
    · change (spec σ a (s.run (U.baseSeries qa x))).coeff 0 =
        (up σ (s'.run (U.baseSeries qb x))).coeff 0
      rw [hlift, coeff_up, coeff_run_zero, baseSeries_coeff_zero]
  exact RingHom.congr_fun key x

/-- **The line coordinates agree** once the base maps agree at the centre `c` of the vertex: the
line coordinate is `c + u(z^e)` on both sides, with the same polynomial `u` in the cusp root, a
kept variable. -/
theorem spec_line_eq {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0) (qa qb : S.A →+* qbar)
    (s : Subst U.Var (A ⊕ B) qbar) (s' : Subst U.Var B qbar) (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)) (hnone : none ∉ s.moved) (c : S.A)
    (u : Polynomial qbar) (e : ℕ)
    (hc : spec σ a (s.run (U.baseSeries qa c)) = up σ (s'.run (U.baseSeries qb c)))
    (hconvc : Absolute σ (Sum.elim a b₀) (s.run (U.baseSeries qa c)))
    (hconvw : Absolute σ (Sum.elim a b₀)
      (s.run (U.baseSeries qa c + u.eval₂ HahnSeries.C (U.zRoot ^ e)))) :
    spec σ a (s.run (U.baseSeries qa c + u.eval₂ HahnSeries.C (U.zRoot ^ e))) =
      up σ (s'.run (U.baseSeries qb c + u.eval₂ HahnSeries.C (U.zRoot ^ e))) := by
  set P : Puiseux U.Var qbar := u.eval₂ HahnSeries.C (U.zRoot ^ e)
  have hP : P ∈ vanishRing (s.moved : Set U.Var) := eval₂_zRoot_mem U hnone e u
  have hrunP : Absolute σ (Sum.elim a b₀) (s.run P) := by
    have h : s.run (U.baseSeries qa c + P) - s.run (U.baseSeries qa c) ∈
        absoluteRing σ (Sum.elim a b₀) := (absoluteRing σ (Sum.elim a b₀)).sub_mem hconvw hconvc
    rw [Subst.run_add, add_sub_cancel_left] at h
    exact h
  rw [Subst.run_add, Subst.run_add, spec_add hb₀ hconvc hrunP, map_add, hc,
    spec_run_kept s s' σ a hm hι hP]

end Base

/-! ## Re-marking and the evaluated identity -/

section Gate

variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {W : Type} [NormedField W] [CompleteSpace W] (σ : qbar →+* W) (a : A → W)
  {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  (ρ : M.G → Equiv.Perm L) (D m : ℕ) {q : ℕ} (shear : Fin (q + 1) → Equiv.Perm L)

omit [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [CompleteSpace W] in
/-- A re-marked marking still has values in the domain of the substitution. -/
theorem push_rooted {J' : Type} [Fintype J'] [DecidableEq J'] {s : Subst V J' qbar}
    {χ : M.F.A →+* Puiseux V qbar}
    (hχ : ∀ f, χ f ∈ s.Rooted) (g : M.G) : ∀ f, M.F.push g χ f ∈ s.Rooted :=
  fun _ => hχ _

/-- **Re-marking the arc markings.** If at each vertex the specialized substituted arc marking
agrees with the substituted common marking (coefficients mapped by `σ`) on the base and on the
line coordinate, one deck element per vertex makes them agree everywhere. -/
theorem exists_remark_spec_eq {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0) (s : Subst V (A ⊕ B) qbar)
    (s' : Subst V' B qbar) {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)}
    {γ' : Fin (q + 1) → (M.F.A →+* Puiseux V' qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted)
    (hγ' : ∀ i f, γ' i f ∈ s'.Rooted)
    (hconv : ∀ i f, Absolute σ (Sum.elim a b₀) (s.run (γ i f)))
    (hb : ∀ i (x : S.A), spec σ a (s.run (γ i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)))) =
      up σ (s'.run (γ' i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)))))
    (hw : ∀ i, spec σ a (s.run (γ i (algebraMap S.C.B M.F.A S.C.w))) =
      up σ (s'.run (γ' i (algebraMap S.C.B M.F.A S.C.w)))) :
    ∃ g : Fin (q + 1) → M.G, ∀ i f,
      spec σ a (substMarking s (M.F.push (g i) (γ i)) (push_rooted (hγ i) (g i)) f) =
        up σ (substMarking s' (γ' i) (hγ' i) f) := by
  have := CompositeHeights.coreDomain B W
  have h i := (existsUnique_push_eq M
    (y := (specHom σ a hb₀).comp ((substMarking s (γ i) (hγ i)).codRestrict _ (hconv i)))
    (z := (up σ).comp (substMarking s' (γ' i) (hγ' i))) (hb i) (hw i)).exists
  choose g hg using h
  exact ⟨g, fun i f => RingHom.congr_fun (hg i) f⟩

/-- **The evaluated moving identity at every phased argument, for two marking families.** The
arc markings `γ`, substituted by `s` (variables `A ⊕ B`), and the common markings `γ'`,
substituted by `s'` (variables `B`), have the same specialization at `a`. Then at the leaf
tuples `y` and `y'`, which agree on the common variables and give the time and error roots the
values `a`, the two gates have the same evaluation at every phased argument, for the same cusp
determination `θ = θ'`. The convergence is only assumed at the unphased tuples. -/
theorem evalM_phase_gate_spec_eq {J J' : Type} [DecidableEq J] [DecidableEq J']
    (s : Subst V (A ⊕ B) qbar) (s' : Subst V' B qbar)
    {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)}
    {γ' : Fin (q + 1) → (M.F.A →+* Puiseux V' qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted)
    (hγ' : ∀ i f, γ' i f ∈ s'.Rooted)
    (hspec : ∀ i f, spec σ a (substMarking s (γ i) (hγ i) f) =
      up σ (substMarking s' (γ' i) (hγ' i) f))
    (js jc : J) (js' jc' : J') (n d : ℕ) {ω θ θ' : W}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (hθθ : θ = θ') {y : J → W} {y' : J' → W} {ψ : A ⊕ B → J}
    {ψ' : B → J'} (ha : ∀ x, y (ψ (.inl x)) = a x) (hb : ∀ i, y (ψ (.inr i)) = y' (ψ' i))
    (hsA : ∀ x, ψ (.inl x) ≠ js) (hcA : ∀ x, ψ (.inl x) ≠ jc)
    (hs : ∀ i, ψ (.inr i) = js ↔ ψ' i = js') (hc : ∀ i, ψ (.inr i) = jc ↔ ψ' i = jc')
    (hconv : ∀ i f, RunConv s σ (y ∘ ψ) (γ i f))
    (hconv' : ∀ i f, RunConv s' σ (y' ∘ ψ') (γ' i f)) (u : Fin n) (b : Fin d) :
    evalM σ (FourierPump.phase js jc n d ω θ y u b ∘ ψ)
        (gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i)).val =
      evalM σ (FourierPump.phase js' jc' n d ω θ' y' u b ∘ ψ')
        (gate HahnSeries.C ρ D m shear fun i => substMarking s' (γ' i) (hγ' i)).val := by
  subst hθθ
  have hpt := phase_comp_sumElim js jc n d js' jc' ω θ ha hb hsA hcA hs hc u b
  have hn (j : A ⊕ B) : ‖(y ∘ ψ) j‖ = ‖(FourierPump.phase js jc n d ω θ y u b ∘ ψ) j‖ :=
    (norm_phase js jc n d hω hθ y u b (ψ j)).symm
  have hn' (j : B) : ‖(y' ∘ ψ') j‖ = ‖(FourierPump.phase js' jc' n d ω θ y' u b ∘ ψ') j‖ :=
    (norm_phase js' jc' n d hω hθ y' u b (ψ' j)).symm
  have hca : ∀ i f, RunConv s σ (Sum.elim a (FourierPump.phase js' jc' n d ω θ y' u b ∘ ψ'))
      (γ i f) := fun i f => hpt ▸ (hconv i f).of_norm hn
  have hcb : ∀ i f, RunConv s' σ (FourierPump.phase js' jc' n d ω θ y' u b ∘ ψ') (γ' i f) :=
    fun i f => (hconv' i f).of_norm hn'
  rw [hpt]
  refine evalM_gate_subst_congr σ ρ D m shear s s' hγ hγ' hca hcb fun i f => ?_
  rw [← ((hca i f).value (hγ i f)).2, ← ((hcb i f).value (hγ' i f)).2]
  exact eval_eq_of_spec σ a (hspec i f) ((hca i f).value (hγ i f)).1

/-- **The two calculations at a receiver.** The arc markings `γ` are vertex markings at the
centre `qa` and the common markings `γ'` at the centre `qb`, with the same vertex centres `c`,
the same cusp polynomials `u` and the same root order `e` (`MovingGates.IsVertex`). The arc
substitution `s` and the common one `s'` keep the same variables, including the cusp root, and
satisfy the hypotheses of `spec_base_eq`. Then one deck element per vertex re-marks the arc
markings so that the two moving gates have the same evaluation at every phased argument. -/
theorem exists_remark_evalM_phase_eq {J J' : Type} [DecidableEq J] [DecidableEq J']
    (U : Coords S) (qa qb : S.A →+* qbar) (c : Fin (q + 1) → S.A)
    (cusp : Fin (q + 1) → Polynomial qbar) (e : ℕ) (s : Subst U.Var (A ⊕ B) qbar)
    (s' : Subst U.Var B qbar) (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)) (hnone : none ∉ s.moved)
    {γ γ' : Fin (q + 1) → (M.F.A →+* Puiseux U.Var qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted)
    (hγ' : ∀ i f, γ' i f ∈ s'.Rooted)
    (hba : ∀ i x, γ i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)) = U.baseSeries qa x)
    (hbb : ∀ i x, γ' i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)) = U.baseSeries qb x)
    (hla : ∀ i, γ i (algebraMap S.C.B M.F.A S.C.w) =
      U.baseSeries qa (c i) + (cusp i).eval₂ HahnSeries.C (U.zRoot ^ e))
    (hlb : ∀ i, γ' i (algebraMap S.C.B M.F.A S.C.w) =
      U.baseSeries qb (c i) + (cusp i).eval₂ HahnSeries.C (U.zRoot ^ e))
    (hU : ∀ j, some j ∈ s.moved → spec σ a (s.U (some j)) =
      HahnSeries.C (σ (qb (U.u j)) - σ (qa (U.u j))) + up σ (s'.U (some j)))
    (hkept : ∀ j, some j ∉ s.moved → qa (U.u j) = qb (U.u j))
    (hlift : ∀ x, (spec σ a (s.run (U.baseSeries qa x))).coeff 0 = σ (qb x))
    {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0) (hconv₀ : ∀ i f, RunConv s σ (Sum.elim a b₀) (γ i f))
    (js jc : J) (js' jc' : J') (n d : ℕ) {ω θ θ' : W}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (hθθ : θ = θ') {y : J → W} {y' : J' → W} {ψ : A ⊕ B → J}
    {ψ' : B → J'} (ha : ∀ x, y (ψ (.inl x)) = a x) (hb : ∀ i, y (ψ (.inr i)) = y' (ψ' i))
    (hsA : ∀ x, ψ (.inl x) ≠ js) (hcA : ∀ x, ψ (.inl x) ≠ jc)
    (hs : ∀ i, ψ (.inr i) = js ↔ ψ' i = js') (hc : ∀ i, ψ (.inr i) = jc ↔ ψ' i = jc')
    (hconv : ∀ i f, RunConv s σ (y ∘ ψ) (γ i f))
    (hconv' : ∀ i f, RunConv s' σ (y' ∘ ψ') (γ' i f)) :
    ∃ g : Fin (q + 1) → M.G, ∀ (u : Fin n) (b : Fin d),
      evalM σ (FourierPump.phase js jc n d ω θ y u b ∘ ψ)
          (gate HahnSeries.C ρ D m shear fun i =>
            substMarking s (M.F.push (g i) (γ i)) (push_rooted (hγ i) (g i))).val =
        evalM σ (FourierPump.phase js' jc' n d ω θ' y' u b ∘ ψ')
          (gate HahnSeries.C ρ D m shear fun i => substMarking s' (γ' i) (hγ' i)).val := by
  have habs : ∀ i f, Absolute σ (Sum.elim a b₀) (s.run (γ i f)) :=
    fun i f => ((hconv₀ i f).value (hγ i f)).1
  have hbase : ∀ i x, spec σ a (s.run (U.baseSeries qa x)) = up σ (s'.run (U.baseSeries qb x)) :=
    fun i x => spec_base_eq U σ a hb₀ qa qb s s' hm hι
      (fun x => hba i x ▸ habs i _) hU hkept hlift x
  obtain ⟨g, hg⟩ := exists_remark_spec_eq σ a hb₀ s s' hγ hγ' habs
    (fun i x => by rw [hba, hbb]; exact hbase i x)
    (fun i => by
      rw [hla, hlb]
      exact spec_line_eq U σ a hb₀ qa qb s s' hm hι hnone (c i) (cusp i) e (hbase i (c i))
        (hba i (c i) ▸ habs i _) (hla i ▸ habs i _))
  exact ⟨g, fun u b => evalM_phase_gate_spec_eq σ a ρ D m shear s s'
    (fun i => push_rooted (hγ i) (g i)) hγ' hg js jc js' jc' n d hω hθ hθθ ha hb hsA hcA hs hc
    (fun i f => hconv i _) hconv' u b⟩

end Gate

end SectionConjecture.LogBound.LocalSplitting
