import SectionConjecture.Masser.S7.Philippon.Components

/-!
# S7b. The zero estimate (Philippon 1986, Thm 2.1 with `T = 0`)

Let `E` be an embedded commutative group variety of dimension `n`, `Σ ∋ 0` finite and `p` a
form of degree `≤ D` vanishing on `n • Σ` but not on `E`. Then some proper algebraic
subgroup `H` satisfies `#((Σ + H) / H) · deg H ≤ c D ^ (n - dim H)`.

Proof (Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. SMF 114
(1986), §5, in the case without multiplicities). Let `W k = {x | p(x + τ) = 0, τ ∈ k • Σ}`.
These closed sets decrease, contain `0`, and `W 0 ≠ E`, so `dim W 0 < n` and
`dim W (k + 1) = dim W k` for some `k < n`. A component `V` of `W (k + 1)` of maximal
dimension is then a component of `W k`, and `V + Σ ⊆ W k`. Let `H = Stab V` and
`H_V = {g | V + g ⊆ W k}`. Every `V + g` with `g ∈ H_V` is a component of `W k`, so `H_V`
is a finite union of cosets `H + g`, `g ∈ R`, and `Σ ⊆ H_V`. The sets `Y + g`, for `Y` a
component of maximal dimension of `H` and `g ∈ R`, are distinct components of
`H_V = E ∩ Z(f)`, `f` forms of degree `a · deg p`; Bézout (S6b) bounds the sum of their
degrees by `deg E · (a D) ^ (n - dim H)`. Translation changes degrees at most by
`|J| a ^ dim H` (`deg_le_deg_image_add_right`), and `deg H ≤ ∑ deg Y`
(`deg_biUnion_le`).

We take `H = Stab V` itself (not its identity component), and replace Philippon's
Lemma 4.5 by the elementary Hilbert function comparison of `Components.lean`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial Topology TopologicalSpace
open scoped Pointwise

namespace SectionConjecture.Masser

noncomputable section

namespace S7b

attribute [local instance] zariski noetherianSpace_zariski

variable {σ : Type} [Fintype σ] {E : ProjGroup σ}

/-! ## Sumsets and translates -/

theorem zero_mem_nsmul {T : Set E.G} (h0 : (0 : E.G) ∈ T) (k : ℕ) : (0 : E.G) ∈ k • T := by
  induction k with
  | zero => rw [zero_nsmul]; exact Set.zero_mem_zero
  | succ k ih => rw [succ_nsmul]; simpa using Set.add_mem_add ih h0

theorem nsmul_subset_succ_nsmul {T : Set E.G} (h0 : (0 : E.G) ∈ T) (k : ℕ) :
    k • T ⊆ (k + 1) • T := by
  intro x hx
  rw [succ_nsmul]
  simpa using Set.add_mem_add hx h0

theorem shiftZeros_anti (P : MvPolynomial σ ℂ) {T₁ T₂ : Set E.G} (h : T₁ ⊆ T₂) :
    shiftZeros T₂ P ⊆ shiftZeros T₁ P :=
  fun _ hx τ hτ => hx τ (h hτ)

theorem image_add_right_image (A : Set E.G) (g h : E.G) :
    (· + h) '' ((· + g) '' A) = (· + (g + h)) '' A := by
  rw [Set.image_image]
  simp only [add_assoc]

@[simp]
theorem image_add_right_zero (A : Set E.G) : (· + (0 : E.G)) '' A = A := by
  simp

theorem mem_image_add_right {A : Set E.G} {g x : E.G} :
    x ∈ (· + g) '' A ↔ x + -g ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x + -g, h, by simp⟩

/-- `{g | V + g ⊆ W}` is closed for `W` closed. -/
theorem isClosed_setOf_image_add_right_subset {V W : Set E.G} (hW : IsClosed W) :
    IsClosed {g : E.G | (· + g) '' V ⊆ W} := by
  have : {g : E.G | (· + g) '' V ⊆ W} = ⋂ v ∈ V, (fun g => g + v) ⁻¹' W := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.image_subset_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h v hv => by rw [add_comm]; exact h hv,
      fun h v hv => by rw [Set.mem_preimage, add_comm]; exact h v hv⟩
  rw [this]
  exact isClosed_biInter fun v _ => hW.preimage (continuous_add_right v)

/-! ## The stabilizer -/

section Stab

variable {V : Set E.G} (hV : IsClosed V) (hVi : IsIrreducible V) (ha : 1 ≤ (lawData E).a)
include hV hVi ha

theorem image_add_right_eq_of_subset {g : E.G} (h : (· + g) '' V ⊆ V) :
    (· + g) '' V = V :=
  eq_of_dim_image_le (IsClosed.image_add_right hV g) hV hVi (hVi.nonempty.image _) h
    (dim_image_add_right V g ha).ge

/-- The stabilizer of `V`. -/
def stab : AddSubgroup E.G where
  carrier := {g | (· + g) '' V ⊆ V}
  zero_mem' := by simp
  add_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [← image_add_right_image]
    exact (Set.image_mono hg).trans hh
  neg_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h1 := image_add_right_eq_of_subset hV hVi ha hg
    have h2 : (· + -g) '' V = V := by
      conv_lhs => rw [← h1]
      rw [image_add_right_image]
      simp
    exact h2.le

theorem mem_stab_iff {g : E.G} : g ∈ stab hV hVi ha ↔ (· + g) '' V = V :=
  ⟨image_add_right_eq_of_subset hV hVi ha, fun h => h.le⟩

theorem isClosed_stab : IsClosed (stab hV hVi ha : Set E.G) :=
  isClosed_setOf_image_add_right_subset hV

theorem isAlgSubgroup_stab : E.IsAlgSubgroup (stab hV hVi ha) := by
  obtain ⟨t, ht, hpre⟩ := isInducing_ι.isClosed_iff.mp (isClosed_stab hV hVi ha)
  exact ⟨t, ht, by rw [← hpre, Set.image_preimage_eq_range_inter]⟩

theorem sub_mem_stab {g x : E.G} (h : (· + g) '' V = (· + x) '' V) :
    x + -g ∈ stab hV hVi ha := by
  have h1 : (· + (x + -g)) '' V = (· + -g) '' ((· + x) '' V) :=
    (image_add_right_image V x (-g)).symm
  show (· + (x + -g)) '' V ⊆ V
  rw [h1, ← h, image_add_right_image]
  simp

end Stab

/-! ## Translates of components -/

/-- A translate of a component of maximal dimension lying in `W` is a component of `W`. -/
theorem isCompIn_image_add_right {V W : Set E.G} (hW : IsClosed W) (hV : IsCompIn V W)
    (hdim : PS.dim (E.ι '' V) = PS.dim (E.ι '' W)) (ha : 1 ≤ (lawData E).a) {g : E.G}
    (hg : (· + g) '' V ⊆ W) : IsCompIn ((· + g) '' V) W := by
  have hVg : IsIrreducible ((· + g) '' V) := IsIrreducible.image_add_right hV.2.1 g
  obtain ⟨V', hV'g, hV'⟩ := exists_compIn_superset hW hVg hg
  have := eq_of_dim_image_le (IsClosed.image_add_right (hV.isClosed hW) g) (hV'.isClosed hW) hV'.2.1
    hVg.nonempty hV'g (by
      rw [dim_image_add_right V g ha, hdim]
      exact S6b.dim_mono (Set.image_mono hV'.1))
  rwa [this]

theorem image_add_right_subset_of_mem {H : AddSubgroup E.G} {g x : E.G}
    (hx : x ∈ (· + g) '' (H : Set E.G)) : (· + x) '' (H : Set E.G) ⊆ (· + g) '' H := by
  obtain ⟨h, hh, rfl⟩ := hx
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k + h, H.add_mem hk hh, by simp [add_assoc]⟩

/-- A translate `Y + g` of a component `Y` of `H` is a component of any `A` that is covered
by finitely many cosets `H + g'` (`g' ∈ R`) and contains `H + g`. -/
theorem isCompIn_image_add_right_of_cover {H : AddSubgroup E.G}
    (hH : IsClosed (H : Set E.G)) {Y : Set E.G} (hY : IsCompIn Y (H : Set E.G))
    {A : Set E.G} (R : Finset E.G) (hcov : A ⊆ ⋃ g ∈ R, (· + g) '' (H : Set E.G))
    {g : E.G} (hgA : (· + g) '' (H : Set E.G) ⊆ A) :
    IsCompIn ((· + g) '' Y) A := by
  classical
  refine ⟨(Set.image_mono hY.1).trans hgA, IsIrreducible.image_add_right hY.2.1 g, ?_⟩
  intro K' hK' hK'A hK'i
  obtain ⟨z, hz, hK'z⟩ := (isIrreducible_iff_sUnion_isClosed.mp hK'i)
    (R.image fun g' => (· + g') '' (H : Set E.G))
    (by
      intro z hz
      obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hz
      exact IsClosed.image_add_right hH g')
    (by
      intro x hx
      obtain ⟨g', hg', hxg'⟩ := Set.mem_iUnion₂.mp (hcov (hK'A hx))
      exact Set.mem_sUnion.mpr ⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg'), hxg'⟩)
  obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy⟩ := hY.2.1.nonempty
  have hyg : y + g ∈ (· + g') '' (H : Set E.G) := hK'z (hK' ⟨y, hy, rfl⟩)
  have hmem : g' + -(y + g) ∈ H := by
    obtain ⟨h, hh, hhe⟩ := hyg
    simp only at hhe
    have : g' + -(y + g) = -h := by rw [← hhe]; abel
    rw [this]
    exact H.neg_mem hh
  have hK'g : K' ⊆ (· + g) '' (H : Set E.G) :=
    hK'z.trans ((image_add_right_subset_of_mem (mem_image_add_right.mpr hmem)).trans
      (image_add_right_subset_of_mem ⟨y, hY.1 hy, rfl⟩))
  · have h1 : (· + -g) '' K' = Y := by
      refine hY.2.2 _ ?_ ?_ (IsIrreducible.image_add_right hK'i (-g))
      · intro x hx
        exact ⟨x + g, hK' ⟨x, hx, rfl⟩, by simp⟩
      · intro x hx
        obtain ⟨w, hw, rfl⟩ := hx
        simpa using mem_image_add_right.mp (hK'g hw)
    rw [← h1, image_add_right_image]
    simp

/-! ## The estimate -/

/-- The zero estimate with the explicit constant `|J| a ^ n deg E`. -/
theorem exists_stab_bound {D : ℕ} (hD : 1 ≤ D) (T : Finset E.G) (h0 : (0 : E.G) ∈ T)
    {p : MvPolynomial σ ℂ} {m : ℕ} (hm : m ≤ D) (hp : p.IsHomogeneous m)
    (hvan : ∀ x ∈ PS.dim (Set.range E.ι) • (T : Set E.G), eval (E.ι x).rep p = 0)
    {x₀ : E.G} (hx₀ : eval (E.ι x₀).rep p ≠ 0) :
    ∃ H : AddSubgroup E.G, E.IsAlgSubgroup H ∧ H ≠ ⊤ ∧
      (((QuotientAddGroup.mk : E.G → E.G ⧸ H) '' (T : Set E.G)).ncard : ℝ) *
          PS.deg (E.ι '' H) ≤
        (Fintype.card (lawData E).J * ((lawData E).a : ℝ) ^ PS.dim (Set.range E.ι) *
            PS.deg (Set.range E.ι)) *
          (D : ℝ) ^ (PS.dim (Set.range E.ι) - PS.dim (E.ι '' H)) := by
  classical
  set L := lawData E
  set n := PS.dim (Set.range E.ι)
  set S : Set E.G := (T : Set E.G)
  have hx₀0 : x₀ ≠ 0 := by
    rintro rfl
    exact hx₀ (hvan 0 (zero_mem_nsmul h0 n))
  have ha : 1 ≤ L.a := one_le_lawData_a hx₀0
  -- the sets `W k`
  set W : ℕ → Set E.G := fun k => shiftZeros (k • S) p
  have hWc : ∀ k, IsClosed (W k) := fun k => isClosed_shiftZeros _ hp
  have hWanti : ∀ k, W (k + 1) ⊆ W k := fun k =>
    shiftZeros_anti p (nsmul_subset_succ_nsmul h0 k)
  have hW0 : ∀ k ≤ n, (0 : E.G) ∈ W k := by
    intro k hk τ hτ
    apply hvan
    have : n = (n - k) + k := by omega
    rw [this, add_nsmul]
    simpa using Set.add_mem_add (zero_mem_nsmul h0 (n - k)) hτ
  have hWsub0 : ∀ k, W k ⊆ W 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hWanti k).trans ih
  have hW0eq : W 0 = {x | eval (E.ι x).rep p = 0} := by
    ext x
    simp only [W, shiftZeros, zero_nsmul, Set.mem_zero, forall_eq, add_zero, Set.mem_ofPred_eq]
  -- `dim W 0 < n`
  have hd0 : PS.dim (E.ι '' W 0) < n := by
    have hXi : IsIrreducible (closure (Set.range E.ι)) := E.isIrreducible.closure
    have hsub : E.ι '' W 0 ⊆ closure (Set.range E.ι) ∩ PS.zeroLocus {p} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨subset_closure (Set.mem_range_self x), fun q hq => ?_⟩
      rw [Set.mem_singleton_iff.mp hq]
      rw [hW0eq] at hx
      exact hx
    have hne : ¬closure (Set.range E.ι) ⊆ PS.zeroLocus {p} :=
      fun h => hx₀ (h (subset_closure (Set.mem_range_self x₀)) p rfl)
    have hmeet : (closure (Set.range E.ι) ∩ PS.zeroLocus {p}).Nonempty :=
      ⟨_, hsub ⟨0, hW0 0 (Nat.zero_le _), rfl⟩⟩
    have := dim_inter_lt' isClosed_closure hXi hp hne hmeet
    rw [dim_closure] at this
    exact (S6b.dim_mono hsub).trans_lt this
  -- pigeonhole
  set d : ℕ → ℕ := fun k => PS.dim (E.ι '' W k)
  obtain ⟨k, hkn, hdk⟩ : ∃ k < n, d (k + 1) = d k := by
    by_contra! h
    have hdec : ∀ k ≤ n, d k + k ≤ d 0 := by
      intro k
      induction k with
      | zero => intro; omega
      | succ k ih =>
        intro hk
        have h1 : d (k + 1) ≤ d k := S6b.dim_mono (Set.image_mono (hWanti k))
        have h2 := h k (by omega)
        have := ih (by omega)
        omega
    have := hdec n le_rfl
    have : d 0 < n := hd0
    omega
  -- the component `V`
  set Wk := W k
  have hWk1ne : (W (k + 1)).Nonempty := ⟨0, hW0 (k + 1) hkn⟩
  obtain ⟨V, hV1, hVdim1⟩ := exists_compIn_dim_eq (hWc (k + 1)) hWk1ne
  have hVc : IsClosed V := hV1.isClosed (hWc (k + 1))
  have hVi : IsIrreducible V := hV1.2.1
  have hVWk : V ⊆ Wk := hV1.1.trans (hWanti k)
  have hVdim : PS.dim (E.ι '' V) = PS.dim (E.ι '' Wk) := by
    rw [hVdim1]
    exact hdk
  have hV : IsCompIn V Wk := by
    obtain ⟨V', hVV', hV'⟩ := exists_compIn_superset (hWc k) hVi hVWk
    have := eq_of_dim_image_le hVc (hV'.isClosed (hWc k)) hV'.2.1 hVi.nonempty hVV' (by
      rw [hVdim]
      exact S6b.dim_mono (Set.image_mono hV'.1))
    rwa [this]
  have hVT : ∀ t ∈ S, (· + t) '' V ⊆ Wk := by
    rintro t ht _ ⟨v, hv, rfl⟩ τ hτ
    have := hV1.1 hv (τ + t) (by rw [succ_nsmul]; exact Set.add_mem_add hτ ht)
    rwa [add_assoc, add_comm t τ]
  -- the stabilizer `H` and `H_V`
  set H := stab hVc hVi ha
  have hHc : IsClosed (H : Set E.G) := isClosed_stab hVc hVi ha
  set HV : Set E.G := {g | (· + g) '' V ⊆ Wk}
  have hTHV : S ⊆ HV := fun t ht => hVT t ht
  have hHne : H ≠ ⊤ := by
    intro htop
    obtain ⟨v, hv⟩ := hVi.nonempty
    have hmem : x₀ + -v ∈ H := by rw [htop]; trivial
    have h1 := (mem_stab_iff hVc hVi ha).mp hmem
    have : x₀ ∈ V := by
      rw [← h1]
      exact ⟨v, hv, show v + (x₀ + -v) = x₀ by abel⟩
    have := hWsub0 k (hVWk this)
    rw [hW0eq] at this
    exact hx₀ this
  -- the representatives
  set CompV : Finset (Set E.G) := ((finite_setOf_compIn (hWc k)).toFinset).filter
    fun C => ∃ g ∈ HV, (· + g) '' V = C
  have hrep : ∀ C : Set E.G, ∃ g : E.G, C ∈ CompV → g ∈ HV ∧ (· + g) '' V = C := by
    intro C
    by_cases hC : C ∈ CompV
    · obtain ⟨g, hg, hgC⟩ := (Finset.mem_filter.mp hC).2
      exact ⟨g, fun _ => ⟨hg, hgC⟩⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose gC hgC using hrep
  set R : Finset E.G := CompV.image gC
  have hRHV : ∀ g ∈ R, g ∈ HV := by
    intro g hg
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hg
    exact (hgC C hC).1
  have hmemR : ∀ x ∈ HV, ∃ g ∈ R, x + -g ∈ H := by
    intro x hx
    have hC : (· + x) '' V ∈ CompV := by
      refine Finset.mem_filter.mpr ⟨(finite_setOf_compIn (hWc k)).mem_toFinset.mpr ?_,
        x, hx, rfl⟩
      exact isCompIn_image_add_right (hWc k) hV hVdim ha hx
    refine ⟨gC _, Finset.mem_image_of_mem _ hC, sub_mem_stab hVc hVi ha (hgC _ hC).2⟩
  have hRinj : ∀ g ∈ R, ∀ g' ∈ R, g + -g' ∈ H → g = g' := by
    intro g hg g' hg' hgg'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hg'
    have h1 := (mem_stab_iff hVc hVi ha).mp hgg'
    have : C = C' := by
      calc C = (· + gC C) '' V := (hgC C hC).2.symm
        _ = (· + gC C') '' ((· + (gC C + -gC C')) '' V) := by
          rw [image_add_right_image, neg_add_cancel_right]
        _ = (· + gC C') '' V := by rw [h1]
        _ = C' := (hgC C' hC').2
    rw [this]
  have hcosetHV : ∀ g ∈ R, (· + g) '' (H : Set E.G) ⊆ HV := by
    rintro g hg _ ⟨h, hh, rfl⟩
    show (· + (h + g)) '' V ⊆ Wk
    rw [← image_add_right_image, (mem_stab_iff hVc hVi ha).mp hh]
    exact hRHV g hg
  have hcov : HV ⊆ ⋃ g ∈ R, (· + g) '' (H : Set E.G) := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := hmemR x hx
    exact Set.mem_iUnion₂.mpr ⟨g, hg, x + -g, hxg, by simp⟩
  have hcard : (((QuotientAddGroup.mk : E.G → E.G ⧸ H) '' S).ncard : ℝ) ≤ R.card := by
    have hsub : (QuotientAddGroup.mk : E.G → E.G ⧸ H) '' S ⊆
        (QuotientAddGroup.mk : E.G → E.G ⧸ H) '' (R : Set E.G) := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨g, hg, htg⟩ := hmemR t (hTHV ht)
      refine ⟨g, hg, (QuotientAddGroup.eq.mpr ?_)⟩
      have : -g + t = -(-t + g) := by abel
      have h2 : -t + g = -(t + -g) := by abel
      rw [this, h2, neg_neg]
      have : t + -g = -g + t := by abel
      rw [this] at htg ⊢
      exact htg
    have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Finset.finite_toSet R))
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  -- the components of `H`
  set e := PS.dim (E.ι '' (H : Set E.G))
  set CH := (finite_setOf_compIn hHc).toFinset
  set Top := CH.filter fun Y => PS.dim (E.ι '' Y) = e
  have hTop : ∀ Y ∈ Top, IsCompIn Y (H : Set E.G) ∧ PS.dim (E.ι '' Y) = e := fun Y hY =>
    ⟨(finite_setOf_compIn hHc).mem_toFinset.mp (Finset.mem_filter.mp hY).1,
      (Finset.mem_filter.mp hY).2⟩
  have hHunion : E.ι '' (H : Set E.G) = ⋃ Y ∈ CH, E.ι '' Y := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨Y, hxY, hY⟩ := exists_compIn_mem hHc hx
      exact Set.mem_iUnion₂.mpr ⟨Y, (finite_setOf_compIn hHc).mem_toFinset.mpr hY, x, hxY, rfl⟩
    · refine Set.iUnion₂_subset fun Y hY => Set.image_mono ?_
      exact ((finite_setOf_compIn hHc).mem_toFinset.mp hY).1
  have hdegH : PS.deg (E.ι '' (H : Set E.G)) ≤ ∑ Y ∈ Top, PS.deg (E.ι '' Y) := by
    have := deg_biUnion_le CH fun Y => E.ι '' Y
    rw [← hHunion] at this
    exact this
  -- Bézout
  obtain ⟨f, hfdeg, hHVf⟩ := exists_finset_shiftZeros_eq (Set.image2 (· + ·) V (k • S)) hp
  have hHVeq : HV = shiftZeros (Set.image2 (· + ·) V (k • S)) p := by
    ext g
    constructor
    · rintro h _ ⟨v, hv, τ, hτ, rfl⟩
      have := h ⟨v, hv, rfl⟩ τ hτ
      rwa [show v + g + τ = g + (v + τ) by abel] at this
    · rintro h _ ⟨v, hv, rfl⟩ τ hτ
      have := h _ ⟨v, hv, τ, hτ, rfl⟩
      show eval (E.ι (v + g + τ)).rep p = 0
      rwa [show v + g + τ = g + (v + τ) by abel]
  have hHVf' : HV = E.ι ⁻¹' PS.zeroLocus (f : Set (MvPolynomial σ ℂ)) := hHVeq.trans hHVf
  have hfhom : ∀ q ∈ (f : Set (MvPolynomial σ ℂ)), ∃ n, q.IsHomogeneous n :=
    fun q hq => ⟨_, hfdeg q hq⟩
  set pairs := R ×ˢ Top
  set Zf : E.G × Set E.G → Set (PS σ) := fun gY => closure (E.ι '' ((· + gY.1) '' gY.2))
  have hcomp : ∀ gY ∈ pairs, IsCompIn ((· + gY.1) '' gY.2) HV := by
    intro gY hgY
    obtain ⟨hg, hY⟩ := Finset.mem_product.mp hgY
    exact isCompIn_image_add_right_of_cover hHc (hTop _ hY).1 R hcov (hcosetHV _ hg)
  have hZdim : ∀ gY ∈ pairs, PS.dim (Zf gY) = e := by
    intro gY hgY
    obtain ⟨-, hY⟩ := Finset.mem_product.mp hgY
    simp only [Zf]
    rw [dim_closure, dim_image_add_right _ _ ha, (hTop _ hY).2]
  have hZinj : ∀ gY ∈ pairs, ∀ gY' ∈ pairs, Zf gY = Zf gY' → gY = gY' := by
    intro gY hgY gY' hgY' heq
    have hc1 := (hcomp gY hgY).isClosed (hHVf' ▸ isClosed_preimage_zeroLocus hfhom)
    have hc2 := (hcomp gY' hgY').isClosed (hHVf' ▸ isClosed_preimage_zeroLocus hfhom)
    have h1 : (· + gY.1) '' gY.2 = (· + gY'.1) '' gY'.2 := by
      rw [← preimage_closure_image hc1, ← preimage_closure_image hc2]
      exact congrArg _ heq
    obtain ⟨hg, hY⟩ := Finset.mem_product.mp hgY
    obtain ⟨hg', hY'⟩ := Finset.mem_product.mp hgY'
    obtain ⟨y, hy⟩ := (hTop _ hY).1.2.1.nonempty
    obtain ⟨y', hy', hyy'⟩ : (y + gY.1) ∈ (· + gY'.1) '' gY'.2 := h1 ▸ ⟨y, hy, rfl⟩
    have hgg : gY.1 = gY'.1 := by
      refine hRinj _ hg _ hg' ?_
      have : gY.1 + -gY'.1 = y' + -y := by
        have := congrArg (· + (-y + -gY'.1)) hyy'
        simp only at this
        rw [show y' + gY'.1 + (-y + -gY'.1) = y' + -y by abel,
          show y + gY.1 + (-y + -gY'.1) = gY.1 + -gY'.1 by abel] at this
        exact this.symm
      rw [this]
      exact H.add_mem ((hTop _ hY').1.1 hy') (H.neg_mem ((hTop _ hY).1.1 hy))
    have hYY : gY.2 = gY'.2 := by
      have := congrArg (fun A => (· + -gY.1) '' A) h1
      simp only [image_add_right_image, hgg, add_neg_cancel, image_add_right_zero] at this
      exact this
    exact Prod.ext hgg hYY
  have hbez := PS.sum_deg_components_le (closure (Set.range E.ι)) isClosed_closure
    E.isIrreducible.closure (L.a * D) (Nat.one_le_iff_ne_zero.mpr (by positivity)) f
    (fun q hq => ⟨_, Nat.mul_le_mul_left _ hm, hfdeg q hq⟩) e (pairs.image Zf)
    (by
      intro Z hZ
      obtain ⟨gY, hgY, rfl⟩ := Finset.mem_image.mp hZ
      refine ⟨?_, hZdim gY hgY⟩
      have := isComponentOf_closure_image hfhom (hHVf' ▸ hcomp gY hgY)
      exact this)
  rw [Finset.sum_image hZinj, dim_closure, deg_closure] at hbez
  -- translation
  set K : ℝ := (Fintype.card L.J : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have htr : ∀ gY ∈ pairs, PS.deg (E.ι '' gY.2) ≤ K * (L.a : ℝ) ^ e * PS.deg (Zf gY) := by
    intro gY hgY
    obtain ⟨-, hY⟩ := Finset.mem_product.mp hgY
    have := deg_le_deg_image_add_right gY.2 gY.1 ha
    rw [(hTop _ hY).2] at this
    simp only [Zf]
    rwa [deg_closure]
  have hsumpairs : ∑ gY ∈ pairs, PS.deg (E.ι '' gY.2) =
      R.card * ∑ Y ∈ Top, PS.deg (E.ι '' Y) := by
    rw [Finset.sum_product]
    simp only
    rw [Finset.sum_const, nsmul_eq_mul]
  have hen : e ≤ n := S6b.dim_mono (Set.image_subset_range _ _)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hdegpos : 0 ≤ PS.deg (E.ι '' (H : Set E.G)) := S6b.deg_nonneg _
  refine ⟨H, isAlgSubgroup_stab hVc hVi ha, hHne, ?_⟩
  calc (((QuotientAddGroup.mk : E.G → E.G ⧸ H) '' S).ncard : ℝ) *
        PS.deg (E.ι '' (H : Set E.G))
      ≤ R.card * ∑ Y ∈ Top, PS.deg (E.ι '' Y) :=
        mul_le_mul hcard hdegH hdegpos (Nat.cast_nonneg _)
    _ = ∑ gY ∈ pairs, PS.deg (E.ι '' gY.2) := hsumpairs.symm
    _ ≤ ∑ gY ∈ pairs, K * (L.a : ℝ) ^ e * PS.deg (Zf gY) := Finset.sum_le_sum htr
    _ = K * (L.a : ℝ) ^ e * ∑ gY ∈ pairs, PS.deg (Zf gY) := by rw [Finset.mul_sum]
    _ ≤ K * (L.a : ℝ) ^ e * (PS.deg (Set.range E.ι) * ((L.a * D : ℕ) : ℝ) ^ (n - e)) := by
        gcongr
    _ = K * (L.a : ℝ) ^ n * PS.deg (Set.range E.ι) * (D : ℝ) ^ (n - e) := by
        push_cast
        rw [mul_pow]
        have : (L.a : ℝ) ^ n = (L.a : ℝ) ^ e * (L.a : ℝ) ^ (n - e) := by
          rw [← pow_add]
          congr 1
          omega
        rw [this]
        ring

end S7b

/-! ## The zero estimate -/

namespace ProjGroup

open S7b

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

/-- **Philippon's zero estimate** (Bull. SMF 114 (1986), Thm 2.1, without multiplicities). -/
theorem zero_estimate :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ D : ℕ, 1 ≤ D → ∀ T : Finset E.G, 0 ∈ T →
      ∀ p : MvPolynomial σ ℂ, (∃ m ≤ D, p.IsHomogeneous m) →
      (∀ x ∈ PS.dim (Set.range E.ι) • (T : Set E.G), MvPolynomial.eval (E.ι x).rep p = 0) →
      (∃ x : E.G, MvPolynomial.eval (E.ι x).rep p ≠ 0) →
      ∃ H : AddSubgroup E.G, E.IsAlgSubgroup H ∧ H ≠ ⊤ ∧
        (((QuotientAddGroup.mk : E.G → E.G ⧸ H) '' (T : Set E.G)).ncard : ℝ) *
            PS.deg (E.ι '' H) ≤
          c * (D : ℝ) ^ (PS.dim (Set.range E.ι) - PS.dim (E.ι '' H)) := by
  set c₀ : ℝ := Fintype.card (lawData E).J * ((lawData E).a : ℝ) ^ PS.dim (Set.range E.ι) *
    PS.deg (Set.range E.ι)
  refine ⟨max 1 c₀, le_max_left _ _, fun D hD T h0 p ⟨m, hm, hp⟩ hvan ⟨x₀, hx₀⟩ => ?_⟩
  obtain ⟨H, hH, hne, hbound⟩ := exists_stab_bound hD T h0 hm hp hvan hx₀
  refine ⟨H, hH, hne, hbound.trans ?_⟩
  gcongr
  exact le_max_right _ _

end ProjGroup

end

end SectionConjecture.Masser
