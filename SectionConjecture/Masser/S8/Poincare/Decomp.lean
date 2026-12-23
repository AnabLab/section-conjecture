import SectionConjecture.Masser.S8.Poincare.Defined
import OAI.NumberTheory.ShaAV.Poincare.Complement
import OAI.NumberTheory.ShaAV.Line.Cube
import OAI.NumberTheory.ShaAV.PV.Compact

/-!
# S8b (iii). Poincaré decomposition inside a point-set abelian variety

For an abelian variety `X` (openai/math `SAV.AV`), every abelian subvariety `H` is the sum of
finitely many simple abelian subvarieties `B i`, such that the summation map
`∏ B i → H` is surjective with finite kernel (`dec`). The proof is by strong induction on the
number of `2`-torsion points of `H`, using the complement of an abelian subvariety
(`AV.GoodSubgroup.complement`, Poincaré reducibility in openai/math) and the decrease of the
`2`-torsion (`AV.GoodSubgroup.card_lt`).
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open SAV Topology

namespace SectionConjecture.Masser.S8b

noncomputable section

attribute [local instance] SAV.PV.cubeLaw

/-! ## Topology -/

theorem isIrreducible_preimage {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (hf : IsInducing f) {s : Set Z} (hs : IsIrreducible s)
    (hsr : s ⊆ Set.range f) : IsIrreducible (f ⁻¹' s) := by
  refine ⟨?_, fun u v hu hv ⟨y, hy, hyu⟩ ⟨y', hy', hyv⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := hs.nonempty
    obtain ⟨y, rfl⟩ := hsr hz
    exact ⟨y, hz⟩
  · obtain ⟨u', hu', rfl⟩ := hf.isOpen_iff.mp hu
    obtain ⟨v', hv', rfl⟩ := hf.isOpen_iff.mp hv
    obtain ⟨z, hz, hzu, hzv⟩ := hs.2 u' v' hu' hv' ⟨_, hy, hyu⟩ ⟨_, hy', hyv⟩
    obtain ⟨w, rfl⟩ := hsr hz
    exact ⟨w, hz, hzu, hzv⟩

/-! ## Group theory -/

section Group

variable {G : Type*} [AddCommGroup G]

/-- The kernel of the summation map of a family of subgroups. -/
def kerSet {k : ℕ} (B : Fin k → AddSubgroup G) (f : G) : Set (Fin k → G) :=
  {v | (∀ i, v i ∈ B i) ∧ ∑ i, v i = f}

theorem finite_kerSet {k : ℕ} {B : Fin k → AddSubgroup G} (hS : (kerSet B 0).Finite)
    (f : G) : (kerSet B f).Finite := by
  rcases (kerSet B f).eq_empty_or_nonempty with he | ⟨w, hw⟩
  · rw [he]
    exact Set.finite_empty
  · refine (hS.image (· + w)).subset fun v hv => ⟨v - w, ⟨fun i => sub_mem (hv.1 i) (hw.1 i),
      ?_⟩, by simp⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hv.2, hw.2, sub_self]

/-- A decomposition of `H` as a sum of subgroups with finite kernel. -/
def IsDec (H : AddSubgroup G) {k : ℕ} (B : Fin k → AddSubgroup G) : Prop :=
  (∀ i, B i ≤ H) ∧ (∀ x ∈ H, ∃ v, v ∈ kerSet B x) ∧ (kerSet B 0).Finite

theorem isDec_single (H : AddSubgroup G) : IsDec H fun _ : Fin 1 => H := by
  refine ⟨fun _ => le_rfl, fun x hx => ⟨fun _ => x, fun _ => hx, by simp⟩, ?_⟩
  refine (Set.finite_singleton 0).subset fun v hv => ?_
  have h0 : v 0 = 0 := by simpa using hv.2
  funext i
  rw [Fin.fin_one_eq_zero i, h0]
  rfl

theorem isDec_append {H H₁ K₁ : AddSubgroup G} {k₁ k₂ : ℕ} {B₁ : Fin k₁ → AddSubgroup G}
    {B₂ : Fin k₂ → AddSubgroup G} (h₁ : IsDec H₁ B₁) (h₂ : IsDec K₁ B₂) (hH₁ : H₁ ≤ H)
    (hK₁ : K₁ ≤ H) (hsup : ∀ x ∈ H, ∃ a ∈ H₁, ∃ b ∈ K₁, a + b = x)
    (hinf : {x | x ∈ H₁ ∧ x ∈ K₁}.Finite) : IsDec H (Fin.append B₁ B₂) := by
  have hmem : ∀ {v₁ : Fin k₁ → G} {v₂ : Fin k₂ → G}, (∀ i, v₁ i ∈ B₁ i) →
      (∀ i, v₂ i ∈ B₂ i) → ∀ i, Fin.append v₁ v₂ i ∈ Fin.append B₁ B₂ i := by
    intro v₁ v₂ h₁ h₂ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h₁ i
    · simpa using h₂ i
  have hsum : ∀ (v₁ : Fin k₁ → G) (v₂ : Fin k₂ → G),
      ∑ i, Fin.append v₁ v₂ i = ∑ i, v₁ i + ∑ i, v₂ i := fun v₁ v₂ => by
    rw [Fin.sum_univ_add]
    simp
  refine ⟨fun i => ?_, fun x hx => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using (h₁.1 i).trans hH₁
    · simpa using (h₂.1 i).trans hK₁
  · obtain ⟨a, ha, b, hb, rfl⟩ := hsup x hx
    obtain ⟨v₁, hv₁⟩ := h₁.2.1 a ha
    obtain ⟨v₂, hv₂⟩ := h₂.2.1 b hb
    exact ⟨Fin.append v₁ v₂, hmem hv₁.1 hv₂.1, by rw [hsum, hv₁.2, hv₂.2]⟩
  · have hfin := hinf.biUnion fun f _ =>
      (finite_kerSet h₁.2.2 f).prod (finite_kerSet h₂.2.2 (-f))
    refine (hfin.image fun p => Fin.append p.1 p.2).subset fun v hv => ?_
    set v₁ : Fin k₁ → G := fun i => v (Fin.castAdd k₂ i)
    set v₂ : Fin k₂ → G := fun i => v (Fin.natAdd k₁ i)
    have happ : Fin.append v₁ v₂ = v := Fin.append_castAdd_natAdd
    have hm₁ : ∀ i, v₁ i ∈ B₁ i := fun i => by simpa using hv.1 (Fin.castAdd k₂ i)
    have hm₂ : ∀ i, v₂ i ∈ B₂ i := fun i => by simpa using hv.1 (Fin.natAdd k₁ i)
    have h0 : ∑ i, v₁ i + ∑ i, v₂ i = 0 := by rw [← hsum, happ, hv.2]
    have hf₁ : ∑ i, v₁ i ∈ H₁ := AddSubgroup.sum_mem _ fun i _ => h₁.1 i (hm₁ i)
    have hf₂ : ∑ i, v₁ i ∈ K₁ := by
      rw [eq_neg_of_add_eq_zero_left h0]
      exact neg_mem (AddSubgroup.sum_mem _ fun i _ => h₂.1 i (hm₂ i))
    refine ⟨(v₁, v₂), Set.mem_biUnion (x := ∑ i, v₁ i) ⟨hf₁, hf₂⟩
      ⟨⟨hm₁, rfl⟩, ⟨hm₂, (eq_neg_of_add_eq_zero_right h0)⟩⟩, happ⟩

theorem card_torsion_eq {A : Type*} [AddCommGroup A] (φ : A →+ G) (hφ : Function.Injective φ) :
    Nat.card (nsmulAddMonoidHom 2 : A →+ A).ker =
      Nat.card ↥(φ.range ⊓ (nsmulAddMonoidHom 2 : G →+ G).ker) := by
  rw [Nat.card_congr ((nsmulAddMonoidHom 2 : A →+ A).ker.equivMapOfInjective φ hφ).toEquiv]
  congr 2
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
    AddSubgroup.mem_inf, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, by rw [← map_nsmul, ha, map_zero]⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    refine ⟨a, hφ ?_, rfl⟩
    rw [map_nsmul, ha, map_zero]

end Group

/-! ## Abelian subvarieties -/

variable {X : AV} {H : AddSubgroup X}

/-- The number of `2`-torsion points of `H`. -/
def tors (H : AddSubgroup X) : ℕ := Nat.card ↥(H ⊓ X.torsion 2)

theorem good_addSubgroupOf (h : X.GoodSubgroup H) {J : AddSubgroup X}
    (hJ : X.GoodSubgroup J) (hle : J ≤ H) :
    h.av.GoodSubgroup (J.addSubgroupOf H) := by
  let := X.top
  let : TopologicalSpace h.av := h.av.top
  have he := X.sub_embedding h.closed
  exact ⟨hJ.closed.preimage he.continuous,
    isIrreducible_preimage he.isInducing hJ.irred fun x hx => ⟨⟨x, hle hx⟩, rfl⟩⟩

theorem good_map (h : X.GoodSubgroup H) {K : AddSubgroup h.av} (hK : h.av.GoodSubgroup K) :
    X.GoodSubgroup ((K : AddSubgroup H).map H.subtype) := by
  let := X.top
  let : TopologicalSpace h.av := h.av.top
  have he := X.sub_embedding h.closed
  have hce : IsClosedEmbedding (Subtype.val : h.av → X) :=
    ⟨he, by rw [Subtype.range_coe]; exact h.closed⟩
  refine ⟨?_, ?_⟩
  · rw [AddSubgroup.coe_map]
    exact hce.isClosedMap _ hK.closed
  · rw [AddSubgroup.coe_map]
    exact hK.irred.image _ he.continuous.continuousOn

theorem card_torsion_av (h : X.GoodSubgroup H) :
    Nat.card (h.av.torsion 2) = tors H := by
  have := card_torsion_eq H.subtype H.subtype_injective
  rw [AddSubgroup.range_subtype] at this
  exact this

theorem card_torsion_av_av (h : X.GoodSubgroup H) {K : AddSubgroup h.av}
    (hK : h.av.GoodSubgroup K) :
    Nat.card (hK.av.torsion 2) = tors ((K : AddSubgroup H).map H.subtype) := by
  have := card_torsion_eq (H.subtype.comp (K : AddSubgroup H).subtype)
    (H.subtype_injective.comp (K : AddSubgroup H).subtype_injective)
  rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype] at this
  exact this

theorem good_top : X.GoodSubgroup ⊤ := by
  let := X.top
  refine ⟨isClosed_univ, ?_⟩
  exact @IrreducibleSpace.isIrreducible_univ _ X.top X.irred

/-- Abelian subvarieties are sums of simple ones. -/
theorem dec_aux (m : ℕ) : ∀ H : AddSubgroup X, X.GoodSubgroup H → tors H = m →
    ∃ (k : ℕ) (B : Fin k → AddSubgroup X), (∀ i, X.GoodSubgroup (B i)) ∧
      (∀ i, SimpleIn (B i)) ∧ IsDec H B := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro H h hm
  by_cases hs : SimpleIn H
  · exact ⟨1, fun _ => H, fun _ => h, fun _ => hs, isDec_single H⟩
  simp only [SimpleIn, not_forall, not_or] at hs
  obtain ⟨J, hJc, hJH, hJf, hJne⟩ := hs
  obtain ⟨H₁, hle, h₁, hi⟩ := X.exists_goodSubgroup hJc
  have hH₁H : H₁ ≤ H := hle.trans hJH
  have hH₁f : ¬ (H₁ : Set X).Finite := by
    intro hf
    have : Finite ↥H₁ := hf.to_subtype
    exact hJf (@Set.toFinite _ (J : Set X) (SAV.finite_of_relIndex hle hi this))
  have hH₁ne : H₁ ≠ H := by
    rintro rfl
    exact hJne (le_antisymm hJH hle)
  have h₁' := good_addSubgroupOf h h₁ hH₁H
  obtain ⟨K', k', hsup, hinf⟩ := h₁'.complement
  set K₁ := (K' : AddSubgroup H).map H.subtype with hK₁def
  have k₁ := good_map h k'
  have hmap₁ : (H₁.addSubgroupOf H).map H.subtype = H₁ := by
    rw [AddSubgroup.addSubgroupOf_map_subtype, inf_of_le_left hH₁H]
  have hne₁ : H₁.addSubgroupOf H ≠ ⊤ := by
    intro he
    rw [AddSubgroup.addSubgroupOf_eq_top] at he
    exact hH₁ne (le_antisymm hH₁H he)
  have hne₂ : K' ≠ ⊤ := by
    rintro rfl
    apply hH₁f
    rw [← hmap₁, AddSubgroup.coe_map]
    have : Finite ↥(H₁.addSubgroupOf H) := by
      have := hinf
      rw [inf_top_eq] at this
      exact this
    exact (Set.toFinite _).image _
  have hlt₁ : tors H₁ < m := by
    have := h₁'.card_lt hne₁
    rw [card_torsion_av h, card_torsion_av_av h h₁', hmap₁, hm] at this
    exact this
  have hlt₂ : tors K₁ < m := by
    have := k'.card_lt hne₂
    rw [card_torsion_av h, card_torsion_av_av h k', hm] at this
    exact this
  obtain ⟨k₁', B₁, hg₁, hs₁, hd₁⟩ := ih _ hlt₁ H₁ h₁ rfl
  obtain ⟨k₂', B₂, hg₂, hs₂, hd₂⟩ := ih _ hlt₂ K₁ k₁ rfl
  refine ⟨k₁' + k₂', Fin.append B₁ B₂, fun i => ?_, fun i => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hg₁ i) (fun i => by simpa using hg₂ i) i
  · exact Fin.addCases (fun i => by simpa using hs₁ i) (fun i => by simpa using hs₂ i) i
  refine isDec_append hd₁ hd₂ hH₁H (AddSubgroup.map_subtype_le _) (fun x hx => ?_) ?_
  · have hx' : (⟨x, hx⟩ : H) ∈ H₁.addSubgroupOf H ⊔ (K' : AddSubgroup H) := by
      rw [hsup]
      exact AddSubgroup.mem_top _
    obtain ⟨y, hy, z, hz, he⟩ := AddSubgroup.mem_sup.mp hx'
    exact ⟨y, AddSubgroup.mem_addSubgroupOf.mp hy, z, ⟨z, hz, rfl⟩,
      congrArg Subtype.val he⟩
  · have : Finite ↥(H₁.addSubgroupOf H ⊓ (K' : AddSubgroup H)) := hinf
    refine ((Set.toFinite ((H₁.addSubgroupOf H ⊓ (K' : AddSubgroup H) : AddSubgroup H) :
      Set H)).image Subtype.val).subset ?_
    rintro x ⟨hx₁, ⟨z, hz, rfl⟩⟩
    exact ⟨z, ⟨AddSubgroup.mem_addSubgroupOf.mpr hx₁, hz⟩, rfl⟩

theorem dec : ∃ (k : ℕ) (B : Fin k → AddSubgroup X), (∀ i, X.GoodSubgroup (B i)) ∧
    (∀ i, SimpleIn (B i)) ∧ IsDec ⊤ B :=
  dec_aux _ ⊤ good_top rfl

/-! ## Sums of abelian subvarieties -/

theorem good_bot : X.GoodSubgroup ⊥ := by
  let := X.top
  have := X.toPV.t1Space
  refine ⟨?_, ?_⟩
  · rw [AddSubgroup.coe_bot]
    exact isClosed_singleton
  · rw [AddSubgroup.coe_bot]
    exact isIrreducible_singleton

theorem good_sup {H K : AddSubgroup X} (h : X.GoodSubgroup H) (k : X.GoodSubgroup K) :
    X.GoodSubgroup (H ⊔ K) := by
  let := X.top
  refine ⟨AV.isClosed_sup h.closed k.closed, ?_⟩
  have e : ((H ⊔ K : AddSubgroup X) : Set X) = Set.image2 (· + ·) H K := by
    ext x
    simp only [SetLike.mem_coe, AddSubgroup.mem_sup, Set.mem_image2]
  rw [e]
  exact isIrreducible_image2 h.irred k.irred _ (fun x => (X.reg_add_left x).continuous)
    fun y => (X.reg_add_right y).continuous

theorem good_finsetSup {k : ℕ} {B : Fin k → AddSubgroup X} (hB : ∀ i, X.GoodSubgroup (B i))
    (s : Finset (Fin k)) : X.GoodSubgroup (s.sup B) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact good_bot
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact good_sup (hB a) ih

theorem mem_finsetSup {k : ℕ} {B : Fin k → AddSubgroup X} (s : Finset (Fin k)) {x : X}
    (hx : x ∈ s.sup B) : ∃ v : Fin k → X, (∀ i, v i ∈ B i) ∧ ∑ i ∈ s, v i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sup_empty, AddSubgroup.mem_bot] at hx
    exact ⟨0, fun i => zero_mem _, by simp [hx]⟩
  | insert a s ha ih =>
    rw [Finset.sup_insert, AddSubgroup.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := ih hz
    refine ⟨Function.update v a y, fun i => ?_, ?_⟩
    · by_cases hi : i = a
      · subst hi
        simpa using hy
      · simpa [hi] using hv i
    · rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by rintro rfl; exact ha hi)]

/-- The complement of a factor: the sum of the other factors. -/
def compl {k : ℕ} (B : Fin k → AddSubgroup X) (i : Fin k) : AddSubgroup X :=
  (Finset.univ.erase i).sup B

theorem compl_sup {k : ℕ} {B : Fin k → AddSubgroup X} (hB : IsDec ⊤ B) (i : Fin k) :
    B i ⊔ compl B i = ⊤ := by
  classical
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨v, hv, rfl⟩ := hB.2.1 x (AddSubgroup.mem_top x)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact add_mem (AddSubgroup.mem_sup_left (hv i)) (AddSubgroup.mem_sup_right
    (AddSubgroup.sum_mem _ fun j hj => Finset.le_sup (f := B) hj (hv j)))

theorem finite_inf_compl {k : ℕ} {B : Fin k → AddSubgroup X} (hB : IsDec ⊤ B) (i : Fin k) :
    Finite ↥(B i ⊓ compl B i) := by
  classical
  have key : ∀ x : ↥(B i ⊓ compl B i), ∃ w ∈ kerSet B 0, w i = x := by
    rintro ⟨x, hxB, hxK⟩
    obtain ⟨v, hv, hsum⟩ := mem_finsetSup _ hxK
    refine ⟨Function.update (-v) i x, ⟨fun j => ?_, ?_⟩, by simp⟩
    · by_cases hj : j = i
      · subst hj
        simpa using hxB
      · simpa [hj] using neg_mem (hv j)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      change x + -∑ j ∈ Finset.univ.erase i, v j = 0
      rw [hsum, add_neg_cancel]
  choose w hw hwi using key
  have : Finite (kerSet B 0) := hB.2.2.to_subtype
  exact Finite.of_injective (fun x => (⟨w x, hw x⟩ : kerSet B 0)) fun x y hxy => by
    have := congrArg (fun p : kerSet B 0 => p.1 i) hxy
    simp only [hwi] at this
    exact Subtype.ext this

end

end SectionConjecture.Masser.S8b
