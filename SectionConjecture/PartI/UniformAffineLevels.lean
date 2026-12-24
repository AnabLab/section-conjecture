import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Profinite.ProP.StructureTheorem
import SectionConjecture.Foundations.UniformGroups

/-!
# The uniform subgroup `P = p^u T ⋊ H` of `Γ` and its levels (draft §5)

In §5 of the draft (`sec:metrotower`, splitglobal.tex l.297–311) the group `Γ = T ⋊ G` is
embedded in the affine group of `T ≅ ℤ_p^{2g}`, and the uniform subgroup `P = p^u T ⋊ H` is
built there.

**Coordinates on `T`.** A topologically finitely generated abelian pro-`p` group `A` is
`ℤ_p^r × W` with `W` finite (TauCeti's structure theorem). If `[A : A^{p^n}] = p^{kn}` for every
`n`, as for `T` with `k = 2g` (`index_powRange_geomTate`), then `W` is trivial and `r = k`, since
`[A : A^{p^n}] = p^{rn} |W|` once `p^n W = 0` (`index_powRange_pi_prod`). So
`A ≃ ℤ_p^k` additively (`exists_addEquiv_pi_padicInt`).

**Transport.** Uniformity and the closed power subgroups `A^n` are preserved by isomorphisms of
topological groups (`IsUniform.of_continuousMulEquiv`, `powerSubgroup_map_continuousMulEquiv`).
-/

set_option autoImplicit false

namespace SectionConjecture.PartI.UniformLevels

variable {p : ℕ} [Fact p.Prime]

section Coordinates

theorem surjective_toZModPow (n : ℕ) : Function.Surjective (PadicInt.toZModPow (p := p) n) :=
  fun z ↦ ⟨(z.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- **The index of `A^{p^n}` in `A = ℤ_p^r × ∏ ℤ/p^{e_i}`** is `p^{rn} |∏ ℤ/p^{e_i}|` once
`n ≥ e_i` for every `i`. -/
theorem index_powRange_pi_prod {r m : ℕ} {e : Fin m → ℕ} {n : ℕ} (hn : ∀ i, e i ≤ n) :
    (powMonoidHom (p ^ n) : Multiplicative ((Fin r → ℤ_[p]) × ((i : Fin m) → ZMod (p ^ e i))) →*
      Multiplicative ((Fin r → ℤ_[p]) × ((i : Fin m) → ZMod (p ^ e i)))).range.index =
      p ^ (r * n) * Nat.card ((i : Fin m) → ZMod (p ^ e i)) := by
  set W := (i : Fin m) → ZMod (p ^ e i)
  let f : (Fin r → ℤ_[p]) × W →+ (Fin r → ZMod (p ^ n)) × W :=
    (AddMonoidHom.pi fun i ↦ (PadicInt.toZModPow n).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom (fun _ : Fin r ↦ ℤ_[p]) i)).prodMap (AddMonoidHom.id W)
  have hf : Function.Surjective (AddMonoidHom.toMultiplicative f) := by
    intro y
    choose a ha using fun i ↦ surjective_toZModPow (p := p) n (y.toAdd.1 i)
    exact ⟨Multiplicative.ofAdd (a, y.toAdd.2), Prod.ext (funext ha) rfl⟩
  have hW : ∀ w : W, p ^ n • w = 0 := fun w ↦ by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
    have : ((p ^ n : ℕ) : ZMod (p ^ e i)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p (hn i))
    rw [this, zero_mul]
  have hker : (powMonoidHom (p ^ n) : Multiplicative ((Fin r → ℤ_[p]) × W) →* _).range =
      (AddMonoidHom.toMultiplicative f).ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change Multiplicative.ofAdd (f (p ^ n • y.toAdd)) = 1
      rw [map_nsmul]
      refine congrArg Multiplicative.ofAdd (Prod.ext (funext fun i ↦ ?_) (hW _))
      change (p ^ n • (f y.toAdd).1) i = 0
      rw [Pi.smul_apply, nsmul_eq_mul]
      have : ((p ^ n : ℕ) : ZMod (p ^ n)) = 0 := ZMod.natCast_self _
      rw [this, zero_mul]
    · intro hx
      have h0 : f x.toAdd = 0 := congrArg Multiplicative.toAdd hx
      have h1 : ∀ i, x.toAdd.1 i ∈ Ideal.span {(p : ℤ_[p]) ^ n} := fun i ↦ by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
        exact congrFun (congrArg Prod.fst h0) i
      have h2 : x.toAdd.2 = 0 := congrArg Prod.snd h0
      choose a ha using fun i ↦ Ideal.mem_span_singleton'.mp (h1 i)
      refine ⟨Multiplicative.ofAdd (a, 0), ?_⟩
      apply Multiplicative.toAdd.injective
      change p ^ n • (a, (0 : W)) = x.toAdd
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, mul_comm, ha]
      · rw [Prod.smul_snd, smul_zero, h2]
  rw [hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hf, Subgroup.card_top]
  change Nat.card ((Fin r → ZMod (p ^ n)) × W) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← pow_mul, mul_comm n r]

/-- **`A ≃ ℤ_p^k`** for a topologically finitely generated abelian pro-`p` group `A` with
`[A : A^{p^n}] = p^{kn}` for all `n` (draft §5, splitglobal.tex l.308–310: `T ≅ ℤ_p^{2g}`). -/
theorem exists_addEquiv_pi_padicInt {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    (hA : TauCeti.IsProP p A) (hfg : TauCeti.IsTopologicallyFinitelyGenerated A) {k : ℕ}
    (hidx : ∀ n, (powMonoidHom (p ^ n) : A →* A).range.index = p ^ (k * n)) :
    Nonempty (Additive A ≃+ (Fin k → ℤ_[p])) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨r, m, e, -, ⟨φ⟩⟩ := hA.exists_continuousMulEquiv_pi_padicInt_prod_pi_zmod hfg
  set W := (i : Fin m) → ZMod (p ^ e i)
  set N := ∑ i, e i
  have hN : ∀ i, e i ≤ N := fun i ↦
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (e j)) (Finset.mem_univ i)
  have hcomap (n : ℕ) : (powMonoidHom (p ^ n) : A →* A).range =
      (powMonoidHom (p ^ n) : Multiplicative ((Fin r → ℤ_[p]) × W) →* _).range.comap
        φ.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨φ y, (map_pow φ y _).symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨φ.symm z, φ.injective ?_⟩
      change φ (φ.symm z ^ p ^ n) = φ x
      rw [map_pow, φ.apply_symm_apply]
      exact hz
  have hidx' (n : ℕ) (hn : N ≤ n) : p ^ (r * n) * Nat.card W = p ^ (k * n) := by
    rw [← hidx n, hcomap, Subgroup.index_comap_of_surjective _ φ.surjective]
    exact (index_powRange_pi_prod fun i ↦ (hN i).trans hn).symm
  have h1 := hidx' N le_rfl
  have h2 := hidx' (N + 1) (Nat.le_succ N)
  have hrk : r = k := by
    have hpos : 0 < p ^ (k * N) := pow_pos hp.pos _
    apply Nat.pow_right_injective hp.two_le
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc p ^ (k * N) * p ^ r = p ^ r * (p ^ (r * N) * Nat.card W) := by rw [h1, mul_comm]
      _ = p ^ (r * (N + 1)) * Nat.card W := by ring
      _ = p ^ (k * (N + 1)) := h2
      _ = p ^ (k * N) * p ^ k := by ring
  subst hrk
  have hW : Nat.card W = 1 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (r * N)) (h1.trans (mul_one _).symm)
  obtain ⟨hs, ⟨w⟩⟩ := Nat.card_eq_one_iff_unique.mp hW
  let : Unique W := uniqueOfSubsingleton w
  exact ⟨(φ.toMulEquiv.toAdditive.trans (AddEquiv.additiveMultiplicative _)).trans
    AddEquiv.prodUnique⟩

end Coordinates

section Transport

variable {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group B]
  [TopologicalSpace B] [IsTopologicalGroup B]

/-- A continuous homomorphism maps `A^n` into `B^n`. -/
theorem powerSubgroup_le_comap_of_continuous (n : ℕ) (f : A →* B) (hf : Continuous f) :
    powerSubgroup A n ≤ (powerSubgroup B n).comap f := by
  have hC : (Subgroup.closure {g : A | ∃ x : A, x ^ n = g}).map f ≤
      Subgroup.closure {g : B | ∃ x : B, x ^ n = g} := by
    rw [MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨f x, (map_pow f x n).symm⟩
  have hC' : f '' ((Subgroup.closure {g : A | ∃ x : A, x ^ n = g} : Subgroup A) : Set A) ⊆
      Subgroup.closure {g : B | ∃ x : B, x ^ n = g} := hC
  intro x hx
  exact ((image_closure_subset_closure_image hf).trans (closure_mono hC')) ⟨x, hx, rfl⟩

/-- **`e(A^n) = B^n`** for an isomorphism `e : A ≃ₜ* B` of topological groups. -/
theorem powerSubgroup_map_continuousMulEquiv (e : A ≃ₜ* B) (n : ℕ) :
    (powerSubgroup A n).map (e : A →* B) = powerSubgroup B n := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2
    (powerSubgroup_le_comap_of_continuous n _ e.continuous)) fun x hx ↦ ?_
  exact ⟨e.symm x, powerSubgroup_le_comap_of_continuous n (e.symm : B →* A) e.symm.continuous hx,
    e.apply_symm_apply x⟩

omit [Fact p.Prime] [IsTopologicalGroup A] [IsTopologicalGroup B] in
variable (p) in
/-- Being pro-`p` is preserved by isomorphisms of topological groups. -/
theorem IsProP.of_continuousMulEquiv (e : A ≃ₜ* B) (hA : IsProP p A) : IsProP p B := by
  obtain ⟨h1, h2, h3, h4⟩ := hA
  refine ⟨e.toHomeomorph.compactSpace, e.symm.toHomeomorph.isEmbedding.t2Space,
    e.toHomeomorph.totallyDisconnectedSpace, fun U ↦ ?_⟩
  let V := U.comap (e : A →* B) e.continuous
  have : V.toSubgroup.Normal := V.isNormal'
  refine (h4 V).of_surjective (QuotientGroup.map _ _ (e : A →* B) fun _ h ↦ h) ?_
  intro y
  induction y using QuotientGroup.induction_on with
  | H b =>
    refine ⟨((e.symm b : A) : A ⧸ V.toSubgroup), ?_⟩
    change ((e (e.symm b) : B) : B ⧸ U.toSubgroup) = b
    rw [e.apply_symm_apply]

omit [Fact p.Prime] in
variable (p) in
/-- **Uniformity is preserved by isomorphisms of topological groups.** -/
theorem IsUniform.of_continuousMulEquiv (e : A ≃ₜ* B) (hA : IsUniform p A) : IsUniform p B := by
  obtain ⟨⟨hP, hcomm⟩, ⟨s, hs, hd⟩, ht⟩ := hA
  refine ⟨⟨IsProP.of_continuousMulEquiv p e hP, ?_⟩, ⟨(e : A →* B) '' s, hs.image _, ?_⟩, ?_⟩
  · have hm := Subgroup.map_mono (f := (e : A →* B)) hcomm
    rwa [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective,
      powerSubgroup_map_continuousMulEquiv] at hm
  · have h := e.surjective.denseRange.dense_image e.continuous hd
    have hc : ((Subgroup.closure ((e : A →* B) '' s) : Subgroup B) : Set B) =
        (e : A →* B) '' (Subgroup.closure s : Set A) := by
      rw [← MonoidHom.map_closure, Subgroup.coe_map]
    rw [hc]
    exact h
  · refine ⟨fun n hn a b hab ↦ e.symm.injective ?_⟩
    refine IsMulTorsionFree.pow_left_injective hn ?_
    change e.symm a ^ n = e.symm b ^ n
    rw [← map_pow, ← map_pow]
    exact congrArg e.symm hab

/-- A group isomorphism `e : A ≃* B` which commutes with inducing maps `iA`, `iB` into a common
space is an isomorphism of topological groups. -/
def continuousMulEquivOfInducing {X : Type*} [TopologicalSpace X] (e : A ≃* B) {iA : A → X}
    {iB : B → X} (hA : Topology.IsInducing iA) (hB : Topology.IsInducing iB)
    (h : ∀ a, iB (e a) = iA a) : A ≃ₜ* B where
  toMulEquiv := e
  continuous_toFun := hB.continuous_iff.2 (by
    change Continuous fun a ↦ iB (e a)
    simp only [h]
    exact hA.continuous)
  continuous_invFun := hA.continuous_iff.2 (by
    change Continuous fun b ↦ iA (e.symm b)
    simp only [← h, e.apply_symm_apply]
    exact hB.continuous)

omit [IsTopologicalGroup A] [IsTopologicalGroup B] in
@[simp]
theorem continuousMulEquivOfInducing_apply {X : Type*} [TopologicalSpace X] (e : A ≃* B)
    {iA : A → X} {iB : B → X} (hA : Topology.IsInducing iA) (hB : Topology.IsInducing iB)
    (h : ∀ a, iB (e a) = iA a) (a : A) : continuousMulEquivOfInducing e hA hB h a = e a :=
  rfl

end Transport

end SectionConjecture.PartI.UniformLevels
