import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Profinite.ProP.StructureTheorem
import SectionConjecture.Foundations.UniformGroups
import SectionConjecture.PartI.GammaCoordinates
import SectionConjecture.PartI.UniformAffine
import SectionConjecture.PartI.PermutationLevels
import SectionConjecture.Standard.UniformSubgroups
import SectionConjecture.Standard.UniformIwasawa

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

**The levels.** Given coordinates `c : T ≃ ℤ_p^r`, `Γ` is a closed group of affine matrices
with linear part `G_c` (`GammaCoordinates`). Take an open normal uniform `H ≤ G_c` acting trivially
modulo `p²` (`Standard.exists_uniform_subgroup_le_congruence`) and `P = pT ⋊ H`, which is
uniform with `P^{p^j} = p^{1+j} T ⋊ H^{p^j}` (`exists_uniform_affine`). Pulled back to `Γ`, these
are `affineLevel`s (`exists_uniform_affineLevels_of_coord`).
-/

set_option autoImplicit false

namespace SectionConjecture.PartI.UniformLevels

variable {p : ℕ} [Fact p.Prime]

section Coordinates

/-- The reduction `ℤ_p → ℤ/p^n` is surjective. -/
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
/-- `continuousMulEquivOfInducing e` is `e` as a map. -/
@[simp]
theorem continuousMulEquivOfInducing_apply {X : Type*} [TopologicalSpace X] (e : A ≃* B)
    {iA : A → X} {iB : B → X} (hA : Topology.IsInducing iA) (hB : Topology.IsInducing iB)
    (h : ∀ a, iB (e a) = iA a) (a : A) : continuousMulEquivOfInducing e hA hB h a = e a :=
  rfl

end Transport

section Assembly

open TauCeti Matrix GammaCoordinates

open scoped Semidirect

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D} {r : ℕ}
  (c : Additive (TopologicalAbelianization D) ≃+ (Fin r → ℤ_[p]))

omit [Fact p.Prime] in
/-- In a commutative group the subgroup generated by the `q`-th powers is the set of `q`-th
powers. -/
theorem powRange_eq_powSubgroup {T : Type} [CommGroup T] (q : ℕ) :
    (powMonoidHom q : T →* T).range = powSubgroup T q :=
  le_antisymm (fun _ ⟨u, hu⟩ ↦ Subgroup.subset_closure ⟨u, hu⟩)
    ((Subgroup.closure_le _).2 fun _ ⟨u, hu⟩ ↦ ⟨u, hu⟩)

/-- **A group of affine matrices `p^m ℤ_p^r ⋊ H`, pulled back to `Γ`, is `T^{p^m} ⋊ H`.** -/
theorem comap_coordHom_eq_affineLevel
    {Q : Subgroup (Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℤ_[p])ˣ}
    {H : Subgroup (Matrix (Fin r) (Fin r) ℤ_[p])ˣ} {m : ℕ}
    (hQ : ∀ g, g ∈ Q ↔ ∃ h ∈ H, ∃ a : Matrix (Fin r) Unit ℤ_[p],
      (∀ i, (p : ℤ_[p]) ^ m ∣ a i ()) ∧ g.val = fromBlocks h.val a 0 1) :
    Q.comap (coordHom (ρ := ρ) c) =
      affineLevel (tateImageAction ρ) (p ^ m) (H.comap (coordMatrix c)) := by
  ext γ
  rw [Subgroup.mem_comap, hQ, mem_affineLevel, powRange_eq_powSubgroup, Subgroup.mem_comap]
  constructor
  · rintro ⟨h, hh, a, ha, hg⟩
    rw [coordHom_val] at hg
    obtain ⟨h1, h2, -, -⟩ := fromBlocks_inj.mp hg
    have hγ : coordMatrix c γ.right = h := Units.ext h1
    refine ⟨mem_powSubgroup_of_coord_mem_span c fun i ↦ ?_, hγ ▸ hh⟩
    have hi := congrFun (congrFun h2 i) ()
    rw [replicateCol_apply] at hi
    rw [hi]
    exact Ideal.mem_span_singleton.2 (ha i)
  · rintro ⟨ht, hh⟩
    exact ⟨_, hh, replicateCol Unit (c (Additive.ofMul γ.left)), fun i ↦
      Ideal.mem_span_singleton.1 (coord_mem_span_of_mem_powSubgroup c ht i), coordHom_val c γ⟩

omit [Fact p.Prime] in
/-- `T^{p^m} ⋊ H` is open in `Γ` for `H` open, if every `T^{p^n}` is open. -/
theorem isOpen_affineLevel
    (hT : ∀ n : ℕ, IsOpen (powSubgroup (TopologicalAbelianization D) (p ^ n) :
      Set (TopologicalAbelianization D))) (m : ℕ) {H : Subgroup (tateImage ρ)}
    (hH : IsOpen (H : Set (tateImage ρ))) :
    IsOpen (affineLevel (tateImageAction ρ) (p ^ m) H : Set (Gamma ρ)) := by
  change IsOpen {x : Gamma ρ | x.left ∈ (powMonoidHom (p ^ m) :
    TopologicalAbelianization D →* _).range ∧ x.right ∈ H}
  rw [powRange_eq_powSubgroup]
  exact ((hT m).preimage SemidirectTop.continuous_left).inter
    (hH.preimage SemidirectTop.continuous_right)

include c in
/-- **The uniform subgroup `P = pT ⋊ H` and its levels, in coordinates** (draft §5,
splitglobal.tex l.297–311). For odd `p`, coordinates `c : T ≃ ℤ_p^r` and `T^{p^n}` open, there
is a uniform open normal `P ≤ Γ` whose levels `P^{p^j}` are `T^{p^{n_j}} ⋊ H_j` with `H_j` open
in `G`. -/
theorem exists_uniform_affineLevels_of_coord [IsTopologicalGroup (Gamma ρ)]
    [CompactSpace (Gamma ρ)] (hp : p ≠ 2)
    (hT : ∀ n : ℕ, IsOpen (powSubgroup (TopologicalAbelianization D) (p ^ n) :
      Set (TopologicalAbelianization D))) :
    ∃ (P : OpenNormalSubgroup (Gamma ρ)) (L : ℕ → OpenNormalSubgroup (Gamma ρ)) (n : ℕ → ℕ)
      (H : ℕ → Subgroup (tateImage ρ)), IsUniform p P.toSubgroup ∧
      (∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype) ∧
      ∀ j, IsOpen (H j : Set (tateImage ρ)) ∧
        (L j).toSubgroup = affineLevel (tateImageAction ρ) (p ^ n j) (H j) := by
  set Gc := (coordMatrix (ρ := ρ) c).range
  obtain ⟨H₀, hH₀o, hH₀n, hH₀u, hH₀c⟩ := Standard.exists_uniform_subgroup_le_congruence p r Gc
    (isClosed_coordMatrix_range c hT) 2
  set H := H₀.map Gc.subtype
  -- `H₀ ≤ G_c` and its image `H ≤ GL_r(ℤ_p)` are isomorphic topological groups.
  let eH : H₀ ≃ₜ* H := continuousMulEquivOfInducing
    (H₀.equivMapOfInjective Gc.subtype Gc.subtype_injective)
    (iA := fun x : H₀ ↦ ((x : Gc) : (Matrix (Fin r) (Fin r) ℤ_[p])ˣ))
    (iB := fun x : H ↦ (x : (Matrix (Fin r) (Fin r) ℤ_[p])ˣ))
    (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
    Topology.IsInducing.subtypeVal fun _ ↦ rfl
  have hHu : IsUniform p H := IsUniform.of_continuousMulEquiv p eH hH₀u
  have hcong : ∀ h ∈ H, ∀ i j, (p : ℤ_[p]) ^ (1 + 1) ∣ (h.val - 1) i j := by
    rintro _ ⟨h, hh, rfl⟩ i j
    exact hH₀c h hh i j
  have hHn : (H.subgroupOf Gc).Normal := by
    rw [show H.subgroupOf Gc = H₀ from
      Subgroup.comap_map_eq_self_of_injective Gc.subtype_injective H₀]
    exact hH₀n
  obtain ⟨Γ', P', hΓ', hP', hP'Γ', hP'n, hP'u, hpow⟩ :=
    exists_uniform_affine p hp r 1 le_rfl Gc H (Subgroup.map_subtype_le _) hHn hHu hcong
  have hΓeq : Γ' = (coordHom (ρ := ρ) c).range :=
    Subgroup.ext fun g ↦ (hΓ' g).trans (isAffineGroup_coord c g).symm
  -- The pull-backs of subgroups of `G_c` to `G` are open.
  let κ : tateImage ρ → Gc := fun σ ↦ ⟨coordMatrix c σ, σ, rfl⟩
  have hκ : Continuous κ := (continuous_coordMatrix c hT).subtype_mk _
  have hHo (K : Subgroup Gc) (hK : IsOpen (K : Set Gc)) :
      IsOpen ((K.map Gc.subtype).comap (coordMatrix (ρ := ρ) c) : Set (tateImage ρ)) := by
    have : ((K.map Gc.subtype).comap (coordMatrix (ρ := ρ) c) : Set (tateImage ρ)) =
        κ ⁻¹' K :=
      Set.ext fun σ ↦ Subgroup.mem_map_iff_mem Gc.subtype_injective (x := κ σ)
    rw [this]
    exact hK.preimage hκ
  have hpowH (j : ℕ) : (powerSubgroup H (p ^ j)).map H.subtype =
      ((powerSubgroup H₀ (p ^ j)).map H₀.subtype).map Gc.subtype := by
    rw [← powerSubgroup_map_continuousMulEquiv eH, Subgroup.map_map, Subgroup.map_map]
    rfl
  -- The subgroup `P = pT ⋊ H` of `Γ`.
  set PΓ := P'.comap (coordHom (ρ := ρ) c)
  have hPΓ : PΓ = affineLevel (tateImageAction ρ) (p ^ 1) (H.comap (coordMatrix c)) :=
    comap_coordHom_eq_affineLevel c hP'
  have hPo : IsOpen (PΓ : Set (Gamma ρ)) := by
    rw [hPΓ]
    exact isOpen_affineLevel hT 1 (hHo H₀ hH₀o)
  have hmemΓ (γ : Gamma ρ) : coordHom c γ ∈ Γ' := hΓeq ▸ ⟨γ, rfl⟩
  let P : OpenNormalSubgroup (Gamma ρ) :=
    { toSubgroup := PΓ
      isOpen' := hPo
      isNormal' := ⟨fun x hx γ ↦ by
        have h := hP'n.conj_mem ⟨_, hmemΓ x⟩ (Subgroup.mem_subgroupOf.2 hx) ⟨_, hmemΓ γ⟩
        rw [Subgroup.mem_subgroupOf] at h
        change coordHom c (γ * x * γ⁻¹) ∈ P'
        simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] using h⟩ }
  -- `PΓ ≅ P'` as topological groups.
  have hind : Topology.IsInducing (coordHom (ρ := ρ) c) := by
    have h := Topology.IsInducing.subtypeVal.comp (Homeomorph.mk (coordEquiv (ρ := ρ) c).toEquiv
      (continuous_coordEquiv c hT) (continuous_coordEquiv_symm c hT)).isInducing
    convert h using 1
    funext γ
    exact (coordEquiv_apply c γ).symm
  let f : PΓ →* P' := ((coordHom c).comp PΓ.subtype).codRestrict P' fun x ↦ x.2
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ Subtype.ext (coordHom_injective c (congrArg Subtype.val hxy)), ?_⟩
    intro y
    obtain ⟨γ, hγ⟩ := hΓeq ▸ hP'Γ' y.2
    exact ⟨⟨γ, show coordHom c γ ∈ P' from hγ ▸ y.2⟩, Subtype.ext hγ⟩
  let eP : PΓ ≃ₜ* P' := continuousMulEquivOfInducing (MulEquiv.ofBijective f hf)
    (iA := fun x : PΓ ↦ coordHom c (x : Gamma ρ)) (iB := Subtype.val)
    (hind.comp Topology.IsInducing.subtypeVal) Topology.IsInducing.subtypeVal fun _ ↦ rfl
  have hPu : IsUniform p P.toSubgroup := IsUniform.of_continuousMulEquiv p eP.symm hP'u
  obtain ⟨L, hL⟩ := Standard.exists_uniformLevel p P hPu
  have hLc (j : ℕ) : (powerSubgroup PΓ (p ^ j)).map PΓ.subtype =
      ((powerSubgroup P' (p ^ j)).map P'.subtype).comap (coordHom c) := by
    ext γ
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨eP x, ?_, rfl⟩
      rw [← powerSubgroup_map_continuousMulEquiv eP]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyγ⟩
      rw [← powerSubgroup_map_continuousMulEquiv eP] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, coordHom_injective c hyγ⟩
  refine ⟨P, L, fun j ↦ 1 + j,
    fun j ↦ ((powerSubgroup H (p ^ j)).map H.subtype).comap (coordMatrix c), hPu, hL,
    fun j ↦ ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [hpowH j]
    refine hHo _ (hH₀o.isOpenEmbedding_subtypeVal.isOpenMap _ ?_)
    exact Standard.isOpen_uniformPower p H₀ hH₀u j
  · rw [hL j]
    exact (hLc j).trans (comap_coordHom_eq_affineLevel c (hpow j))

end Assembly

end SectionConjecture.PartI.UniformLevels
