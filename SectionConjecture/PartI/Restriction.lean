import SectionConjecture.PartI.Avoid
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace SectionConjecture.PartI

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- On a sufficiently small open normal subgroup, taking a `q`th power moves every
nonidentity `q`-adic image strictly closer to the identity (draft Lemma 8.1, `lem:avoid`). -/
private theorem exists_openNormalSubgroup_norm_pow_sub_one_lt {q : ℕ} [Fact q.Prime]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℚ_[q] W]
    (ρ : G →* (W →L[ℚ_[q]] W)) (hρ : Continuous ρ) :
    ∃ N : OpenNormalSubgroup G, ∀ x ∈ N, ρ x ≠ 1 → ‖ρ (x ^ q) - 1‖ < ‖ρ x - 1‖ := by
  let F (x : G) := ∑ i ∈ Finset.range q, ρ x ^ i
  have hF : Continuous F := continuous_finsetSum _ fun i _ => hρ.pow i
  have h1 : ‖F 1‖ < 1 := by
    have hid : ‖(1 : W →L[ℚ_[q]] W)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    unfold F
    rw [map_one, one_geom_sum, ← nsmul_one, ← Nat.cast_smul_eq_nsmul ℚ_[q], norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hid).trans_lt
      (Padic.norm_natCast_lt_one_iff.mpr dvd_rfl)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_lt hF.norm continuous_const) h1
  refine ⟨N, fun x hx hne => ?_⟩
  rw [map_pow, ← geom_sum_mul]
  exact (norm_mul_le _ _).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (hN hx))

/-- The cross-prime restriction in draft Lemma 8.1 (`lem:avoid`, `cutjoint.tex`, lines 51–74),
used for the sheet tests of Lemma 9.3 (`lem:fibre`, `genapp.tex`). A nonzero `p`-adic class on
`S` remains nonzero on `S ∩ ker ρ` for a `q`-adic action with `p ≠ q`. Only the power law of
the restricted homomorphism is needed. -/
theorem exists_ne_zero_on_ker_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [NormedAddCommGroup W] [NormedSpace ℚ_[q] W]
    (ρ : G →* (W →L[ℚ_[q]] W)) (hρ : Continuous ρ) (z : G → V) (hz : Continuous z)
    (S : Subgroup G) (hS : IsClosed (S : Set G))
    (hzpow : ∀ g ∈ S, ∀ n : ℕ, z (g ^ n) = n • z g) (hne : ∃ g ∈ S, z g ≠ 0) :
    ∃ g ∈ S, ρ g = 1 ∧ z g ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_norm_pow_sub_one_lt ρ hρ
  obtain ⟨g, hg, hzg⟩ := hne
  -- Pass to a positive power in N without killing the class.
  let a := g ^ N.toSubgroup.index
  have ha : a ∈ N := N.toSubgroup.pow_index_mem g
  have hza : z a ≠ 0 := by
    have hfin : N.toSubgroup.FiniteIndex := N.toSubgroup.finiteIndex_of_finite_quotient
    unfold a
    rw [hzpow g hg, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hfin.index_ne_zero) hzg
  -- Minimize the distance to the identity at a fixed positive norm of z.
  let T := ((S : Set G) ∩ (N : Set G)) ∩ {x | ‖z x‖ = ‖z a‖}
  have hT : IsCompact T :=
    ((hS.inter N.toOpenSubgroup.isClosed).inter (isClosed_eq hz.norm continuous_const)).isCompact
  have haT : a ∈ T := ⟨⟨S.pow_mem hg _, ha⟩, rfl⟩
  obtain ⟨x, ⟨⟨hxS, hxN⟩, hxz⟩, hmin⟩ := hT.exists_isMinOn ⟨a, haT⟩
    (hρ.sub (continuous_const (y := 1))).norm.continuousOn
  change ‖z x‖ = ‖z a‖ at hxz
  have hxq : x ^ q ∈ T := by
    refine ⟨⟨S.pow_mem hxS _, N.toSubgroup.pow_mem hxN _⟩, ?_⟩
    have hq : ‖(q : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)
    change ‖z (x ^ q)‖ = ‖z a‖
    rw [hzpow x hxS, ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul, hq, one_mul, hxz]
  refine ⟨x, hxS, ?_, norm_pos_iff.mp (hxz.symm ▸ norm_pos_iff.mpr hza)⟩
  by_contra h
  exact (hN x hxN h).not_ge (hmin hxq)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The coordinate space of a rational `p`-adic representation of dimension `n`. -/
abbrev AdicSpace (p : Nat.Primes) (n : ℕ) := Fin n → ℚ_[p.val]

/-- The actions in draft Lemma 8.1 (`lem:avoid`). All tests at the same prime use the
same representation, whose image contains a scalar different from one. -/
structure AdicSystem (G : Type) [Group G] [TopologicalSpace G] where
  /-- Dimension at each prime. -/
  dim : Nat.Primes → ℕ
  /-- The action at each prime. -/
  ρ : ∀ p : Nat.Primes, G →* (AdicSpace p (dim p) →L[ℚ_[p.val]] AdicSpace p (dim p))
  /-- Each action is continuous. -/
  cont : ∀ p, Continuous (ρ p)
  /-- The scalar supplied by the homothety theorem in the manuscript. -/
  scalar : ∀ p, ∃ (b : G) (c : ℚ_[p.val]), c ≠ 1 ∧ ∀ v, ρ p b v = c • v

namespace AdicSystem

variable {G : Type} [Group G] [TopologicalSpace G] (T : AdicSystem G)

/-- A nonzero rational class as in draft Lemma 8.1 (`lem:avoid`) whose cocycle vanishes
on the elements of `E` acting trivially at its prime. -/
def Detected (E : Set G) : Prop :=
  ∃ (p : Nat.Primes) (z : G → AdicSpace p (T.dim p)), Continuous z ∧
    (∀ g h, z (g * h) = z g + T.ρ p g (z h)) ∧
    (¬ ∃ v, ∀ g, z g = T.ρ p g v - v) ∧ ∀ g ∈ E, T.ρ p g = 1 → z g = 0

section Comparison

variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- Comparison of the geometric abelianization of the pointed cover in draft Lemma 9.3
(`lem:fibre`) with the rational Tate spaces used in Lemma 8.1 (`lem:avoid`). -/
structure Comparison (s : G →* B) (D : Subgroup B) [D.Normal] where
  /-- Coordinates in the rational Tate space at each prime. -/
  τ : ∀ p, D → AdicSpace p (T.dim p)
  /-- Each coordinate takes products to sums. -/
  hmul : ∀ p x y, τ p (x * y) = τ p x + τ p y
  /-- Each coordinate is continuous. -/
  cont : ∀ p, Continuous (τ p)
  /-- Conjugation by the section induces the Tate action. -/
  equiv : ∀ p g (x : D), τ p (MulAut.conjNormal (s g) x) = T.ρ p g (τ p x)
  /-- Together the coordinates detect the closed derived subgroup on `D`. -/
  mem_iff : ∀ x : D, (x : B) ∈ (⁅D, D⁆ : Subgroup B).topologicalClosure ↔ ∀ p, τ p x = 0

variable {T} {s : G →* B} {D : Subgroup B} [D.Normal]

/-- The sheet test of draft Lemma 9.3 (`lem:fibre`) at a single element, expressed in
the coordinates of Lemma 8.1 (`lem:avoid`). -/
private theorem Comparison.test_iff (C : T.Comparison s D) (g : G) (b : B)
    (hb : b * (s g)⁻¹ ∈ D) (a : D) :
    s g * ((a : B) * b * (a : B)⁻¹)⁻¹ ∈ (⁅D, D⁆ : Subgroup B).topologicalClosure ↔
      ∀ p, C.τ p ⟨b * (s g)⁻¹, hb⟩ = T.ρ p g (C.τ p a) - C.τ p a := by
  let x : D := ⟨b * (s g)⁻¹, hb⟩
  have he : s g * ((a : B) * b * (a : B)⁻¹)⁻¹ =
      ↑(MulAut.conjNormal (s g) a * (a * x)⁻¹) := by
    simp only [x, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, mul_inv_rev,
      inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [he, C.mem_iff]
  refine forall_congr' fun p => ?_
  rw [← add_left_inj (C.τ p (a * x)), zero_add, ← C.hmul, inv_mul_cancel_right,
    C.equiv, C.hmul, eq_sub_iff_add_eq']
  exact eq_comm

/-- A sheet test in draft Lemma 9.3 (`lem:fibre`) gives a nonzero rational class as in
Lemma 8.1 (`lem:avoid`) if the same conjugator works on `L` but fails somewhere and the
local action has no nonzero fixed vectors. On `E` the conjugator may vary with the element. -/
theorem Comparison.detected (C : T.Comparison s D) (u : G →* B) (hs : Continuous s)
    (hu : Continuous u) (hd : ∀ g, u g * (s g)⁻¹ ∈ D) (L E : Set G) (d : D)
    (hinv : ∀ p (v : AdicSpace p (T.dim p)), (∀ g ∈ L, T.ρ p g v = v) → v = 0)
    (hpass : ∀ g ∈ L, s g * ((d : B) * u g * (d : B)⁻¹)⁻¹ ∈
      (⁅D, D⁆ : Subgroup B).topologicalClosure)
    (hfail : ∃ g, s g * ((d : B) * u g * (d : B)⁻¹)⁻¹ ∉
      (⁅D, D⁆ : Subgroup B).topologicalClosure)
    (hE : ∀ g ∈ E, ∃ a ∈ D, s g * (a * u g * a⁻¹)⁻¹ ∈
      (⁅D, D⁆ : Subgroup B).topologicalClosure) : T.Detected E := by
  let δ (g : G) : D := ⟨u g * (s g)⁻¹, hd g⟩
  have hδ : Continuous δ := (hu.mul hs.inv).subtype_mk hd
  obtain ⟨g₀, h₀⟩ := hfail
  obtain ⟨p, hp⟩ := not_forall.mp (mt (C.test_iff g₀ (u g₀) (hd g₀) d).mpr h₀)
  refine ⟨p, fun g => C.τ p (δ g), (C.cont p).comp hδ, ?_, ?_, ?_⟩
  · intro g h
    have hmul : δ (g * h) = δ g * MulAut.conjNormal (s g) (δ h) := by
      apply Subtype.ext
      simp only [δ, Subgroup.coe_mul, MulAut.conjNormal_apply, map_mul, mul_inv_rev,
        mul_assoc, inv_mul_cancel_left]
    simp only [hmul, C.hmul, C.equiv]
  · rintro ⟨v, hv⟩
    have he : v = C.τ p d := by
      apply sub_eq_zero.mp
      apply hinv p
      intro g hg
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← hv]
      exact (C.test_iff g (u g) (hd g) d).mp (hpass g hg) p
    subst v
    exact hp (hv g₀)
  · intro g hg hρ
    obtain ⟨a, ha, hga⟩ := hE g hg
    simpa [hρ] using (C.test_iff g (u g) (hd g) ⟨a, ha⟩).mp hga p

end Comparison

/-- Restriction to the kernel at one prime in draft Lemma 8.1 (`lem:avoid`).
If the restriction vanished, Sah's lemma would kill the descended class. -/
private theorem exists_ne_zero_on_ker (p : Nat.Primes) (z : G → AdicSpace p (T.dim p))
    (hz : ∀ g h, z (g * h) = z g + T.ρ p g (z h))
    (hn : ¬ ∃ v, ∀ g, z g = T.ρ p g v - v) :
    ∃ g ∈ (T.ρ p).ker, z g ≠ 0 := by
  by_contra! h
  let ρ := T.ρ p
  let σ : Representation ℚ_[p.val] (G ⧸ ρ.ker) (AdicSpace p (T.dim p)) :=
    ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (QuotientGroup.lift ρ.ker ρ le_rfl)
  let w (x : G ⧸ ρ.ker) := Quotient.liftOn' x z fun g k hgk => by
    have he := hz g (g⁻¹ * k)
    rw [mul_inv_cancel_left, h _ (QuotientGroup.leftRel_apply.mp hgk), map_zero, add_zero] at he
    exact he.symm
  have hw : ∀ x y, w (x * y) = w x + σ x (w y) :=
    fun x y => Quotient.inductionOn₂' x y fun g k => hz g k
  obtain ⟨b, c, hc, hb⟩ := T.scalar p
  have hcentral : ∀ x : G ⧸ ρ.ker, x * (b : G ⧸ ρ.ker) = (b : G ⧸ ρ.ker) * x := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change ((g * b : G) : G ⧸ ρ.ker) = ((b * g : G) : G ⧸ ρ.ker)
      apply QuotientGroup.eq_iff_div_mem.mpr
      apply ρ.div_mem_ker_iff.mpr
      rw [map_mul, map_mul]
      apply ContinuousLinearMap.ext
      intro v
      change T.ρ p g (T.ρ p b v) = T.ρ p b (T.ρ p g v)
      rw [hb, hb, map_smul]
  have hscalar : σ (b : G ⧸ ρ.ker) = c • LinearMap.id := LinearMap.ext hb
  obtain ⟨v, hv⟩ := exists_coboundary_of_central_scalar σ w hw hcentral hscalar hc
  exact hn ⟨v, fun g => hv g⟩

/-- The cocycle in draft Lemma 8.1 (`lem:avoid`) is additive on any subgroup acting trivially. -/
private noncomputable def restrictHom (p : Nat.Primes) (z : G → AdicSpace p (T.dim p))
    (hz : ∀ g h, z (g * h) = z g + T.ρ p g (z h)) (S : Subgroup G) (hS : S ≤ (T.ρ p).ker) :
    S →* Multiplicative (AdicSpace p (T.dim p)) :=
  MonoidHom.mk' (fun g : S => Multiplicative.ofAdd (z g)) fun g h => by
    change z ((g : G) * h) = z g + z h
    rw [hz, MonoidHom.mem_ker.mp (hS g.property)]
    rfl

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Restriction to the common kernel in draft Lemma 8.1 (`lem:avoid`, lines 66–71).
Adding the kernel at a different prime preserves nonvanishing. -/
private theorem exists_ne_zero_on_inf (p : Nat.Primes) (z : G → AdicSpace p (T.dim p))
    (hcont : Continuous z) (hz : ∀ g h, z (g * h) = z g + T.ρ p g (z h))
    (hn : ¬ ∃ v, ∀ g, z g = T.ρ p g v - v) (s : Finset Nat.Primes) :
    ∃ g ∈ (T.ρ p).ker ⊓ ⨅ q ∈ s, (T.ρ q).ker, z g ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using T.exists_ne_zero_on_ker p z hz hn
  | @insert q s _ ih =>
    rw [Finset.iInf_insert, inf_left_comm]
    let S := (T.ρ p).ker ⊓ ⨅ r ∈ s, (T.ρ r).ker
    have hSp : S ≤ (T.ρ p).ker := inf_le_left
    by_cases hpq : p = q
    · subst q
      rw [inf_eq_right.mpr hSp]
      exact ih
    have hclosed (r : Nat.Primes) : IsClosed ((T.ρ r).ker : Set G) :=
      (isClosed_singleton (x := 1)).preimage (T.cont r)
    have hS : IsClosed (S : Set G) := by
      simp only [S, Subgroup.coe_inf, Subgroup.coe_iInf]
      exact (hclosed p).inter (isClosed_iInter fun r => isClosed_iInter fun _ => hclosed r)
    let φ := T.restrictHom p z hz S hSp
    have hpow : ∀ g ∈ S, ∀ n : ℕ, z (g ^ n) = n • z g :=
      fun g hg n => congrArg Multiplicative.toAdd (map_pow φ ⟨g, hg⟩ n)
    have hne : p.val ≠ q.val := fun e => hpq (Subtype.ext e)
    obtain ⟨g, hg, hq, hzg⟩ :=
      exists_ne_zero_on_ker_of_ne hne (T.ρ q) (T.cont q) z hcont S hS hpow ih
    exact ⟨g, ⟨hq, hg⟩, hzg⟩

/-- For the finite family of tests in draft Lemma 8.1 (`lem:avoid`, `cutjoint.tex`, lines
51–74), as used in Lemma 9.3 (`lem:fibre`), each test on the common kernel is contained
in a subgroup of infinite index. -/
theorem exists_subgroups {ι : Type} [Finite ι] (E : ι → Set G) (hE : ∀ i, T.Detected (E i)) :
    ∃ H : Subgroup G, ∀ i, ∃ N : Subgroup H,
      ¬ N.FiniteIndex ∧ ∀ g : H, (g : G) ∈ E i → g ∈ N := by
  classical
  let := Fintype.ofFinite ι
  unfold Detected at hE
  choose p z hcont hz hn hvanish using hE
  let s := Finset.univ.image p
  let H := ⨅ q ∈ s, (T.ρ q).ker
  refine ⟨H, fun i => ?_⟩
  have hi : p i ∈ s := Finset.mem_image_of_mem p (Finset.mem_univ i)
  have hH : H ≤ (T.ρ (p i)).ker := iInf₂_le (p i) hi
  let φ := T.restrictHom (p i) (z i) (hz i) H hH
  have hφ : φ ≠ 1 := by
    obtain ⟨g, ⟨_, hg⟩, hzg⟩ :=
      T.exists_ne_zero_on_inf (p i) (z i) (hcont i) (hz i) (hn i) s
    intro h
    exact hzg (congrArg Multiplicative.toAdd (DFunLike.congr_fun h ⟨g, hg⟩))
  refine ⟨φ.ker, fun hfin => ?_, fun g hg => hvanish i g hg (hH g.property)⟩
  have : Infinite φ.range := by
    rw [← SetLike.coe_sort_coe, MonoidHom.coe_range]
    exact (infinite_range_of_ne_one_of_module ℚ_[(p i).val] φ hφ).to_subtype
  exact hfin.index_ne_zero (by rw [Subgroup.index_ker, Nat.card_eq_zero_of_infinite])

end AdicSystem

end SectionConjecture.PartI
