import SectionConjecture.Standard.HasseNormFunctionField.Cohomology
import SectionConjecture.Standard.HasseNormFunctionField.ConstantResidue
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-!
# The order of a scalar whose factor set splits at a place

Let `N/K` be a finite Galois extension of function fields and let `F ⊆ N` be a cyclic constant
extension of `K`. Suppose that the inflation to `N` of the factor set of `a ∈ Kˣ` for `F/K`
splits on the decomposition group of a place `Q` of `N`. By Hilbert 90 the splitting cochain can
be taken with values in the decomposition field of `Q` over `F`, which is unramified over `F`.
Multiplying along the powers of a generator of the decomposition group in `Gal(F/K)` shows that
the residue degree of `F/K` at `Q` divides the order of `a` (compare J.-P. Serre, *Local fields*,
Chapter XII, §§1–3, and J. Tate, *Global class field theory*, §9.6).
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open TauCeti

section Unramified

variable {k F N : Type} [Field k] [Field F] [Field N] [Algebra k F] [Algebra k N] [Algebra F N]
  [IsScalarTower k F N] [FiniteDimensional F N] [IsGalois F N]

/-- The order at `Q` of an element fixed by the decomposition group of `Q` is divisible by the
ramification index of `Q`. -/
theorem ramificationIdx_dvd_ord (Q : Place k N) {z : N}
    (hz : ∀ σ : Gal(N/F), σ • Q = Q → σ z = z) :
    (Place.ramificationIdx F Q : ℤ) ∣ Q.ord z := by
  let I := MulAction.stabilizer Gal(N/F) Q
  let Z := IntermediateField.fixedField I
  have hI : ∀ τ : Gal(N/Z), τ • Q = Q := fun τ => by
    have : τ.restrictScalars F ∈ I := by
      rw [← IntermediateField.fixingSubgroup_fixedField I,
        IntermediateField.mem_fixingSubgroup_iff]
      exact fun x hx => τ.commutes ⟨x, hx⟩
    exact this
  -- the ramification index over the decomposition field is the one over `F`
  have h1 := Place.ncard_mul_card_stabilizer_eq_finrank (k := k) (F := F) Q
  have h2 := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := F) Q
  have hpos : 0 < {Q' : Place k N | Q'.restrict k F = Q.restrict k F}.ncard :=
    (Set.ncard_pos (Place.finite_setOf_restrict_eq (k' := k) k F (Q.restrict k F))).mpr ⟨Q, rfl⟩
  have h3 : Nat.card I = Q.ramificationIdx F * Q.relativeDegree k F :=
    Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  have h4 := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := Z) Q
  have h5 : {Q' : Place k N | Q'.restrict k Z = Q.restrict k Z} = {Q} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun Q' hQ' => ?_⟩
    obtain ⟨τ, hτ⟩ := Place.exists_smul_eq_of_restrict_eq (F := Z) (Eq.symm hQ')
    rw [← hτ, hI]
  have h6 : Module.finrank Z N = Nat.card I := IntermediateField.finrank_fixedField_eq_card I
  rw [h5, Set.ncard_singleton, one_mul, h6, h3] at h4
  have he : Q.ramificationIdx F = Q.ramificationIdx Z * (Q.restrict k Z).ramificationIdx F :=
    Place.ramificationIdx_restrict_mul (k₁ := k) (F₀ := F) (F₁ := Z) Q
  have hf : Q.relativeDegree k F = Q.relativeDegree k Z * (Q.restrict k Z).relativeDegree k F :=
    Place.relativeDegree_restrict_mul (k₀ := k) (k₁ := k) (F₀ := F) (F₁ := Z) Q
  have hle : Q.relativeDegree k Z ≤ Q.relativeDegree k F := by
    rw [hf]
    exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree k F _)
  have hle' : Q.ramificationIdx F ≤ Q.ramificationIdx Z := by
    have h7 : Q.ramificationIdx F * Q.relativeDegree k Z ≤
        Q.ramificationIdx Z * Q.relativeDegree k Z := by
      rw [h4]
      exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right h7 (Place.one_le_relativeDegree k Z Q)
  have he' : Q.ramificationIdx F = Q.ramificationIdx Z :=
    le_antisymm hle' (Nat.le_of_dvd (Place.ramificationIdx_pos F Q) ⟨_, he⟩)
  have hzZ : z ∈ Z := (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => hz σ hσ
  exact ⟨(Q.restrict k Z).ord (⟨z, hzZ⟩ : Z), by
    rw [he']
    exact Place.ord_algebraMap_restrict (F := Z) k Q ⟨z, hzZ⟩⟩

end Unramified

section Telescope

variable {K F N : Type} [Field K] [Field F] [Field N] [Algebra K F] [Algebra K N] [Algebra F N]
  [IsScalarTower K F N] [Normal K F]

/-- The product of the conjugates of `b s` along the powers of `s` is `a`, if the image of `s` in
the cyclic group is the power of the generator with exponent `m` and has order `d = n / m > 1`. -/
theorem prod_pow_apply_eq (u : Numbering Gal(F/K)) (a : K) (b : Gal(N/K) → N) (s : Gal(N/K))
    {m d : ℕ} (hm : 0 < m) (hd : 1 < d) (hmd : m * d = orderOf u.gen)
    (hs : s.restrictNormal F = u.gen ^ m) (h1 : b 1 = 1) (hsd : b (s ^ d) = 1)
    (h : ∀ i, b (s ^ i) * (s ^ i) (b s) =
      algebraMap K N a ^ u.carry ((s ^ i).restrictNormal F) (s.restrictNormal F) *
        b (s ^ i * s)) :
    ∏ i ∈ Finset.range d, (s ^ i) (b s) = algebraMap K N a := by
  have hpow : ∀ i, (s ^ i).restrictNormal F = u.gen ^ (m * i) := fun i => by
    rw [pow_mul, ← hs]
    exact map_pow (AlgEquiv.restrictNormalHom F) s i
  have hlt : ∀ i < d, m * i + m ≤ orderOf u.gen := fun i hi => by
    rw [← hmd, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  have hpart : ∀ j < d, ∏ i ∈ Finset.range j, (s ^ i) (b s) = b (s ^ j) := by
    intro j
    induction j with
    | zero => intro _; rw [Finset.prod_range_zero, pow_zero, h1]
    | succ j ih =>
      intro hj
      have hj' := hlt _ hj
      rw [Nat.mul_succ] at hj'
      rw [Finset.prod_range_succ, ih (by omega), h, hpow, hs, Numbering.carry,
        u.index_pow (by omega), u.index_pow (by omega), ite_eq_left (by omega), pow_zero, one_mul,
        pow_succ]
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have hn : m * j + m = orderOf u.gen := by rw [← hmd, Nat.mul_succ]
  rw [Finset.prod_range_succ, hpart j (by omega), h, hpow, hs, Numbering.carry]
  have hmj : 0 < m * j := Nat.mul_pos hm (by omega)
  rw [u.index_pow (by omega), u.index_pow (by omega), ite_eq_right (by omega), pow_one, ← pow_succ,
    hsd, mul_one]

end Telescope

section Local

variable {k K F k' N : Type} [Field k] [Field K] [Field F] [Field k'] [Field N]
  [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F] [Algebra k k'] [Algebra k' F]
  [IsScalarTower k k' F] [Algebra k N] [Algebra K N] [Algebra F N] [IsScalarTower k K N]
  [IsScalarTower k F N] [IsScalarTower K F N] [FiniteDimensional K N]

/-- Restriction of places to a normal subextension is equivariant. -/
theorem restrict_smul_eq [Normal K F] (g : Gal(N/K)) (Q : Place k N) :
    have := FiniteDimensional.right K F N
    (g • Q).restrict k F = g.restrictNormal F • Q.restrict k F := by
  have := FiniteDimensional.right K F N
  refine (Place.restrict_eq_iff_exists_ord_eq k F _ _).mpr
    ⟨Q.ramificationIdx F, Place.ramificationIdx_pos F Q, fun f => ?_⟩
  rw [Place.ord_smul, Place.ord_smul, ← Place.ord_algebraMap_restrict k F Q]
  congr 1
  rw [AlgEquiv.symm_apply_eq]
  refine Eq.trans ?_ (AlgEquiv.restrictNormal_commutes g F _)
  rw [AlgEquiv.apply_symm_apply]

variable [FiniteDimensional k k'] [Algebra.IsSeparable k k'] [FiniteDimensional K F]
  [FiniteDimensional F N] [IsGalois K F] [IsGalois K N]

/-- If the inflation to `N` of the factor set of `a` for the constant extension `F/K` splits on
the decomposition group of the place `Q` of `N`, then the residue degree of `F/K` below `Q`
divides the order of `a`. -/
theorem relativeDegree_dvd_ord (hcomp : constantCompositum K k' F = ⊤)
    (u : Numbering Gal(F/K)) (a : Kˣ) (Q : Place k N) (b : Gal(N/K) → N) (hb : ∀ g, b g ≠ 0)
    (h : ∀ g, g • Q = Q → ∀ g', g' • Q = Q → b g * g (b g') =
      algebraMap K N a ^ u.carry (g.restrictNormal F) (g'.restrictNormal F) * b (g * g')) :
    ((Q.restrict k F).relativeDegree k K : ℤ) ∣ ((Q.restrict k F).restrict k K).ord (a : K) := by
  have : IsGalois F N := IsGalois.tower_top_of_isGalois K F N
  set P := Q.restrict k F
  let S := MulAction.stabilizer Gal(F/K) P
  set d := P.relativeDegree k K
  have hSd : Nat.card S = d := card_stabilizer_eq_relativeDegree hcomp P
  obtain hd | hd := (show 1 ≤ d from Place.one_le_relativeDegree k K P).eq_or_lt
  · rw [← hd, Nat.cast_one]
    exact one_dvd _
  -- the power of the generator that fixes `P`
  have hcyc : ∀ g, g ∈ Subgroup.zpowers u.gen := u.mem_zpowers_gen
  have : IsCyclic Gal(F/K) := ⟨u.gen, hcyc⟩
  let : CommGroup Gal(F/K) := IsCyclic.commGroup
  have hm : u.gen ^ S.index ∈ S := S.pow_index_mem u.gen
  have hmd : S.index * d = orderOf u.gen := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hcyc, ← hSd, S.index_mul_card]
  have hm0 : 0 < S.index := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hmd
    exact (orderOf_pos u.gen).ne hmd
  -- it lifts to the decomposition group of `Q`
  obtain ⟨g₀, hg₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) N
    (u.gen ^ S.index)
  have hg₀' : g₀.restrictNormal F = u.gen ^ S.index := hg₀
  obtain ⟨τ, hτ⟩ := Place.exists_smul_eq_of_restrict_eq (F := F) (P := g₀ • Q) (Q := Q) (by
    rw [restrict_smul_eq, hg₀']
    exact hm)
  have hτF : (τ.restrictScalars K).restrictNormal F = 1 := by
    ext x
    apply (algebraMap F N).injective
    exact (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) F x).trans (τ.commutes x)
  have hmul : ∀ g g' : Gal(N/K), (g * g').restrictNormal F =
      g.restrictNormal F * g'.restrictNormal F := map_mul (AlgEquiv.restrictNormalHom F)
  let s := τ.restrictScalars K * g₀
  have hsQ : s • Q = Q := (mul_smul _ _ _).trans hτ
  have hsF : s.restrictNormal F = u.gen ^ S.index := by rw [hmul, hτF, one_mul, hg₀']
  -- make the cochain invariant under the inertia over `F`
  let D := MulAction.stabilizer Gal(N/K) Q
  let I := D ⊓ (AlgEquiv.restrictNormalHom F : Gal(N/K) →* Gal(F/K)).ker
  have hIF : ∀ {i}, i ∈ I → i.restrictNormal F = 1 := fun hi => hi.2
  have hidx : u.index 1 = 0 := by simpa using u.index_pow (orderOf_pos u.gen)
  obtain ⟨b', hb', hI1, hD, -, hinv⟩ := exists_descent D I inf_le_left
    (fun g hg i hi => Subgroup.mem_inf.mpr ⟨D.mul_mem (D.mul_mem (D.inv_mem hg) hi.1) hg, by
      have h2 := (Subgroup.mem_inf.mp hi).2
      rw [MonoidHom.mem_ker] at h2 ⊢
      rw [map_mul, map_mul, h2, mul_one, ← map_mul, inv_mul_cancel, map_one]⟩)
    (fun g g' => algebraMap K N a ^ u.carry (g.restrictNormal F) (g'.restrictNormal F))
    (fun i hi g _ => by
      rw [hIF hi, Numbering.carry, hidx, zero_add, ite_eq_left (u.lt _), pow_zero])
    (fun g _ i hi => by
      rw [hIF hi, Numbering.carry, hidx, add_zero, ite_eq_left (u.lt _), pow_zero])
    b hb (fun g hg g' hg' => h g hg g' hg')
  have hpow : ∀ i, s ^ i ∈ D := fun i => D.pow_mem hsQ i
  have hprod := prod_pow_apply_eq u (a : K) b' s hm0 hd hmd hsF (hI1 1 I.one_mem)
    (hI1 _ (Subgroup.mem_inf.mpr ⟨hpow d, by
      rw [MonoidHom.mem_ker, map_pow]
      change (s.restrictNormal F) ^ d = 1
      rw [hsF, ← pow_mul, hmd, pow_orderOf_eq_one]⟩))
    (fun i => hD _ (hpow i) _ hsQ)
  -- compare orders at `Q`
  have hord : ∀ j, Q.ord (∏ i ∈ Finset.range j, (s ^ i) (b' s)) = j * Q.ord (b' s) := by
    intro j
    induction j with
    | zero => rw [Finset.prod_range_zero, Place.ord_one, Nat.cast_zero, zero_mul]
    | succ j ih =>
      have h1 : Q.ord ((s ^ j) (b' s)) = Q.ord (b' s) := by
        conv_lhs => rw [← show s ^ j • Q = Q from hpow j]
        exact Place.ord_smul_apply (s ^ j) Q (b' s)
      rw [Finset.prod_range_succ, Place.ord_mul _
        (Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero _).mpr (hb' s))
        ((map_ne_zero _).mpr (hb' s)), ih, h1]
      push_cast
      ring
  obtain ⟨c, hc⟩ := ramificationIdx_dvd_ord (F := F) Q (z := b' s) fun σ hσ =>
    hinv s hsQ (σ.restrictScalars K) ⟨hσ, by
      ext x
      apply (algebraMap F N).injective
      exact (AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) F x).trans (σ.commutes x)⟩
  have he : (Q.ramificationIdx F : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.ramificationIdx_pos F Q).ne'
  have hfin := hord d
  rw [hprod, hc, IsScalarTower.algebraMap_apply K F N, Place.ord_algebraMap_restrict k F Q,
    Place.ord_algebraMap_restrict k K, ramificationIdx_eq_one hcomp, Nat.cast_one, one_mul,
    mul_left_comm] at hfin
  exact ⟨c, mul_left_cancel₀ he hfin⟩

end Local

end SectionConjecture.Standard.HasseNorm
