import SectionConjecture.Standard.DecompositionFieldLimit
import SectionConjecture.Standard.DecompositionResidue
import SectionConjecture.Standard.ResidueRefinement

/-!
# Refining a valuation at which a constant extension has no norm

Let `W` be a valuation ring of an algebraically closed field `Ω`, of residue characteristic `p`, and
`E` a closed subgroup of its decomposition group in `Gal(Ω/F)`, with fixed field `M`. Let `ω` be a
root of unity of order prime to `p` and prime degree `ℓ ≠ p` over a field `k ⊆ F`, and `a ∈ k`.
Suppose that `a` is no norm from `M(ω)`, that `a y ^ ℓ` is a unit of `W` for some `y ∈ M`, and that
the residue field of `W` has transcendence degree at most one over `𝔽_p`. Then there is a
refinement `W' ≤ W` with residue field algebraic over `𝔽_p` such that `a` is still no norm for the
decomposition group of `W'` in `E` (`exists_refinement`): the residue of `a y ^ ℓ` is no norm in
the function field that is the residue field of `W ∩ M`, and the Hasse norm theorem gives a place.

This is the case of a refinement of type 2 in the proof of Theorem 25 of F. Pop and J. Stix,
arXiv:1111.1354v1, §4.5, p. 17.
-/

namespace SectionConjecture.Standard.ResidueNorm

open IntermediateField CyclicNorm IsLocalRing Finset

/-- The residue field of a valuation ring of an algebraically closed field is algebraically
closed. -/
theorem isAlgClosed_residueField {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω) :
    IsAlgClosed (ResidueField W) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hirr => ?_
  obtain ⟨g, hgf, hdeg, hg⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective (residue W) residue_surjective f) hf
  have hne : (g.map (algebraMap W Ω)).degree ≠ 0 := by
    rw [hg.degree_map, Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
    exact_mod_cast hirr.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hne
  have hint : IsIntegral W x := ⟨g, hg, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨residue W y, ?_⟩
  have hy : g.eval y = 0 := by
    refine (injective_iff_map_eq_zero (algebraMap W Ω)).mp
      (FaithfulSMul.algebraMap_injective W Ω) _ ?_
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hx
  change f.eval _ = 0
  rw [← hgf, Polynomial.eval_map, Polynomial.eval₂_hom, hy, map_zero]

/-- The composite of a valuation ring with a valuation ring of its residue field. -/
def composite {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)
    (w : ValuationSubring (ResidueField W)) : ValuationSubring Ω where
  toSubring := (w.toSubring.comap (residue W)).map W.subtype
  mem_or_inv_mem' x := by
    have key {x : Ω} (hx : x ∈ W) (hxw : residue W ⟨x, hx⟩ ∉ w) : x⁻¹ ∈ W ∧ ∀ hx' : x⁻¹ ∈ W,
        residue W ⟨x⁻¹, hx'⟩ ∈ w := by
      have h0 : residue W ⟨x, hx⟩ ≠ 0 := fun h => hxw (h ▸ zero_mem w)
      have hv : W.valuation x = 1 := by
        refine le_antisymm ((W.valuation_le_one_iff x).mpr hx) (not_lt.mp fun h => h0 ?_)
        exact (mem_nonunits_iff_residue W hx).mp (W.mem_nonunits_iff.mpr h)
      have hx0 : x ≠ 0 := fun h => by simp [h] at hv
      refine ⟨(W.valuation_le_one_iff _).mp (by rw [map_inv₀, hv, inv_one]), fun hx' => ?_⟩
      have h1 : residue W ⟨x⁻¹, hx'⟩ = (residue W ⟨x, hx⟩)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, ← map_one (residue W)]
        exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
      rw [h1]
      exact (w.mem_or_inv_mem _).resolve_left hxw
    rcases W.mem_or_inv_mem x with hx | hx
    · by_cases hxw : residue W ⟨x, hx⟩ ∈ w
      · exact .inl ⟨⟨x, hx⟩, hxw, rfl⟩
      · exact .inr ⟨⟨x⁻¹, (key hx hxw).1⟩, (key hx hxw).2 _, rfl⟩
    · by_cases hxw : residue W ⟨x⁻¹, hx⟩ ∈ w
      · exact .inr ⟨⟨x⁻¹, hx⟩, hxw, rfl⟩
      · have := key hx hxw
        rw [inv_inv] at this
        exact .inl ⟨⟨x, this.1⟩, this.2 _, rfl⟩

section

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω} {w : ValuationSubring (ResidueField W)}

theorem mem_composite {x : Ω} : x ∈ composite W w ↔ ∃ hx : x ∈ W, residue W ⟨x, hx⟩ ∈ w := by
  constructor
  · rintro ⟨⟨y, hy⟩, hyw, rfl⟩
    exact ⟨hy, hyw⟩
  · rintro ⟨hx, hxw⟩
    exact ⟨⟨x, hx⟩, hxw, rfl⟩

theorem mem_nonunits_composite {x : Ω} (hx : x ∈ W) (hxw : residue W ⟨x, hx⟩ ∈ w.nonunits) :
    x ∈ (composite W w).nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hxw ⊢
  rcases eq_or_ne x 0 with h0 | h0
  · exact .inl h0
  refine .inr fun h => ?_
  obtain ⟨hx', hxw'⟩ := mem_composite.mp h
  have h1 : residue W ⟨x, hx⟩ * residue W ⟨x⁻¹, hx'⟩ = 1 := by
    rw [← map_mul, ← map_one (residue W)]
    exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0))
  rcases hxw with h | h
  · rw [h, zero_mul] at h1
    exact zero_ne_one h1
  · rw [← eq_inv_of_mul_eq_one_right h1] at h
    exact h hxw'

end

variable {k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] [IsAlgClosed Ω] [IsGalois F Ω] {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 400000 in
theorem exists_refinement {W : ValuationSubring Ω} (hp : (p : Ω) ∈ W.nonunits)
    [Algebra (ZMod p) (ResidueField W)]
    (halg : ∀ x : ResidueField W, Transcendental (ZMod p) x →
      Algebra.IsAlgebraic (ZMod p)⟮x⟯ (ResidueField W))
    (E : Subgroup Gal(Ω/F)) (hEcl : IsClosed (E : Set Gal(Ω/F)))
    (hE : E ≤ W.decompositionSubgroup F) {ω : Ω} {n ℓ : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n)
    (hω : IsPrimitiveRoot ω n) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdeg : Module.finrank k k⟮ω⟯ = ℓ) {a : k} {y : Ω} (hy : y ∈ fixedField E)
    (hu : W.valuation (algebraMap k Ω a * y ^ ℓ) = 1) (ha : ¬ IsNormAt E ω ℓ (algebraMap k Ω a)) :
    ∃ W' : ValuationSubring Ω, (∀ (x : Ω) (m : ℕ), x - m ∈ W.nonunits → x ∈ W') ∧
      (p : Ω) ∈ W'.nonunits ∧ (∀ x ∈ W', ∃ n, 0 < n ∧ x ^ p ^ n - x ∈ W'.nonunits) ∧
      ¬ IsNormAt (E ⊓ W'.decompositionSubgroup F : Subgroup Gal(Ω/F)) ω ℓ (algebraMap k Ω a) := by
  classical
  let κ := ResidueField W
  let R := residue W
  have : IsAlgClosed κ := isAlgClosed_residueField W
  have hpκ : (p : κ) = 0 := by
    have := (mem_nonunits_iff_residue W (natCast_mem W p)).mp hp
    rwa [← map_natCast R]
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpκ
  have hEW (σ : E) (x : Ω) : σ • x ∈ W ↔ x ∈ W :=
    DecompositionFieldLimit.mem_decompositionSubgroup_iff.mp (hE σ.2) x
  have hEW' (σ : E) (x : Ω) (hx : x ∈ W) : σ • x ∈ W := (hEW σ x).mpr hx
  have hnW := valuation_natCast_eq_one W hp hpn
  have hωW : ω ∈ W := (W.valuation_le_one_iff ω).mp
    (valuation_eq_one_of_pow_eq_one W hn hω.pow_eq_one).le
  have hfaith (σ : E) (h : σ • ω - ω ∈ W.nonunits) : σ • ω = ω :=
    smul_eq_of_sub_mem W hn hnW hω.pow_eq_one σ h
  have hEk (σ : E) (x : k) : σ • algebraMap k Ω x = algebraMap k Ω x := by
    rw [IsScalarTower.algebraMap_apply k F Ω]
    exact (σ : Gal(Ω/F)).commutes _
  have hEF (σ : E) (x : F) : σ • algebraMap F Ω x = algebraMap F Ω x := (σ : Gal(Ω/F)).commutes x
  have hcyc : IsCyclicOn E ω ℓ := isCyclicOn_of_finrank hEk hn hω hℓ hdeg
  set u := algebraMap k Ω a * y ^ ℓ with hudef
  have hyE (σ : E) : σ • y = y := (mem_fixedField_iff E y).mp hy σ σ.2
  have huE (σ : E) : σ • u = u := by rw [hudef, smul_mul', smul_pow', hyE, hEk]
  have huW : u ∈ W := (W.valuation_le_one_iff u).mp hu.le
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hudef, zero_pow hℓ.ne_zero, mul_zero])
  have horb (x : Ω) : (MulAction.orbit E x).Finite :=
    ResidueRefinement.finite_orbit hEF x
  have hnotu : ¬ IsNormAt E ω ℓ u := by
    intro h
    refine ha fun σ hσ => ?_
    obtain ⟨z, hz, hzu⟩ := h σ hσ
    refine ⟨z * y⁻¹, fun τ hτ => ?_, ?_⟩
    · rw [smul_mul', hz τ hτ, smul_inv'', hyE]
    · have h1 (j : ℕ) : σ ^ j • (z * y⁻¹) = σ ^ j • z * y⁻¹ := by
        rw [smul_mul', smul_inv'', hyE]
      simp_rw [h1]
      rw [prod_mul_distrib, hzu, prod_const, card_range, hudef, inv_pow,
        mul_inv_cancel_right₀ (pow_ne_zero _ hy0)]
  have hnotmod : ¬ IsNormMod E ω ℓ W u := fun h =>
    hnotu (h.isNormAt hcyc horb hEW' hp hℓ hℓp huE hu)
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : E, σ • ω ≠ ω := by
    by_contra! h
    exact ha fun σ hσ => absurd (h σ) hσ
  have hcongr {x y : Ω} (hx : x ∈ W) (hy : y ∈ W) : R ⟨x, hx⟩ = R ⟨y, hy⟩ ↔ x - y ∈ W.nonunits :=
    (sub_mem_nonunits_iff W hx hy).symm
  -- the residue field of `W ∩ M`
  let M₀ : Subfield κ :=
    { carrier := {r | ∃ x, ∃ hx : x ∈ W, (∀ σ : E, σ • x = x) ∧ R ⟨x, hx⟩ = r}
      mul_mem' := by
        rintro _ _ ⟨x, hx, hx', rfl⟩ ⟨z, hz, hz', rfl⟩
        exact ⟨x * z, mul_mem hx hz, fun σ => by rw [smul_mul', hx', hz'], rfl⟩
      one_mem' := ⟨1, one_mem W, fun σ => smul_one σ, map_one R⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, hx', rfl⟩ ⟨z, hz, hz', rfl⟩
        exact ⟨x + z, add_mem hx hz, fun σ => by rw [smul_add, hx', hz'], rfl⟩
      zero_mem' := ⟨0, zero_mem W, fun σ => smul_zero σ, map_zero R⟩
      neg_mem' := by
        rintro _ ⟨x, hx, hx', rfl⟩
        exact ⟨-x, neg_mem hx, fun σ => by rw [smul_neg, hx'], rfl⟩
      inv_mem' := by
        rintro _ ⟨x, hx, hx', rfl⟩
        rcases eq_or_ne (R ⟨x, hx⟩) 0 with h0 | h0
        · rw [h0, inv_zero]
          exact ⟨0, zero_mem W, fun σ => smul_zero σ, map_zero R⟩
        have hv : W.valuation x = 1 := by
          refine le_antisymm ((W.valuation_le_one_iff x).mpr hx) (not_lt.mp fun h => h0 ?_)
          exact (mem_nonunits_iff_residue W hx).mp (W.mem_nonunits_iff.mpr h)
        have hx0 : x ≠ 0 := fun h => by simp [h] at hv
        have hxi : x⁻¹ ∈ W := (W.valuation_le_one_iff _).mp (by rw [map_inv₀, hv, inv_one])
        refine ⟨x⁻¹, hxi, fun σ => by rw [smul_inv'', hx'], ?_⟩
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, ← map_one R]
        exact congrArg R (Subtype.ext (inv_mul_cancel₀ hx0)) }
  let Mb : IntermediateField (ZMod p) κ := M₀.toIntermediateField fun c => by
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [map_natCast]
    exact natCast_mem M₀ m
  have hMb {r : κ} : r ∈ Mb ↔ ∃ x, ∃ hx : x ∈ W, (∀ σ : E, σ • x = x) ∧ R ⟨x, hx⟩ = r := Iff.rfl
  -- the action on the residue field
  let red₀ (σ : E) : κ ≃+* κ := MulSemiringAction.toRingEquiv (W.decompositionSubgroup F) κ
    ⟨σ, hE σ.2⟩
  have hred₀ (σ : E) (x : Ω) (hx : x ∈ W) : red₀ σ (R ⟨x, hx⟩) = R ⟨σ • x, hEW' σ x hx⟩ :=
    (ResidueField.residue_smul (R := W) (G := W.decompositionSubgroup F)
      (⟨σ, hE σ.2⟩ : W.decompositionSubgroup F) ⟨x, hx⟩).symm
  let red (σ : E) : κ ≃ₐ[Mb] κ := { red₀ σ with
    commutes' := by
      rintro ⟨r, hr⟩
      obtain ⟨x, hx, hx', rfl⟩ := hMb.mp hr
      refine (hred₀ σ x hx).trans ?_
      exact congrArg R (Subtype.ext (hx' σ)) }
  have hred (σ : E) (x : Ω) (hx : x ∈ W) : red σ • R ⟨x, hx⟩ = R ⟨σ • x, hEW' σ x hx⟩ :=
    hred₀ σ x hx
  have hredpow (σ : E) (j : ℕ) (x : Ω) (hx : x ∈ W) :
      red σ ^ j • R ⟨x, hx⟩ = R ⟨σ ^ j • x, hEW' _ x hx⟩ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, ih, hred]
      exact congrArg R (Subtype.ext (show σ • σ ^ j • x = σ ^ (j + 1) • x by
        rw [pow_succ', mul_smul]))
  set ωb : κ := R ⟨ω, hωW⟩ with hωb
  set ub : κ := R ⟨u, huW⟩ with hub
  have hredω (σ : E) : red σ • ωb = ωb ↔ σ • ω = ω := by
    rw [hωb, hred, hcongr]
    exact ⟨hfaith σ, fun h => by rw [h, sub_self]; exact zero_mem _⟩
  have hprod (σ : E) (z : Ω) (hz : z ∈ W) : ∏ j ∈ range ℓ, red σ ^ j • R ⟨z, hz⟩ =
      R ⟨∏ j ∈ range ℓ, σ ^ j • z, prod_mem fun j _ => hEW' _ z hz⟩ := by
    simp_rw [hredpow]
    rw [← map_prod]
    exact congrArg R (Subtype.ext (by simp))
  have hubM : ub ∈ Mb := hMb.mpr ⟨u, huW, huE, rfl⟩
  have hub0 : ub ≠ 0 := by
    intro h
    have := (mem_nonunits_iff_residue W huW).mpr h
    rw [W.mem_nonunits_iff, hu] at this
    exact this.false
  -- the residue of `u` is transcendental over `𝔽_p`
  have hubtr : Transcendental (ZMod p) ub := by
    intro hub
    obtain ⟨f, hf0, hf⟩ := hub
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
      (ZMod.ringHom_surjective _) f
    refine hnotmod (isNormMod_of_pow_sub_mem hcyc hEW' hp hℓ hωW ?_ hfaith huW huE
      (ResidueRefinement.exists_pow_sub_mem_of_aeval (f := g) hp huW hf0 ?_))
    · refine ⟨n.totient, Nat.totient_pos.mpr hn, ?_⟩
      have h1 : p.Coprime n := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpn
      have h2 : ω ^ p ^ n.totient = ω ^ 1 := by
        have h3 : 1 ≤ p ^ n.totient := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h3).mp (Nat.ModEq.pow_totient h1).symm
        rw [← Nat.sub_add_cancel h3, hc, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
      rw [h2, pow_one, sub_self]
      exact zero_mem _
    · have h1 : Polynomial.aeval u g = ((Polynomial.aeval (⟨u, huW⟩ : W) g : W) : Ω) :=
        (Polynomial.aeval_algebraMap_apply Ω (⟨u, huW⟩ : W) g)
      rw [h1]
      refine (mem_nonunits_iff_residue W (Subtype.prop _)).mpr ?_
      have h2 : Polynomial.aeval ub (g.map (Int.castRingHom (ZMod p))) = Polynomial.eval₂
          ((algebraMap (ZMod p) κ).comp (Int.castRingHom (ZMod p))) ub g := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [← hf]
      refine Eq.trans ?_ h2.symm
      change R (Polynomial.eval₂ (algebraMap ℤ W) ⟨u, huW⟩ g) = _
      rw [Polynomial.hom_eval₂]
      exact congrArg (fun φ => Polynomial.eval₂ φ ub g) (RingHom.ext_int _ _)
  have hnotres : ¬ IsNormAt (κ ≃ₐ[Mb] κ) ωb ℓ ub := by
    intro h
    refine hnotmod fun σ hσ => ?_
    obtain ⟨zb, hzb, hzu⟩ := h (red σ) (fun h => hσ ((hredω σ).mp h))
    obtain ⟨⟨z, hz⟩, rfl⟩ := residue_surjective zb
    refine ⟨z, hz, fun τ hτ => ?_, ?_⟩
    · rw [← hcongr (hEW' τ z hz) hz, ← hred]
      exact hzb _ ((hredω τ).mpr hτ)
    · rw [← hcongr (prod_mem fun j _ => hEW' _ z hz) huW, ← hprod]
      exact hzu
  have hnκ : (n : κ) ≠ 0 := by
    intro h
    have := (mem_nonunits_iff_residue W (natCast_mem W n)).mpr ((map_natCast R n).trans h)
    rw [W.mem_nonunits_iff, hnW] at this
    exact this.false
  have hωbprim : IsPrimitiveRoot ωb n := by
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hωb, ← map_pow, ← map_one R]
      exact congrArg R (Subtype.ext hω.pow_eq_one)
    · rw [hωb, ← map_pow, ← map_one R] at hm
      have h1 : ω ^ m - 1 ∈ W.nonunits := (hcongr (pow_mem hωW m) (one_mem W)).mp hm
      refine hω.dvd_of_pow_eq_one m (eq_one_of_pow_eq_one W hnW ?_ h1)
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hdegb : Module.finrank Mb Mb⟮ωb⟯ = ℓ := by
    let : MulSemiringAction E κ := MulSemiringAction.compHom κ (Subgroup.inclusion hE)
    have hsm (σ : E) (x : Ω) (hx : x ∈ W) : σ • R ⟨x, hx⟩ = R ⟨σ • x, hEW' σ x hx⟩ := hred₀ σ x hx
    have hcycb : IsCyclicOn E ωb ℓ := by
      refine ⟨fun σ => ?_, fun σ => ?_, fun σ τ hσ => ?_⟩
      · obtain ⟨e, he⟩ := hcyc.exists_pow σ
        exact ⟨e, (hsm σ ω hωW).trans ((congrArg R (Subtype.ext he)).trans (map_pow R ⟨ω, hωW⟩ e))⟩
      · exact (hsm _ ω hωW).trans (congrArg R (Subtype.ext (hcyc.pow_smul σ)))
      · obtain ⟨j, hj⟩ := hcyc.exists_smul_eq σ τ fun h =>
          hσ ((hsm _ ω hωW).trans (congrArg R (Subtype.ext h)))
        exact ⟨j, (hsm _ ω hωW).trans ((congrArg R (Subtype.ext hj)).trans (hsm _ ω hωW).symm)⟩
    have hint : IsIntegral k ω := isIntegral_of_isPrimitiveRoot hn hω
    set P := minpoly k ω with hP
    have hPm : P.Monic := minpoly.monic hint
    have hPdeg : P.natDegree = ℓ := by rw [hP, ← adjoin.finrank hint, hdeg]
    have hPlift : P.map (algebraMap k Ω) ∈ Polynomial.lifts W.subtype := by
      rw [(IsAlgClosed.splits (P.map (algebraMap k Ω))).eq_prod_roots_of_monic (hPm.map _)]
      refine multiset_prod_mem _ fun q hq => ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
      have hrn : r ^ n = 1 := by
        have h1 : P ∣ Polynomial.X ^ n - 1 := minpoly.dvd k ω (by simp [hω.pow_eq_one])
        have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
          (Polynomial.map_dvd (algebraMap k Ω) h1) (Polynomial.isRoot_of_mem_roots hr)
        simpa [sub_eq_zero] using h2
      have hrW : r ∈ W := (W.valuation_le_one_iff r).mp (valuation_eq_one_of_pow_eq_one W hn hrn).le
      exact ⟨Polynomial.X - Polynomial.C ⟨r, hrW⟩, by simp⟩
    obtain ⟨Q, hQ, hQdeg, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hPlift (hPm.map _)
    have hQlift : Q.map R ∈ Polynomial.lifts (algebraMap Mb κ) := by
      refine (Polynomial.lifts_iff_coeff_lifts _).mpr fun i => ?_
      refine ⟨⟨_, hMb.mpr ⟨Q.coeff i, (Q.coeff i).2, fun σ => ?_, rfl⟩⟩, ?_⟩
      · have h1 := congrArg (fun q => Polynomial.coeff q i) hQ
        simp only [Polynomial.coeff_map] at h1
        change σ • (W.subtype (Q.coeff i)) = W.subtype (Q.coeff i)
        rw [h1, hEk]
      · exact (Polynomial.coeff_map R i).symm
    obtain ⟨f, hf, hfdeg, hfm⟩ :=
      Polynomial.lifts_and_natDegree_eq_and_monic hQlift (hQm.map _)
    refine IsCyclicOn.finrank_adjoin (G := E) (fun σ x => ?_) hcycb hℓ (σ := σ₀) (fun h => hσ₀ ?_)
      hfm.ne_zero ?_ ?_
    · obtain ⟨v, hv, hv', hvr⟩ := hMb.mp x.2
      change σ • (x : κ) = x
      rw [← hvr]
      exact (hsm σ _ hv).trans (congrArg R (Subtype.ext (hv' σ)))
    · exact (hredω σ₀).mp h
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hf, Polynomial.eval_map]
      change Polynomial.eval₂ R (R ⟨ω, hωW⟩) Q = 0
      rw [Polynomial.eval₂_hom]
      have h1 : Q.eval ⟨ω, hωW⟩ = 0 := by
        refine Subtype.ext ?_
        change W.subtype (Q.eval ⟨ω, hωW⟩) = 0
        rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hQ, Polynomial.eval_map]
        exact minpoly.aeval k ω
      rw [h1, map_zero]
    · rw [hfdeg, hQm.natDegree_map, hQdeg, hPm.natDegree_map, hPdeg]
  obtain ⟨w, hw, hwnorm⟩ := ResidueRefinement.exists_valuation_not_isNormAt halg Mb hubM hubtr hn
    hωbprim hℓ hℓp hdegb hubM hub0 hnotres
  refine ⟨composite W w, fun x m hx => ?_, ?_, fun x hx => ?_, fun hnorm => hwnorm ?_⟩
  · have hxW : x ∈ W := by simpa using add_mem (mem_of_mem_nonunits W hx) (natCast_mem W m)
    refine mem_composite.mpr ⟨hxW, ?_⟩
    have := (hcongr hxW (natCast_mem W m)).mpr hx
    change R ⟨x, hxW⟩ ∈ w
    rw [this]
    exact (map_natCast R m).symm ▸ natCast_mem w m
  · refine mem_nonunits_composite (natCast_mem W p) ?_
    rw [show residue W ⟨(p : Ω), natCast_mem W p⟩ = 0 from (map_natCast R p).trans hpκ]
    exact zero_mem _
  · obtain ⟨hxW, hxw⟩ := mem_composite.mp hx
    obtain ⟨m, hm, hmx⟩ := ResidueRefinement.exists_pow_sub_mem halg hw hxw
    exact ⟨m, hm, mem_nonunits_composite (sub_mem (pow_mem hxW _) hxW) hmx⟩
  -- lift the decomposition group of `w`
  have hlift (g : w.decompositionSubgroup Mb) : ∃ σ : E,
      (σ : Gal(Ω/F)) ∈ (composite W w).decompositionSubgroup F ∧ red σ = g := by
    obtain ⟨ρ, hρW, hρ⟩ := exists_galois_residue_eq (F := fixedField E) W
      ((g : κ ≃ₐ[Mb] κ) : κ ≃+* κ) fun x hx => (g : κ ≃ₐ[Mb] κ).commutes
        ⟨_, hMb.mpr ⟨_, hx, fun σ => (mem_fixedField_iff E _).mp x.2 σ σ.2, rfl⟩⟩
    have hEfix : (fixedField E).fixingSubgroup = E :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨E, hEcl⟩
    have hρE : ρ.restrictScalars F ∈ E := by
      refine hEfix.le ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_)
      exact fun x hx => ρ.commutes ⟨x, hx⟩
    refine ⟨⟨_, hρE⟩, ?_, ?_⟩
    · rw [DecompositionFieldLimit.mem_decompositionSubgroup_iff]
      intro x
      change ρ x ∈ _ ↔ _
      rw [mem_composite, mem_composite]
      constructor
      · rintro ⟨hx, hxw⟩
        have hx' := (hρW x).mp hx
        rw [hρ x hx' hx] at hxw
        exact ⟨hx', (DecompositionFieldLimit.mem_decompositionSubgroup_iff.mp g.2 _).mp hxw⟩
      · rintro ⟨hx, hxw⟩
        refine ⟨(hρW x).mpr hx, ?_⟩
        rw [hρ x hx]
        exact (DecompositionFieldLimit.mem_decompositionSubgroup_iff.mp g.2 _).mpr hxw
    · refine AlgEquiv.ext fun r => ?_
      obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective r
      exact (hred _ x hx).trans (hρ x hx _)
  have hEW₁ : ∀ (σ : (E ⊓ (composite W w).decompositionSubgroup F : Subgroup Gal(Ω/F))),
      ∀ x ∈ W, σ • x ∈ W := fun σ x hx => hEW' ⟨σ, σ.2.1⟩ x hx
  intro g hg
  obtain ⟨σ, hσ, hσg⟩ := hlift g
  have hgσ (z : κ) : g • z = red σ • z := by rw [hσg]; rfl
  have hσω : σ • ω ≠ ω := fun h => hg ((hgσ _).trans ((hredω σ).mpr h))
  let σ' : (E ⊓ (composite W w).decompositionSubgroup F : Subgroup Gal(Ω/F)) := ⟨σ, σ.2, hσ⟩
  obtain ⟨z, hz, hza⟩ := hnorm σ' hσω
  have hσ'pow (j : ℕ) (x : Ω) : σ' ^ j • x = σ ^ j • x := rfl
  have hzu : ∏ j ∈ range ℓ, σ ^ j • (z * y) = u := by
    have h1 (j : ℕ) : σ ^ j • (z * y) = σ' ^ j • z * y := by rw [smul_mul', hyE]; rfl
    simp_rw [h1]
    rw [prod_mul_distrib, hza, prod_const, card_range]
  have hzv : W.valuation (z * y) = 1 := by
    have h1 := congrArg W.valuation hzu
    rw [map_prod, hu] at h1
    simp_rw [valuation_smul W hEW' _ (horb _)] at h1
    rw [prod_const, card_range] at h1
    exact (pow_eq_one_iff_of_nonneg zero_le hℓ.ne_zero).mp h1
  have hzW : z * y ∈ W := (W.valuation_le_one_iff _).mp hzv.le
  refine ⟨R ⟨z * y, hzW⟩, fun h hh => ?_, ?_⟩
  · obtain ⟨τ, hτ, hτh⟩ := hlift h
    have hhτ (z : κ) : h • z = red τ • z := by rw [hτh]; rfl
    have hτω : τ • ω = ω := (hredω τ).mp ((hhτ _).symm.trans hh)
    rw [hhτ, hred]
    refine congrArg R (Subtype.ext ?_)
    have h2 := hz ⟨τ, τ.2, hτ⟩ hτω
    change τ • (z * y) = z * y
    rw [smul_mul', hyE]
    exact congrArg (· * y) h2
  · have h1 (j : ℕ) (z : κ) : g ^ j • z = red σ ^ j • z := by rw [hσg]; rfl
    simp_rw [h1]
    rw [hprod]
    exact congrArg R (Subtype.ext hzu)

end SectionConjecture.Standard.ResidueNorm
