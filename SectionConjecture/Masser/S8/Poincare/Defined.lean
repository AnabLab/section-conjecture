import SectionConjecture.Masser.S8.Poincare.Bridge
import OAI.NumberTheory.ShaAV.AV.Act
import OAI.NumberTheory.ShaAV.AV.Equations
import OAI.NumberTheory.ShaAV.Poincare.Descent
import OAI.NumberTheory.ShaAV.Torus.Instance
import OAI.NumberTheory.ShaAV.Disc.Proof
import OAI.NumberTheory.ShaAV.Smooth.Discharge
import OAI.NumberTheory.ShaAV.Metric.Proof

/-!
# S8b (iii). Fields of definition of abelian subvarieties

If `E` is defined over `ℚ̄`, then `toAV E` is defined over a number field (the field generated
by the coefficients of the equations and of the addition law). By descent (openai/math), every
abelian subvariety is then defined over a number field, so its restriction is again defined
over `ℚ̄` (`isDefinedOverQbar_restrict`). We also translate simplicity (`isSimple_restrict`).
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial OAI.NumberTheory.ShaFiniteness

namespace SectionConjecture.Masser.S8b

noncomputable section

open SectionConjecture.Masser.S8a

variable {σ : Type} [Fintype σ]

attribute [local instance] lo

/-! ## Galois conjugation -/

theorem eval_gal {g : AutC} {F : Amb} (hg : Fixes g F) {τ : Type} {p : MvPolynomial τ ℂ}
    (hp : ∀ m, p.coeff m ∈ F) (v : τ → ℂ) : eval (g ∘ v) p = g (eval v p) := by
  have e : p.map g.toRingHom = p :=
    MvPolynomial.ext _ _ fun m => (coeff_map ..).trans (hg _ (hp m))
  have := map_eval g.toRingHom v p
  rw [e] at this
  exact this.symm

theorem gal_ne_zero (g : AutC) {τ : Type} {u : τ → ℂ} (hu : u ≠ 0) : g ∘ u ≠ 0 := by
  intro h
  apply hu
  funext i
  have := congrFun h i
  simpa using this

omit [Fintype σ] in
theorem mk_smul_eq {u : σ → ℂ} (hu : u ≠ 0) {c : ℂ} (h : c • u ≠ 0) :
    PS.mk (c • u) h = PS.mk u hu :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ h hu).mpr ⟨c, rfl⟩

theorem ncoord_mk_gal (g : AutC) {u : σ → ℂ} (hu : u ≠ 0) :
    ncoord (PS.mk (g ∘ u) (gal_ne_zero g hu)) = g ∘ ncoord (PS.mk u hu) := by
  have hn := (normalized_ncoord (PS.mk u hu)).act g
  rw [← ncoord_mk hn]
  congr 1
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (x := PS.mk u hu) rfl
  have ht : ((PS.mk u hu).rep (first (PS.mk u hu)))⁻¹ * a ≠ 0 :=
    mul_ne_zero (inv_ne_zero (rep_first_ne_zero _)) a.ne_zero
  have hw : ncoord (PS.mk u hu) = (((PS.mk u hu).rep (first (PS.mk u hu)))⁻¹ * a) • u := by
    rw [ncoord_eq_smul, ha, Units.smul_def, smul_smul]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨(g (((PS.mk u hu).rep (first (PS.mk u hu)))⁻¹ * a))⁻¹, ?_⟩
  rw [hw]
  funext i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero g).mpr ht), one_mul]

/-! ## `toAV` is defined over a number field -/

theorem coeff_mem_adjoin {S : Set ℂ} {τ : Type} {p : MvPolynomial τ ℂ}
    (hp : (p.coeffs : Set ℂ) ⊆ S) (m : τ →₀ ℕ) : p.coeff m ∈ IntermediateField.adjoin ℚ S := by
  by_cases h : p.coeff m = 0
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin ℚ S (hp (coeff_mem_coeffs m h))

variable (E : ProjGroup σ) (hE : E.IsAbelian)

theorem exists_defined (hQ : E.IsDefinedOverQbar) :
    ∃ F : Amb, NumberField F ∧ (toAV E hE).Defined F := by
  classical
  obtain ⟨⟨S, hSa, hSh, hScl⟩, -, ⟨J, _, a, b, Fp, hFa, hhom, hcov, hlaw⟩, -⟩ := hQ
  let C : Set ℂ := (⋃ p ∈ S, (p.coeffs : Set ℂ)) ∪ ⋃ q : J × σ, ((Fp q.1 q.2).coeffs : Set ℂ)
  have hCf : C.Finite :=
    (S.finite_toSet.biUnion fun p _ => Finset.finite_toSet _).union
      (Set.finite_iUnion fun q => Finset.finite_toSet _)
  have hCa : ∀ z ∈ C, z ∈ alg := by
    intro z hz
    refine mem_algebraicClosure_iff.mpr ?_
    rcases hz with hz | hz
    · obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hz
      exact hSa p hp m
    · obtain ⟨q, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hz
      exact hFa q.1 q.2 m
  refine ⟨IntermediateField.adjoin ℚ C, numberField_adjoin hCf hCa, ?_⟩
  have hSF : ∀ p ∈ S, ∀ m, p.coeff m ∈ IntermediateField.adjoin ℚ C := fun p hp =>
    coeff_mem_adjoin fun z hz => Or.inl (Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩)
  have hFF : ∀ j i m, (Fp j i).coeff m ∈ IntermediateField.adjoin ℚ C := fun j i =>
    coeff_mem_adjoin fun z hz => Or.inr (Set.mem_iUnion.mpr ⟨(j, i), hz⟩)
  have hrange : Set.range E.ι = PS.zeroLocus (S : Set (MvPolynomial σ ℂ)) := by
    rw [← hScl, hE.closure_eq]
  have hp : (toPV E hE).Defined (IntermediateField.adjoin ℚ C) := by
    refine SAV.PV.defined_of_exists (X := toPV E hE) fun g hg x => ?_
    have hu := (normalized_ncoord (E.ι x)).act g
    have hy : PS.mk _ hu.ne_zero ∈ Set.range E.ι := by
      rw [hrange]
      intro p hp
      obtain ⟨n, hn⟩ := hSh p hp
      have h1 : eval (E.ι x).rep p = 0 := by
        have : E.ι x ∈ PS.zeroLocus (S : Set (MvPolynomial σ ℂ)) := hrange ▸ ⟨x, rfl⟩
        exact this p hp
      rw [← eval_ncoord_eq_zero_iff hn, ncoord_mk hu, eval_gal hg (hSF p hp),
        (eval_ncoord_eq_zero_iff hn _).mpr h1, map_zero]
    obtain ⟨y, hy⟩ := hy
    exact ⟨y, by change ncoord (E.ι y) = _; rw [hy, ncoord_mk hu]⟩
  refine SAV.PV.Defined.up (X := toAV E hE) hp fun g hg x y => ?_
  have hst := hp hg
  have hact : ∀ z : E.G, ncoord (E.ι ((toPV E hE).act g z)) = g ∘ ncoord (E.ι z) :=
    fun z => funext fun i => hst.coord_act z i
  set x' := (toPV E hE).act g x
  set y' := (toPV E hE).act g y
  change (toPV E hE).act g (x + y) = x' + y'
  obtain ⟨j, hj⟩ := hcov x' y'
  let N : E.G → E.G → σ → ℂ := fun p q i =>
    eval (Sum.elim (ncoord (E.ι p)) (ncoord (E.ι q))) (Fp j i)
  have hscale : ∀ p q, N p q = (((E.ι p).rep (first (E.ι p)))⁻¹ ^ a *
      ((E.ι q).rep (first (E.ι q)))⁻¹ ^ b) • fun i =>
        eval (Sum.elim (E.ι p).rep (E.ι q).rep) (Fp j i) := fun p q => by
    funext i
    simp only [N, ncoord_eq_smul, Pi.smul_apply, smul_eq_mul]
    rw [eval_sumElim_smul (hhom j i)]
  have hsc0 : ∀ p q, ((E.ι p).rep (first (E.ι p)))⁻¹ ^ a *
      ((E.ι q).rep (first (E.ι q)))⁻¹ ^ b ≠ 0 := fun p q =>
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (rep_first_ne_zero _)))
      (pow_ne_zero _ (inv_ne_zero (rep_first_ne_zero _)))
  have hlawN : ∀ p q (h : N p q ≠ 0), PS.mk (N p q) h = E.ι (p + q) := by
    intro p q h
    have hV : (fun i => eval (Sum.elim (E.ι p).rep (E.ι q).rep) (Fp j i)) ≠ 0 := by
      intro h0
      apply h
      rw [hscale, h0, smul_zero]
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ h hV).mpr ⟨_, (hscale p q).symm⟩).trans
      (hlaw p q j hV)
  have hgN : N x' y' = g ∘ N x y := by
    have hs : Sum.elim (ncoord (E.ι x')) (ncoord (E.ι y')) =
        g ∘ Sum.elim (ncoord (E.ι x)) (ncoord (E.ι y)) := by
      funext k
      rcases k with k | k <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] <;> exact congrFun (hact _) k
    funext i
    simp only [N, Function.comp_apply]
    rw [hs, eval_gal hg (hFF j i)]
  have hN' : N x' y' ≠ 0 := by
    rw [hscale]
    exact smul_ne_zero (hsc0 _ _) hj
  have hN : N x y ≠ 0 := by
    intro h0
    apply hN'
    rw [hgN, h0]
    funext i
    simp
  apply (toPV E hE).coord_injective
  change ncoord (E.ι _) = ncoord (E.ι _)
  rw [hact, ← hlawN x' y' hN', ← hlawN x y hN]
  simp_rw [hgN]
  exact (ncoord_mk_gal g hN).symm

/-! ## Restrictions are defined over `ℚ̄` -/

theorem goodSubgroup_of {E : ProjGroup σ} {hE : E.IsAbelian} {B : AddSubgroup E.G}
    (hc : IsClosed (E.ι '' B)) (hi : IsIrreducible (E.ι '' B)) : (toAV E hE).GoodSubgroup B :=
  ⟨(isClosed_iff E hE).mpr hc, (isIrreducible_iff E hE).mpr hi⟩

theorem isDefinedOverQbar_restrict {E : ProjGroup σ} (hE : E.IsAbelian)
    (hQ : E.IsDefinedOverQbar) {B : AddSubgroup E.G}
    (hc : IsClosed (E.ι '' B)) (hi : IsIrreducible (E.ι '' B)) :
    (E.restrict B hc hi).IsDefinedOverQbar := by
  classical
  have h := goodSubgroup_of (hE := hE) hc hi
  obtain ⟨F, hF, d⟩ := exists_defined E hE hQ
  obtain ⟨K, hK, -, dK⟩ := h.descends d
  have hp : h.av.toPV.Defined K := fun g hg => (dK hg).toStable
  refine ⟨⟨h.av.toPV.equations, fun p hp' m => ?_, fun p hp' => ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact isAlgebraic_of_mem (hp.coeff_equations hp' m)
  · exact SAV.PV.equations_homogeneous hp'
  · rw [E.range_restrict_ι B hc hi, hc.closure_eq]
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩ p hp'
      obtain ⟨n, hn⟩ := SAV.PV.equations_homogeneous hp'
      rw [← eval_ncoord_eq_zero_iff hn]
      exact SAV.PV.equations_eval hp' ⟨b, hb⟩
    · intro hy
      obtain ⟨⟨b, hb⟩, hx⟩ := SAV.PV.cut_equations (X := h.av.toPV) (normalized_ncoord y)
        fun p hp' => by
          obtain ⟨n, hn⟩ := SAV.PV.equations_homogeneous hp'
          rw [eval_ncoord_eq_zero_iff hn]
          exact hy p hp'
      exact ⟨b, hb, ncoord_injective hx⟩
  · exact hQ.2.1
  · obtain ⟨J, hJ, a, b, F, hP, hh, hne, hrep⟩ := hQ.2.2.1
    exact ⟨J, hJ, a, b, F, hP, hh, fun x y => hne (show B from x).1 (show B from y).1,
      fun x y j h => hrep (show B from x).1 (show B from y).1 j h⟩
  · obtain ⟨d, J, hJ, F, hP, hh, hne, hrep⟩ := hQ.2.2.2
    exact ⟨d, J, hJ, F, hP, hh, fun x => hne (show B from x).1,
      fun x j h => hrep (show B from x).1 j h⟩

/-! ## Simplicity -/

/-- `H` is simple inside `X`: its closed subgroups are finite or `H`. -/
def SimpleIn {X : SAV.AV} (H : AddSubgroup X) : Prop :=
  ∀ J : AddSubgroup X, X.IsClosed J → J ≤ H → (J : Set X).Finite ∨ J = H

theorem isSimple_restrict {E : ProjGroup σ} {hE : E.IsAbelian} {B : AddSubgroup E.G}
    (hc : IsClosed (E.ι '' B)) (hi : IsIrreducible (E.ι '' B))
    (hs : SimpleIn (X := toAV E hE) B) :
    (E.restrict B hc hi).IsSimple := by
  refine ⟨E.restrict_isAbelian B hc hi, fun H ⟨Z, hZ, hHZ⟩ => ?_⟩
  let H' : AddSubgroup B := H
  have hJ : IsClosed (E.ι '' (H'.map B.subtype)) := by
    have : E.ι '' (H'.map B.subtype) = E.ι '' B ∩ Z := by
      rw [← E.range_restrict_ι B hc hi, ← hHZ, AddSubgroup.coe_map, Set.image_image]
      rfl
    rw [this]
    exact hc.inter hZ
  rcases hs _ ((isClosed_iff E hE).mpr hJ) (AddSubgroup.map_subtype_le H') with h | h
  · left
    rw [AddSubgroup.coe_map] at h
    exact h.of_finite_image B.subtype_injective.injOn
  · right
    refine eq_top_iff.mpr fun x _ => ?_
    have : (show B from x).1 ∈ H'.map B.subtype := by
      rw [h]
      exact (show B from x).2
    obtain ⟨y, hy, he⟩ := this
    exact (Subtype.ext he : y = x) ▸ hy

end

end SectionConjecture.Masser.S8b
