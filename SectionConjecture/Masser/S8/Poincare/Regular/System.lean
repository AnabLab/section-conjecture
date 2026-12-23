import SectionConjecture.Masser.S8.Poincare.Regular.Main
import SectionConjecture.Masser.S8.Poincare.Regular.Dense
import SectionConjecture.Masser.S7.Philippon.Components

/-!
# S8b (v). Regularity of the Poincaré projections: the complete system

With `P₀` representing `f` on `U = {P₀ ≠ 0}` (`good_of_inU`), for an algebraic point
`b ∈ U` the forms `W(x) = A(P₀(x + b), N(P₀(b)))`, built from the addition law `A` and the
negation law `N` over `ℚ̄`, represent `f x = f (x + b) - f b` wherever they do not vanish;
their coefficients are algebraic and their degree does not depend on `b`. Algebraic points
are dense (`exists_isAlgPt_ne`), so the opens `U - b` cover `E`, and finitely many suffice
since `E` is Noetherian. This proves `isAlgHom_projection`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial OAI.NumberTheory.ShaFiniteness

namespace SectionConjecture.Masser.S8b

noncomputable section

variable {σ : Type} [Fintype σ]

/-- A complete system of maps with algebraic coefficients, as data. -/
structure QNeg (E : ProjGroup σ) where
  /-- The index type. -/
  J : Type
  [fintype : Fintype J]
  /-- The degree. -/
  d : ℕ
  /-- The forms. -/
  N : J → σ → MvPolynomial σ ℂ
  isAlg : ∀ j i m, IsAlgebraic ℚ ((N j i).coeff m)
  hom : ∀ j i, (N j i).IsHomogeneous d
  cover : ∀ x : E.G, ∃ j, (fun i => eval (E.ι x).rep (N j i)) ≠ 0
  represents : ∀ x j (h : (fun i => eval (E.ι x).rep (N j i)) ≠ 0), PS.mk _ h = E.ι (-x)

attribute [instance] QNeg.fintype

/-- The negation law over `ℚ̄`. -/
def qneg {E : ProjGroup σ} (hQ : E.IsDefinedOverQbar) : QNeg E :=
  Classical.choice <| by
    obtain ⟨d, J, hJ, N, hN, hh, hc, hr⟩ := hQ.2.2.2
    exact ⟨@QNeg.mk σ _ E J hJ d N hN hh hc hr⟩

namespace QNeg

variable {E : ProjGroup σ} (Ν : QNeg E)

theorem mk_vec {x : E.G} {u : σ → ℂ} {hu : u ≠ 0} (hx : PS.mk u hu = E.ι x) (j : Ν.J)
    (h : (fun i => eval u (Ν.N j i)) ≠ 0) : PS.mk _ h = E.ι (-x) := by
  obtain ⟨s, hs⟩ := PS.exists_rep_eq_smul hx
  have e1 : (fun i => eval (E.ι x).rep (Ν.N j i)) =
      ((s : ℂ) ^ Ν.d) • fun i => eval u (Ν.N j i) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hs, Units.smul_def, eval_smul_of_isHomogeneous (Ν.hom j i)]
  obtain ⟨hne, hmk⟩ := mk_eq_of_smul h (pow_ne_zero _ s.ne_zero) e1
  rw [← hmk]
  exact Ν.represents x j hne

theorem exists_vec_ne {x : E.G} {u : σ → ℂ} {hu : u ≠ 0} (hx : PS.mk u hu = E.ι x) :
    ∃ j, (fun i => eval u (Ν.N j i)) ≠ 0 := by
  obtain ⟨s, hs⟩ := PS.exists_rep_eq_smul hx
  obtain ⟨j, hj⟩ := Ν.cover x
  refine ⟨j, fun h0 => hj ?_⟩
  funext i
  have := congrFun h0 i
  simp only [Pi.zero_apply] at this ⊢
  rw [hs, Units.smul_def, eval_smul_of_isHomogeneous (Ν.hom j i), this, mul_zero]

end QNeg

section System

variable {E : ProjGroup σ} (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
  {H K : AddSubgroup E.G} (hHc : IsClosed (E.ι '' H)) (hHi : IsIrreducible (E.ι '' H))
  (hKc : IsClosed (E.ι '' K)) (hKi : IsIrreducible (E.ι '' K))
  (hHQ : (E.restrict H hHc hHi).IsDefinedOverQbar)
  (hKQ : (E.restrict K hKc hKi).IsDefinedOverQbar)
  (hsup : H ⊔ K = ⊤) {n : ℕ} {f : E.G →+ H}
  (hf : ∀ h ∈ H, ∀ k ∈ K, (f (h + k) : E.G) = n • h)
  {P₀ : σ → MvPolynomial σ ℂ} {e : ℕ} (hPa : ∀ k, P₀ k ∈ polyIn σ alg)
  (hPh : ∀ k, (P₀ k).IsHomogeneous e) (he : 1 ≤ e)

/-- The index of the forms attached to one base point. -/
abbrev Idx (Λ : QLaw E) (Ν : QNeg E) : Type := Λ.J × σ × σ × Ν.J × σ × Λ.J

/-- The forms attached to the base point with algebraic representative `v`. -/
def Ψ (Λ : QLaw E) (Ν : QNeg E) (P₀ : σ → MvPolynomial σ ℂ) (v : σ → ℂ) (ι' : Idx Λ Ν)
    (i : σ) : MvPolynomial σ ℂ :=
  let u₂ : σ → ℂ := fun i => eval (ev P₀ v) (Ν.N ι'.2.2.2.1 i)
  Λ.spec ι'.1 v ι'.2.1 * Λ.pull ι'.1 v (P₀ ι'.2.2.1) * C (u₂ ι'.2.2.2.2.1) *
    bind₁ (fun k => Λ.pull ι'.1 v (P₀ k)) (Λ.spec ι'.2.2.2.2.2 u₂ i)

include hPh in
theorem isHomogeneous_Ψ (Λ : QLaw E) (Ν : QNeg E) (v : σ → ℂ) (ι' : Idx Λ Ν) (i : σ) :
    (Ψ Λ Ν P₀ v ι' i).IsHomogeneous (Λ.a + Λ.a * e + 0 + Λ.a * e * Λ.a) := by
  refine (((Λ.isHomogeneous_spec _ v _).mul (Λ.isHomogeneous_pull _ v (hPh _))).mul
    (isHomogeneous_C _ _)).mul ?_
  rw [← aeval_eq_bind₁]
  exact (Λ.isHomogeneous_spec _ _ i).aeval _ fun k => Λ.isHomogeneous_pull _ v (hPh k)

theorem eval_Ψ (Λ : QLaw E) (Ν : QNeg E) (v w : σ → ℂ) (ι' : Idx Λ Ν) :
    (fun i => eval w (Ψ Λ Ν P₀ v ι' i)) =
      (Λ.vec ι'.1 w v ι'.2.1 * ev P₀ (Λ.vec ι'.1 w v) ι'.2.2.1 *
        (fun i => eval (ev P₀ v) (Ν.N ι'.2.2.2.1 i)) ι'.2.2.2.2.1) •
        Λ.vec ι'.2.2.2.2.2 (ev P₀ (Λ.vec ι'.1 w v))
          (fun i => eval (ev P₀ v) (Ν.N ι'.2.2.2.1 i)) := by
  have hev : ev (fun k => Λ.pull ι'.1 v (P₀ k)) w = ev P₀ (Λ.vec ι'.1 w v) := by
    funext k
    simp only [ev]
    exact Λ.eval_pull' ι'.1 v (P₀ k) w
  funext i
  simp only [Ψ, map_mul, eval_C, Pi.smul_apply, smul_eq_mul, Λ.eval_spec, Λ.eval_pull',
    eval_bind₁_ev, hev, ev, QLaw.vec]

include hPa in
theorem Ψ_mem_polyIn (Λ : QLaw E) (Ν : QNeg E) {v : σ → ℂ} (hv : ∀ k, v k ∈ alg)
    (ι' : Idx Λ Ν) (i : σ) : Ψ Λ Ν P₀ v ι' i ∈ polyIn σ alg := by
  have hu₂ : ∀ i, eval (ev P₀ v) (Ν.N ι'.2.2.2.1 i) ∈ alg := fun i =>
    eval_mem_of_mem_polyIn (mem_polyIn_alg (Ν.isAlg _ i)) fun k =>
      eval_mem_of_mem_polyIn (hPa k) hv
  refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _
    (Λ.spec_mem_polyIn le_rfl _ hv _) (Λ.pull_mem_polyIn le_rfl _ hv (hPa _)))
    (C_mem_polyIn (hu₂ _))) ?_
  exact bind₁_mem_polyIn (Λ.spec_mem_polyIn le_rfl _ hu₂ i) fun k =>
    Λ.pull_mem_polyIn le_rfl _ hv (hPa k)

include hE hQ hHQ hKQ hsup hf hPa hPh he in
/-- The forms attached to an algebraic point `b ∈ U` represent `f` where they are nonzero. -/
theorem mk_Ψ (Λ : QLaw E) (Ν : QNeg E) {x₀ : E.G} (hx₀ : IsGeneric E alg x₀)
    (hgood : Good f P₀ x₀) {b : E.G} (hb : InU P₀ b) {v : σ → ℂ} {hv : v ≠ 0}
    (hvb : PS.mk v hv = E.ι b) (ι' : Idx Λ Ν) (x : E.G)
    (h : (fun i => eval (E.ι x).rep (Ψ Λ Ν P₀ v ι' i)) ≠ 0) :
    PS.mk _ h = E.ι (f x : E.G) := by
  obtain ⟨j, m, l, k, l', j''⟩ := ι'
  have e0 := eval_Ψ (P₀ := P₀) Λ Ν v (E.ι x).rep (j, m, l, k, l', j'')
  have h' := h
  rw [e0] at h'
  have hc := left_ne_zero_of_smul h'
  have hW := right_ne_zero_of_smul h'
  have hm : Λ.vec j (E.ι x).rep v m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hl : ev P₀ (Λ.vec j (E.ι x).rep v) l ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hl' := right_ne_zero_of_mul hc
  have hA : Λ.vec j (E.ι x).rep v ≠ 0 := Function.ne_iff.mpr ⟨m, hm⟩
  have hxb := Λ.mk_vec (PS.mk_rep (E.ι x)) hvb j hA
  have hu₁ : ev P₀ (Λ.vec j (E.ι x).rep v) ≠ 0 := Function.ne_iff.mpr ⟨l, hl⟩
  have hU : InU P₀ (x + b) := by
    obtain ⟨t, ht, htv⟩ := rep_mk_eq_smul hA
    intro h0
    apply hu₁
    rw [← hxb, htv, ev_smul hPh] at h0
    exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ht)
  obtain ⟨_, hgxb⟩ := good_of_inU hE hQ hHc hHi hKc hKi hHQ hKQ hsup hf hPa hPh he hx₀ hgood hU
  obtain ⟨_, hgb⟩ := good_of_inU hE hQ hHc hHi hKc hKi hHQ hKQ hsup hf hPa hPh he hx₀ hgood hb
  obtain ⟨hev1, hm1⟩ := ev_mk hPh hxb hU
  obtain ⟨hev2, hm2⟩ := ev_mk hPh hvb hb
  have hu₂ : (fun i => eval (ev P₀ v) (Ν.N k i)) ≠ 0 := Function.ne_iff.mpr ⟨l', hl'⟩
  have hneg := Ν.mk_vec (hm2.trans hgb) k hu₂
  have hsum := Λ.mk_vec (hm1.trans hgxb) hneg j'' hW
  obtain ⟨_, hmk⟩ := mk_eq_of_smul hW hc e0
  rw [hmk, hsum]
  congr 1
  rw [map_add, AddSubgroup.coe_add]
  abel

include hE hQ hPh in
/-- Every point lies in the domain of the forms attached to some algebraic point of `U`. -/
theorem exists_Ψ_ne {x₀ : E.G} (hgood : Good f P₀ x₀) (x : E.G) :
    ∃ b : E.G, PS.IsAlgPt (E.ι b) ∧ InU P₀ b ∧ InU P₀ (x + b) := by
  obtain ⟨q, d, hqh, hq0, hqU⟩ := exists_form_inU_add hQ hPh hgood.1 x
  obtain ⟨b, hb, hqb⟩ := exists_isAlgPt_ne hE hQ hqh hq0
  exact ⟨b, hb, hqU b hqb⟩

include hPh in
theorem exists_Ψ_ne' (Λ : QLaw E) (Ν : QNeg E) (hG : ∀ z, InU P₀ z → Good f P₀ z) {b : E.G}
    {v : σ → ℂ} {hv : v ≠ 0} (hvb : PS.mk v hv = E.ι b) (hb : InU P₀ b) {x : E.G}
    (hxb : InU P₀ (x + b)) :
    ∃ ι' : Idx Λ Ν, (fun i => eval (E.ι x).rep (Ψ Λ Ν P₀ v ι' i)) ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := Λ.exists_vec_ne (PS.mk_rep (E.ι x)) hvb
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hj
  have hxb' := Λ.mk_vec (PS.mk_rep (E.ι x)) hvb j hj
  obtain ⟨hu₁, hm1⟩ := ev_mk hPh hxb' hxb
  obtain ⟨_, hgxb⟩ := hG _ hxb
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hu₁
  obtain ⟨hev2, hm2⟩ := ev_mk hPh hvb hb
  obtain ⟨_, hgb⟩ := hG _ hb
  obtain ⟨k, hk⟩ := Ν.exists_vec_ne (hm2.trans hgb)
  obtain ⟨l', hl'⟩ := Function.ne_iff.mp hk
  have hneg := Ν.mk_vec (hm2.trans hgb) k hk
  obtain ⟨j'', hj''⟩ := Λ.exists_vec_ne (hm1.trans hgxb) hneg
  refine ⟨(j, m, l, k, l', j''), ?_⟩
  rw [eval_Ψ]
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero hm hl) hl') hj''

end System

/-- **Regularity of the Poincaré projections** (the statement of
`Masser.isAlgHom_projection`): for abelian subvarieties `H, K` of `E` with `H + K = E`, all
defined over `ℚ̄`, the projection `f (h + k) = n h` is given by a complete system of forms
with algebraic coefficients. -/
theorem isAlgHom_projection (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    (H K : AddSubgroup E.G) (hHc : IsClosed (E.ι '' H)) (hHi : IsIrreducible (E.ι '' H))
    (hKc : IsClosed (E.ι '' K)) (hKi : IsIrreducible (E.ι '' K))
    (hHQ : (E.restrict H hHc hHi).IsDefinedOverQbar)
    (hKQ : (E.restrict K hKc hKi).IsDefinedOverQbar)
    (hsup : H ⊔ K = ⊤) (_hinf : Finite ↥(H ⊓ K)) (n : ℕ) (_hn : 0 < n) (f : E.G →+ H)
    (hf : ∀ h ∈ H, ∀ k ∈ K, (f (h + k) : E.G) = n • h) :
    ∃ d : ℕ, E.IsAlgHom (E.restrict H hHc hHi) d f := by
  classical
  have := countable_algField
  obtain ⟨x₀, hx₀⟩ := exists_isGeneric hE hQ alg le_rfl
  obtain ⟨e, P₀, he, hPa', hPh, hne, hmk⟩ :=
    exists_forms_proj hQ hHc hHi hKc hKi hHQ hKQ hsup hf x₀
  have hPa : ∀ k, P₀ k ∈ polyIn σ alg := fun k => mem_polyIn_alg (hPa' k)
  have hgood : Good f P₀ x₀ := ⟨hne, hmk⟩
  have hG : ∀ z, InU P₀ z → Good f P₀ z := fun z hz =>
    good_of_inU hE hQ hHc hHi hKc hKi hHQ hKQ hsup hf hPa hPh he hx₀ hgood hz
  obtain ⟨Λ⟩ : Nonempty (QLaw E) := ⟨qlaw hQ⟩
  obtain ⟨Ν⟩ : Nonempty (QNeg E) := ⟨qneg hQ⟩
  set B := {b : E.G // PS.IsAlgPt (E.ι b) ∧ InU P₀ b}
  choose v hv hva hvb using fun b : B => b.2.1
  let _ : TopologicalSpace E.G := S7b.zariski E
  have : TopologicalSpace.NoetherianSpace E.G := S7b.noetherianSpace_zariski
  have hopen : ∀ b : B, IsOpen {x : E.G | InU P₀ (x + b.1)} := by
    intro b
    have : {x : E.G | InU P₀ (x + b.1)} = (fun x => x + b.1) ⁻¹' (E.ι ⁻¹'
        ⋃ k, {p : PS σ | eval p.rep (P₀ k) ≠ 0}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, InU, ev, Function.ne_iff,
        Pi.zero_apply]
    rw [this]
    exact (S7b.continuous_add_right b.1).isOpen_preimage _ (S7b.continuous_ι.isOpen_preimage _
      (isOpen_iUnion fun k => PS.isOpen_setOf_eval_ne_zero (hPh k)))
  have hcov : Set.univ ⊆ ⋃ b : B, {x : E.G | InU P₀ (x + b.1)} := by
    intro x _
    obtain ⟨b, hb, hbU, hxb⟩ := exists_Ψ_ne hE hQ hPh hgood x
    exact Set.mem_iUnion.mpr ⟨⟨b, hb, hbU⟩, hxb⟩
  obtain ⟨T, hT⟩ := (TopologicalSpace.NoetherianSpace.isCompact Set.univ).elim_finite_subcover
    _ hopen hcov
  refine ⟨Λ.a + Λ.a * e + 0 + Λ.a * e * Λ.a, Σ b : T, Idx Λ Ν, inferInstance,
    fun p i => Ψ Λ Ν P₀ (v p.1.1) p.2 i, fun p i m => ?_, fun p i => isHomogeneous_Ψ hPh _ _ _ _ _,
    fun x => ?_, fun x p h => ?_⟩
  · exact mem_algebraicClosure_iff.mp (mem_polyIn.mp
      (Ψ_mem_polyIn hPa Λ Ν (fun k => mem_algebraicClosure_iff.mpr (hva p.1.1 k)) p.2 i) m)
  · obtain ⟨b, hbT, hxb⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    obtain ⟨ι', hι'⟩ := exists_Ψ_ne' hPh Λ Ν hG (hvb b) b.2.2 hxb
    exact ⟨⟨⟨b, hbT⟩, ι'⟩, hι'⟩
  · exact mk_Ψ hE hQ hHc hHi hKc hKi hHQ hKQ hsup hf hPa hPh he Λ Ν hx₀ hgood (p.1.1.2.2)
      (hvb p.1.1) p.2 x h

end

end SectionConjecture.Masser.S8b
