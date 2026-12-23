import SectionConjecture.AbelianVarieties.Tate
import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist
import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.LogBound.Extension.Models
import SectionConjecture.Standard.EndomorphismOrbit

/-!
# Geometric endomorphisms and the commutant of the Tate representation

For (11.4), commutation extends to algebraic monodromy by polynomial equations.
Given a geometric expansion of the endomorphism, average over the finite group of
permutations of its terms. The invariant sums descend to the original number field.
-/

section
namespace SectionConjecture.Standard

open scoped BigOperators

/-- A fixed vector in the span of a finite permuted family lies in the span of
sums with invariant natural-number weights. This is the averaging step used
for the commutant in (11.4) (`eq:matrix`). -/
theorem mem_span_invariant_weight_sums {k W Γ ι : Type*} [Field k] [CharZero k]
    [AddCommGroup W] [Module k W] [Fintype ι] (j : ι → W) (p : Γ → Equiv.Perm ι)
    (T : Γ → Module.End k W) (hT : ∀ γ i, T γ (j i) = j (p γ i)) {X : W}
    (hX : ∀ γ, T γ X = X) (hspan : X ∈ Submodule.span k (Set.range j)) :
    X ∈ Submodule.span k {x | ∃ c : ι → ℕ, (∀ γ i, c (p γ i) = c i) ∧
      x = ∑ i, c i • j i} := by
  classical
  let S : Submonoid (Equiv.Perm ι) :=
    { carrier := {q | ∃ L : Module.End k W, (∀ i, L (j i) = j (q i)) ∧ L X = X}
      one_mem' := ⟨LinearMap.id, fun _ ↦ rfl, rfl⟩
      mul_mem' := by
        rintro q r ⟨L, hL, hLX⟩ ⟨M, hM, hMX⟩
        refine ⟨L.comp M, fun i ↦ ?_, ?_⟩
        · change L (M (j i)) = j (q (r i))
          rw [hM, hL]
        · change L (M X) = X
          rw [hMX, hLX] }
  let H : Subgroup (Equiv.Perm ι) :=
    { toSubmonoid := S
      inv_mem' := by
        intro q hq
        have h : q ^ (orderOf q - 1) = q⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos q), pow_orderOf_eq_one]
        exact h ▸ S.pow_mem hq _ }
  let g (γ : Γ) : H := ⟨p γ, ⟨T γ, hT γ, hX γ⟩⟩
  let weight (i a : ι) : ℕ := (Finset.univ.filter fun q : H ↦ q.val i = a).card
  have hw (i : ι) (γ : Γ) (a : ι) : weight i (p γ a) = weight i a := by
    simp only [weight, Finset.card_filter]
    refine Fintype.sum_equiv (Equiv.mulLeft (g γ)⁻¹) _ _ fun q ↦ ?_
    change (if q.val i = p γ a then 1 else 0) =
      if (p γ).symm (q.val i) = a then 1 else 0
    rw [Equiv.symm_apply_eq]
  let P := Submodule.span k {x | ∃ c : ι → ℕ, (∀ γ i, c (p γ i) = c i) ∧
    x = ∑ i, c i • j i}
  have havg (i : ι) : (∑ q : H, j (q.val i)) ∈ P := by
    refine Submodule.subset_span ⟨weight i, hw i, ?_⟩
    simpa only [Finset.sum_const, weight] using
      (Finset.sum_fiberwise' Finset.univ (fun q : H ↦ q.val i) j).symm
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  rw [Finsupp.sum_fintype a (fun i (r : k) ↦ r • j i) (fun _ ↦ zero_smul _ _)] at ha
  have hsum (q : H) : ∑ i, a i • j (q.val i) = X := by
    obtain ⟨L, hL, hLX⟩ := q.property
    have h := congrArg L ha
    simpa only [map_sum, LinearMap.map_smul, hL, hLX] using h
  have havgX : (Fintype.card H : k) • X = ∑ i, a i • ∑ q : H, j (q.val i) := by
    calc
      _ = ∑ _q : H, X := by rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      _ = ∑ q : H, ∑ i, a i • j (q.val i) :=
        Finset.sum_congr rfl fun q _ ↦ (hsum q).symm
      _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.smul_sum]
  have hcard : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (P.smul_mem_iff hcard).mp
  rw [havgX]
  exact P.sum_mem fun i _ ↦ P.smul_mem (a i) (havg i)

end SectionConjecture.Standard
end

section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (base model points points_map points_symm base_map)

namespace SectionConjecture.Standard

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (A : SAV.AbVar F) {G : AGp (Sp K)} (a : AGp.Cart (Sp.map (algebraMap F K)) G (model A))

/-- The rational points of a Cartesian model of the base change, expressed as
geometric points of the original abelian variety. -/
def geometricPointEquiv : G.ratPt ≃+ A.Point K :=
  (a.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)).trans (points A K).symm

/-- Endomorphisms of the Cartesian model act additively on the original geometric points. -/
def geometricEnd : G.End →+ AddMonoid.End (A.Point K) where
  toFun f := (geometricPointEquiv A a).toAddMonoidHom.comp
    ((f.pt (Sp.pt (.id K))).comp (geometricPointEquiv A a).symm.toAddMonoidHom)
  map_zero' := by
    ext x
    change geometricPointEquiv A a ((0 : G.End).pt _ ((geometricPointEquiv A a).symm x)) = 0
    rw [AGp.zero_pt, AddMonoidHom.zero_apply, map_zero]
  map_add' f g := by
    ext x
    let y := (geometricPointEquiv A a).symm x
    change geometricPointEquiv A a ((f + g).pt _ y) =
      geometricPointEquiv A a (f.pt _ y) + geometricPointEquiv A a (g.pt _ y)
    rw [AGp.add_pt, AddMonoidHom.add_apply, map_add]

variable {A} in
/-- The semilinear Cartesian arrow induced by an automorphism of the extension field. -/
def galoisTwist (σ : Gal(K/F)) : AGp.Cart (Sp.map σ.toRingHom) G G :=
  a.twist (Sp.map σ.toRingHom) (by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext σ.commutes))

private theorem galoisTwist_hom (σ : Gal(K/F)) :
    (galoisTwist a σ).alg.hom ≫ a.alg.hom = a.alg.hom := a.twist_alg_hom _ _

/-- Lifting a rational point through a semilinear Cartesian arrow corresponds to
applying the Galois automorphism to its coefficients. -/
theorem geometricPointEquiv_liftRat (σ : Gal(K/F)) (x : G.ratPt) :
    geometricPointEquiv A a ((galoisTwist a σ).liftRat x) =
      A.map σ.toAlgHom (geometricPointEquiv A a x) := by
  let e : G.ratPt ≃+ (model A).pt (base F K) :=
    a.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)
  let t := galoisTwist a σ
  have h₁ : (Sp.map σ.toRingHom).pt (Sp.pt (.id K)) = Sp.pt σ.toRingHom := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  have h₂ : (Sp.map (algebraMap F K)).pt (Sp.pt σ.toRingHom) = base F K := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext σ.commutes)
  have he : e (t.liftRat x) = (model A).map σ.toRingHom (base_map σ.toAlgHom) (e x) := by
    calc
      e (t.liftRat x) = a.pt h₂ (t.pt h₁ (t.liftRat x)) := by
        apply AGp.pt.ext
        change a.alg.hom.pt (t.liftRat x).val =
          a.alg.hom.pt (t.alg.hom.pt (t.liftRat x).val)
        rw [← Scheme.pt.pt_comp, galoisTwist_hom A a σ]
      _ = a.pt h₂ (G.map σ.toRingHom (by simp) x) := by
        rw [AGp.Cart.pt_liftRat, AGp.ratMap_sp]
      _ = _ := a.pt_map _ h₂ _ (by simp) (base_map σ.toAlgHom) x
  change (points A K).symm (e (t.liftRat x)) = A.map σ.toAlgHom ((points A K).symm (e x))
  rw [he]
  exact points_symm A σ.toAlgHom (e x)

/-- A commuting square for the semilinear Cartesian arrow gives the Galois
conjugacy relation on geometric endomorphisms. -/
theorem geometricEnd_galois (σ : Gal(K/F)) {f' f : G.End}
    (h : (galoisTwist a σ).Comm (galoisTwist a σ) f' f) (x : A.Point K) :
    geometricEnd A a f' (A.map σ.toAlgHom x) =
      A.map σ.toAlgHom (geometricEnd A a f x) := by
  obtain ⟨y, rfl⟩ := (geometricPointEquiv A a).surjective x
  rw [← geometricPointEquiv_liftRat A a σ y]
  change geometricPointEquiv A a (f'.pt _
      ((geometricPointEquiv A a).symm (geometricPointEquiv A a ((galoisTwist a σ).liftRat y)))) =
    A.map σ.toAlgHom (geometricPointEquiv A a (f.pt _
      ((geometricPointEquiv A a).symm (geometricPointEquiv A a y))))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, h.pt_liftRat,
    geometricPointEquiv_liftRat]

/-- An endomorphism commuting with every semilinear Cartesian arrow descends to
the number field. Its action belongs to the represented endomorphism ring used in
(11.4) (`eq:matrix`). -/
theorem geometricEnd_mem_ring_of_galois [NumberField F] [IsAlgClosed K] (f : G.End)
    (h : ∀ σ : Gal(K/F), (galoisTwist a σ).Comm (galoisTwist a σ) f f) :
    geometricEnd A a f ∈ LogBound.Projection.ring A K := by
  obtain ⟨f₀, hf₀⟩ := SFT.Cart.exists_comm_galois a.alg a.alg f.alg fun σ ↦ by
    refine ⟨(galoisTwist a σ).alg.hom, galoisTwist_hom A a σ,
      (galoisTwist a σ).alg.over, ?_⟩
    rw [← Category.assoc, ← (h σ).alg.eq, Category.assoc, galoisTwist_hom]
  let d := AGp.ofAlg _ _ f₀ (a.desc_isAdditive a hf₀)
  have hd : a.Comm a f d := by
    change a.alg.Comm a.alg f.alg d.alg
    erw [AGp.ofAlg_alg]
    exact hf₀
  change SectionConjecture.AV.Represented (geometricEnd A a f)
  refine ⟨d.asOver, fun x ↦ ?_⟩
  apply ((model A).evalOver (base F K)).injective
  refine Eq.trans ?_ (AGp.evalOver_asOver (s := base F K) d (Additive.toMul x)).symm
  change points A K (geometricEnd A a f x) = d.pt _ (points A K x)
  have hs : (Sp.map (algebraMap F K)).pt (Sp.pt (.id K)) = base F K := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  calc
    points A K (geometricEnd A a f x) =
        a.pt hs (f.pt _ ((geometricPointEquiv A a).symm x)) :=
      (points A K).apply_symm_apply _
    _ = d.pt _ (a.pt hs ((geometricPointEquiv A a).symm x)) :=
      hd.pt hs ((geometricPointEquiv A a).symm x)
    _ = d.pt _ (points A K x) := congrArg (d.pt _) ((a.pt hs).apply_symm_apply _)

end
end SectionConjecture.Standard
end

section
namespace SectionConjecture.Standard

open LogBound.FixedField

noncomputable section

/-- At every prime the rational Tate action respects the ring operations,
as in `LogBound.Kummer.Two.act` at 2. -/
def rationalTateAction {F : Type} [Field F] (A : SAV.AbVar F)
    (K : Type) [Field K] [Algebra F K] (ℓ : ℕ) [Fact ℓ.Prime] :
    AddMonoid.End (A.Point K) →+* Module.End ℚ_[ℓ] (V A K ℓ) :=
  let t : AddMonoid.End (A.Point K) →+*
      Module.End ℤ_[ℓ] (TauCeti.TateModule ℓ (A.Point K)) :=
    { toFun := fun f ↦ TauCeti.TateModule.mapLinearMap f
      map_zero' := by ext x n; rfl
      map_one' := by ext x n; rfl
      map_add' := by intro f g; ext x n; rfl
      map_mul' := by intro f g; ext x n; rfl }
  (Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] (TauCeti.TateModule ℓ (A.Point K))).toRingHom.comp t

variable {F K : Type} [Field F] [Field K] [Algebra F K] (A : SAV.AbVar F)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Multiplication by the Galois action on the left and its inverse on the right. -/
def tateConjugation (σ : Gal(K/F)) : Module.End ℚ_[ℓ] (Module.End ℚ_[ℓ] (V A K ℓ)) where
  toFun X := linear A K ℓ (A.map σ.toAlgHom) * X * linear A K ℓ (A.map σ.symm.toAlgHom)
  map_add' := by intro _ _; rw [mul_add, add_mul]
  map_smul' := by intro _ _; rw [mul_smul_comm, smul_mul_assoc]; rfl

private theorem tate_automorphism_inv (σ : Gal(K/F)) :
    linear A K ℓ (A.map σ.toAlgHom) * linear A K ℓ (A.map σ.symm.toAlgHom) = 1 := by
  let t := rationalTateAction A K ℓ
  let u : AddMonoid.End (A.Point K) := A.map σ.toAlgHom
  let v : AddMonoid.End (A.Point K) := A.map σ.symm.toAlgHom
  change t u * t v = 1
  rw [← map_mul, ← t.map_one]
  congr 1
  refine AddMonoidHom.ext fun x => ?_
  change A.map σ.toAlgHom (A.map σ.symm.toAlgHom x) = x
  rw [← A.map_comp, show σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id F K from
    AlgHom.ext fun t ↦ σ.apply_symm_apply t, A.map_id]

/-- An endomorphism commuting with Galois is fixed by conjugation. -/
theorem tateConjugation_fixed (σ : Gal(K/F)) (X : Module.End ℚ_[ℓ] (V A K ℓ))
    (hX : linear A K ℓ (A.map σ.toAlgHom) * X = X * linear A K ℓ (A.map σ.toAlgHom)) :
    tateConjugation A ℓ σ X = X := by
  change linear A K ℓ (A.map σ.toAlgHom) * X * linear A K ℓ (A.map σ.symm.toAlgHom) = X
  rw [hX, mul_assoc, tate_automorphism_inv, mul_one]

/-- The arithmetic conjugation of a geometric endomorphism induces conjugation
on its rational Tate action. -/
theorem tateConjugation_linear (σ : Gal(K/F)) (f g : AddMonoid.End (A.Point K))
    (h : ∀ x, g (A.map σ.toAlgHom x) = A.map σ.toAlgHom (f x)) :
    tateConjugation A ℓ σ (linear A K ℓ f) = linear A K ℓ g := by
  let t := rationalTateAction A K ℓ
  let u : AddMonoid.End (A.Point K) := A.map σ.toAlgHom
  let v : AddMonoid.End (A.Point K) := A.map σ.symm.toAlgHom
  have he : g * u = u * f := by ext x; exact h x
  change t u * t f * t v = t g
  rw [← map_mul, ← he, map_mul, mul_assoc]
  exact (congrArg (t g * ·) (tate_automorphism_inv A ℓ σ)).trans (mul_one _)

end
end SectionConjecture.Standard
end

section
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.Groups

namespace SectionConjecture.Standard

/-- A matrix commuting with a family of matrices over `K` also commutes with the
`K`-Zariski closure of that family. The commutant in (11.4) (`eq:matrix`) uses
this with the Galois image, and the commuting matrix may be singular. -/
theorem commute_of_mem_zClosureOver_range {K Γ n : Type} [Field K] [Algebra K ℂ]
    [Fintype n] [DecidableEq n] (ρ : Γ → GL n K) (X : Matrix n n K)
    (h : ∀ γ, (ρ γ).val * X = X * (ρ γ).val) {g : GL n ℂ}
    (hg : g ∈ zClosureOver K
      (Set.range fun γ => Matrix.GeneralLinearGroup.map (algebraMap K ℂ) (ρ γ))) :
    g.val * X.map (algebraMap K ℂ) = X.map (algebraMap K ℂ) * g.val := by
  apply Matrix.ext
  intro i j
  let p : MvPolynomial (Bool × n × n) K :=
    (∑ k, MvPolynomial.X (false, i, k) * C (X k j)) -
      (∑ k, C (X i k) * MvPolynomial.X (false, k, j))
  have hp (x : GL n ℂ) : aeval (glEntries x) p =
      (x.val * X.map (algebraMap K ℂ)) i j - (X.map (algebraMap K ℂ) * x.val) i j := by
    simp [p, Matrix.mul_apply]
  have hp_mem : p ∈ GLRelations K
      (Set.range fun γ => Matrix.GeneralLinearGroup.map (algebraMap K ℂ) (ρ γ)) := by
    apply mem_GLRelations.mpr
    rintro _ ⟨γ, rfl⟩
    rw [hp, sub_eq_zero]
    have he := congrArg (fun M : Matrix n n K => M.map (algebraMap K ℂ)) (h γ)
    simp only [Matrix.map_mul] at he
    exact congrArg (fun M : Matrix n n ℂ => M i j) he
  exact sub_eq_zero.mp ((hp g).symm.trans
    (mem_zClosureOver_iff_GLRelations.mp hg p hp_mem))

end SectionConjecture.Standard
end

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (model)
open SectionConjecture.LogBound.FixedField

namespace SectionConjecture.Standard

/-- Average a geometric expansion of the endomorphism over the finite permutations
of the terms. Invariant weighted sums of geometric maps descend by Galois descent.
This is the arithmetic step of the commutant assertion used in (11.4) (`eq:matrix`). -/
theorem mem_span_of_finite_geometric_expansion {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] [IsAlgClosed K] (A : SAV.AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime] (X : Module.End ℚ_[ℓ] (V A K ℓ))
    (hX : ∀ σ : Gal(K/F), linear A K ℓ (A.map σ.toAlgHom) * X =
      X * linear A K ℓ (A.map σ.toAlgHom))
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map (algebraMap F K)) G (model A))
    {ι : Type} [Fintype ι] (f : ι → G.End)
    (hf : ∀ σ : Gal(K/F), ∃ p : Equiv.Perm ι, ∀ i,
      (galoisTwist a σ).Comm (galoisTwist a σ) (f (p i)) (f i))
    (hspan : X ∈ Submodule.span ℚ_[ℓ]
      (Set.range fun i ↦ linear A K ℓ (geometricEnd A a (f i)))) :
    X ∈ Submodule.span ℚ_[ℓ] ((linear A K ℓ) '' (LogBound.Projection.ring A K : Set _)) := by
  classical
  choose p hp using hf
  let j (i : ι) := linear A K ℓ (geometricEnd A a (f i))
  have hinv := mem_span_invariant_weight_sums j p (tateConjugation A ℓ)
    (fun σ i ↦ tateConjugation_linear A ℓ σ _ _ (geometricEnd_galois A a σ (hp σ i)))
    (fun σ ↦ tateConjugation_fixed A ℓ σ X (hX σ)) hspan
  refine Submodule.span_mono ?_ hinv
  rintro _ ⟨c, hc, rfl⟩
  let b := ∑ i, c i • f i
  have hb (σ : Gal(K/F)) : (galoisTwist a σ).Comm (galoisTwist a σ) b b := by
    let d := galoisTwist a σ
    have e : d.liftEnd b = b := by
      have he (i : ι) : d.liftEnd (f i) = f (p σ i) := (hp σ i).liftMap_eq
      unfold b
      rw [map_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (p σ) (fun i ↦ c i • f i))
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_nsmul, he, hc]
    have hm : d.Comm d (d.liftEnd b) b := d.comm_liftMap d b
    rw [e] at hm
    exact hm
  refine ⟨geometricEnd A a b, geometricEnd_mem_ring_of_galois A a b hb, ?_⟩
  change rationalTateAction A K ℓ (geometricEnd A a b) = _
  unfold b
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_nsmul, map_nsmul]; rfl

end SectionConjecture.Standard

open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Arith.Local (stdEmb)
open Matrix

namespace SectionConjecture.Standard

noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [IsAlgClosed K]
  (A : SAV.AbVar F) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- The comparison step of the commutant assertion in Proposition 11.1
(`prop:kummer2`, `eq:matrix`). A map centralizing algebraic monodromy is in the
span of the actions of geometric endomorphisms on the rational Tate module.
No field of definition or Galois stability of the generators is required here.

For this part of the proof of Faltings' theorem (Milne, *Abelian Varieties*, v1.1,
Theorem 19.3), identify the dual Tate module with degree-one étale cohomology. The
inclusion of the Mumford–Tate group in algebraic monodromy in
`MumfordTate.Spec.Claim.Theorem.assembled` reduces the comparison to Hodge
endomorphisms and the algebraization of homomorphisms of abelian varieties
(`MixedTate/AV/HomDesc.lean`). This needs further decomposition. -/
theorem mem_geometric_span_of_monodromy
    (X : Module.End ℚ_[ℓ] (V A K ℓ)) {n : ℕ}
    (b : Module.Basis (Fin n) ℚ_[ℓ] (V A K ℓ))
    (ρ : Gal(K/F) → GL (Fin n) ℚ_[ℓ])
    (hρ : ∀ σ, (ρ σ).val = LinearMap.toMatrix b b (linear A K ℓ (A.map σ.toAlgHom)))
    (hX : letI : Algebra ℚ_[ℓ] ℂ := (stdEmb ℓ).toAlgebra
      let M := (LinearMap.toMatrix b b X).map (algebraMap ℚ_[ℓ] ℂ)
      ∀ g ∈ zClosureOver ℚ_[ℓ]
        (Set.range fun σ ↦ GeneralLinearGroup.map (algebraMap ℚ_[ℓ] ℂ) (ρ σ)),
        g.val * M = M * g.val)
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map (algebraMap F K)) G (model A)) :
    X ∈ Submodule.span ℚ_[ℓ] (Set.range fun f : G.End ↦ linear A K ℓ (geometricEnd A a f)) := by
  sorry

/-- **Geometric commutant in (11.4)** (Proposition 11.1, `prop:kummer2`, `eq:matrix`).
Enlarge a finite family spanning the given endomorphism by the conjugates of
each of its members. They are defined over finite extensions of the base
field, so the resulting family is still finite. -/
theorem exists_geometric_expansion_of_monodromy
    (X : Module.End ℚ_[ℓ] (V A K ℓ)) {n : ℕ}
    (b : Module.Basis (Fin n) ℚ_[ℓ] (V A K ℓ))
    (ρ : Gal(K/F) → GL (Fin n) ℚ_[ℓ])
    (hρ : ∀ σ, (ρ σ).val = LinearMap.toMatrix b b (linear A K ℓ (A.map σ.toAlgHom)))
    (hX : letI : Algebra ℚ_[ℓ] ℂ := (stdEmb ℓ).toAlgebra
      let M := (LinearMap.toMatrix b b X).map (algebraMap ℚ_[ℓ] ℂ)
      ∀ g ∈ zClosureOver ℚ_[ℓ]
        (Set.range fun σ ↦ GeneralLinearGroup.map (algebraMap ℚ_[ℓ] ℂ) (ρ σ)),
        g.val * M = M * g.val)
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map (algebraMap F K)) G (model A)) :
    ∃ (m : ℕ) (f : Fin m → G.End),
      (∀ σ : Gal(K/F), ∃ p : Equiv.Perm (Fin m), ∀ i,
        (galoisTwist a σ).Comm (galoisTwist a σ) (f (p i)) (f i)) ∧
      X ∈ Submodule.span ℚ_[ℓ] (Set.range fun i ↦ linear A K ℓ (geometricEnd A a (f i))) := by
  exact EndomorphismOrbit.finite_family a (galoisTwist a) (galoisTwist_hom A a)
    (LogBound.Vertical.model_abVar A) (fun f ↦ linear A K ℓ (geometricEnd A a f))
    (mem_geometric_span_of_monodromy A ℓ X b ρ hρ hX a)

/-- Faltings' commutant assertion in (11.4), combining passage to algebraic
monodromy with finite averaging and descent. -/
theorem commutant_of_geometric_expansion
    (X : Module.End ℚ_[ℓ] (V A K ℓ))
    (hX : ∀ σ : Gal(K/F), linear A K ℓ (A.map σ.toAlgHom) * X =
      X * linear A K ℓ (A.map σ.toAlgHom)) :
    X ∈ Submodule.span ℚ_[ℓ] ((linear A K ℓ) '' (LogBound.Projection.ring A K : Set _)) := by
  classical
  obtain ⟨r, hr⟩ := AV.tate_card A K ℓ
  have := TauCeti.TateModule.finite_of_natCard hr
  let b := Module.finBasis ℚ_[ℓ] (V A K ℓ)
  let M := LinearMap.toMatrixAlgEquiv b
  let D (σ : Gal(K/F)) := linear A K ℓ (A.map σ.toAlgHom)
  let ρ (σ : Gal(K/F)) : GL _ ℚ_[ℓ] :=
    ⟨M (D σ), M (D σ.symm), (map_mul M _ _).symm.trans
      ((congrArg M (tate_automorphism_inv A ℓ σ)).trans M.map_one),
      (map_mul M _ _).symm.trans
        ((congrArg M (tate_automorphism_inv A ℓ σ.symm)).trans M.map_one)⟩
  let : Algebra ℚ_[ℓ] ℂ := (stdEmb ℓ).toAlgebra
  have hm (σ : Gal(K/F)) : (ρ σ).val * M X = M X * (ρ σ).val :=
    (map_mul M (D σ) X).symm.trans ((congrArg M (hX σ)).trans (map_mul M X (D σ)))
  let a := (model A).cart (Sp.map (algebraMap F K))
  obtain ⟨m, f, hf, hspan⟩ := exists_geometric_expansion_of_monodromy A ℓ X b ρ
    (fun _ ↦ rfl) (fun _ hg ↦ commute_of_mem_zClosureOver_range ρ (M X) hm hg) a
  exact mem_span_of_finite_geometric_expansion A ℓ X hX a f hf hspan

end
end SectionConjecture.Standard
