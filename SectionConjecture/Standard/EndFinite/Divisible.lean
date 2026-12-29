import SectionConjecture.Standard.IsogenyFactor
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division

/-!
# Endomorphisms that kill the `ℓ`-torsion are divisible by `ℓ`

Let `A` and `B` be abelian varieties over an algebraically closed field `k` and `n` an integer
that is invertible in `k`. A represented homomorphism `f : A(k) → B(k)` that kills `A(k)[n]` is
`n • g` for a represented homomorphism `g`. This is the injectivity of
`End(A) / n → End(A[n])` in Mumford, *Abelian Varieties*, §19, Theorem 3.

Multiplication by `n` is finite, étale and surjective (openai/math's `AGp.Good.division`), so its
kernel is étale over `k`, hence reduced. So `f` kills the kernel as a group scheme, and it
factors through the fppf quotient `n : A → A` (`AGp.Hom.factor_quot`). Compare
`IsogenyFactor.exists_comp_eq_nsmul`.
-/

open SAV CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open scoped MonObj

namespace SectionConjecture.Standard.EndFinite

open AV LogBound.Vertical IsogenyFactor

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {A B : AbVar k}

/-- The kernel of multiplication by an integer invertible in `k`, as a fibre product. -/
private abbrev torsion (A : AbVar k) (n : ℕ) : AGp (Sp k) :=
  pullback (n • 𝟙 (model A)) (0 : AGp.trivialGp (Sp k) ⟶ model A)

omit [IsAlgClosed k] in
/-- The kernel of multiplication by an integer invertible in `k` is étale, hence reduced. -/
private theorem isReduced_torsion {n : ℕ} (he : Etale (n • 𝟙 (model A)).alg.hom) :
    IsReduced (torsion A n).alg.X := by
  let z := pullback.snd (n • 𝟙 (model A)) (0 : AGp.trivialGp (Sp k) ⟶ model A)
  have h : Etale z.alg.hom := MorphismProperty.of_isPullback
    (SFT.isPullback_hom (AGp.isPullback_alg (IsPullback.of_hasPullback _ _))) he
  have e : z.alg.hom = (torsion A n).alg.π := (Category.comp_id _).symm.trans z.alg.over
  rw [e] at h
  exact Smooth.isReduced (torsion A n).alg.π

/-- **An endomorphism that kills the `n`-torsion is divisible by `n`**, for `n` invertible in
the algebraically closed field `k`. Mumford, *Abelian Varieties*, §19, proof of Theorem 3. -/
theorem exists_eq_nsmul_of_torsion {f : A.Point k →+ B.Point k} (hf : Represented f) {n : ℕ}
    (hn : (n : k) ≠ 0) (hker : ∀ x, n • x = 0 → f x = 0) :
    ∃ g : A.Point k →+ B.Point k, Represented g ∧ f = n • g := by
  obtain ⟨φ, hφ⟩ := hf
  have := isMonHom_of_points hφ
  obtain ⟨F, hF⟩ := exists_agpHom φ
  obtain ⟨_, he, hs⟩ := (model_abVar A).toGood.division hn
  rw [show (n : (model A).End) = n • 𝟙 (model A) from (nsmul_one n).symm] at he hs
  let i := pullback.fst (n • 𝟙 (model A)) (0 : AGp.trivialGp (Sp k) ⟶ model A)
  have hi : i ≫ (n • 𝟙 (model A)) = 0 := by rw [pullback.condition, comp_zero]
  have hk : i ≫ F = 0 := by
    have := isReduced_torsion he
    apply AGp.alg_injective
    apply SFT.Hom.ext_geom (base k k)
    intro p
    simp only [AGp.alg_pt]
    congr 1
    set z := i.pt (base k k) (((torsion A n).rawEquiv _).symm p)
    have hz : n • z = 0 := by
      have h := AGp.congr_pt hi (((torsion A n).rawEquiv _).symm p)
      simp only [AGp.comp_pt, AGp.nsmul_pt, AGp.id_pt, AGp.zero_pt, AddMonoidHom.comp_apply] at h
      exact h
    obtain ⟨a, ha⟩ := (points A k).surjective z
    rw [← ha, ← map_nsmul] at hz
    have h0 : f a = 0 := hker a ((points A k).injective (hz.trans (map_zero _).symm))
    simp only [AGp.comp_pt, AGp.zero_pt, AddMonoidHom.comp_apply]
    change F.pt _ z = 0
    rw [← ha, pt_points hφ hF, h0, map_zero]
  obtain ⟨U, hU⟩ := AGp.Hom.factor_quot (n • 𝟙 (model A)) F (by
    rw [← pullback.lift_fst (g := (0 : AGp.trivialGp (Sp k) ⟶ model A))
      (kernel.ι (n • 𝟙 (model A))) 0 (by rw [kernel.condition, zero_comp]),
      Category.assoc, hk, comp_zero])
  let g : A.Point k →+ B.Point k :=
    ((points B k).symm.toAddMonoidHom.comp (U.pt (base k k))).comp (points A k).toAddMonoidHom
  have hg (y : A.Point k) : points B k (g y) = U.pt (base k k) (points A k y) := by
    simp [g]
  refine ⟨g, ⟨U.asOver, fun y => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
  · apply ((model B).evalOver (base k k)).injective
    change points B k (g y) = _
    rw [hg]
    exact (AGp.evalOver_asOver U (Additive.toMul y)).symm
  · apply (points B k).injective
    rw [← pt_points hφ hF, AddMonoidHom.nsmul_apply, ← map_nsmul, hg, map_nsmul]
    simpa using (AGp.congr_pt hU (points A k x)).symm

end

end SectionConjecture.Standard.EndFinite
