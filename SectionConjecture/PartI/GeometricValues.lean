import Mathlib.Order.KonigLemma
import Mathlib.Data.Nat.Factorization.Induction
import SectionConjecture.PartI.PointKummer
import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.PartI.LocalConstants
import SectionConjecture.PartI.LocalTower

/-!
# Integral Kummer classes for point and graph comparisons

For the tests in draft §8, work with the finite division levels of the
tested maps. Detection of a nonzero local value uses the finite quotients
of the local group. At a local zero the finite sets of torsion witnesses
admit a compatible choice by Kőnig's lemma.
-/

namespace SectionConjecture.PartI

open IsDedekindDomain
open scoped _root_.NumberField

variable {L : Type} [Field L]

/-- The embedding of the chosen global algebraic closure into the geometric completion. -/
noncomputable abbrev localConstantEmbedding [NumberField L] (e : AlgebraicClosure L ≃ₐ[L] Kbar L L)
    (w : HeightOneSpectrum (𝓞 L)) : Kbar L L →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion :=
  ((SAV.Place.finite w).lift L).top.comp e.symm.toAlgHom

/-- The restriction of a local automorphism to the chosen global algebraic closure. -/
noncomputable abbrev localGaloisRestriction [NumberField L] (e : AlgebraicClosure L ≃ₐ[L] Kbar L L)
    (w : HeightOneSpectrum (𝓞 L)) : SAV.GK (SAV.Place.finite w).Completion →* GK L L :=
  e.autCongr.toMonoidHom.comp ((SAV.Place.finite w).lift L).res

/-- The embedding intertwines local automorphisms with their restrictions to the constants. -/
theorem localConstantEmbedding_equivariant [NumberField L] (e : AlgebraicClosure L ≃ₐ[L] Kbar L L)
    (w : HeightOneSpectrum (𝓞 L)) (g : SAV.GK (SAV.Place.finite w).Completion)
    (x : Kbar L L) :
    localConstantEmbedding e w (localGaloisRestriction e w g x) =
      g (localConstantEmbedding e w x) := by
  let f := (SAV.Place.finite w).lift L
  change f.top (e.symm (e (f.res g (e.symm x)))) = g (f.top (e.symm x))
  rw [e.symm_apply_apply]
  exact f.res_spec g (e.symm x)

/-- Transport the values and the argument of a Kummer cocycle along the isomorphism of
the two global algebraic closures. -/
noncomputable abbrev transportKummerCocycle (A : SAV.AbVar L)
    (e : AlgebraicClosure L ≃ₐ[L] Kbar L L) (c : SAV.GK L → A.Point (AlgebraicClosure L)) :
    GK L L → A.Point (Kbar L L) :=
  fun σ ↦ A.map e.toAlgHom (c (e.autCongr.symm σ))

/-- The transported cocycle evaluates at a local restriction by the original localization
map of draft §8, Lemma `lem:avoid`. -/
theorem map_transportKummerCocycle_localRestriction [NumberField L] (A : SAV.AbVar L)
    (e : AlgebraicClosure L ≃ₐ[L] Kbar L L) (w : HeightOneSpectrum (𝓞 L))
    (c : SAV.GK L → A.Point (AlgebraicClosure L)) (g : SAV.GK (SAV.Place.finite w).Completion) :
    A.map (localConstantEmbedding e w) (transportKummerCocycle A e c (localGaloisRestriction e w g)) =
      A.map ((SAV.Place.finite w).lift L).top (c (((SAV.Place.finite w).lift L).res g)) := by
  let f := (SAV.Place.finite w).lift L
  have hcomp : (localConstantEmbedding e w).comp e.toAlgHom = f.top := by
    refine AlgHom.ext fun x ↦ ?_
    change f.top (e.symm (e x)) = f.top x
    rw [e.symm_apply_apply]
  change A.map (localConstantEmbedding e w) (A.map e.toAlgHom
    (c (e.autCongr.symm (e.autCongr (f.res g))))) = A.map f.top (c (f.res g))
  rw [← A.map_comp (localConstantEmbedding e w) e.toAlgHom, hcomp, MulEquiv.symm_apply_apply]

/-- The cocycle identity is preserved by transport to the chosen global algebraic closure. -/
theorem transportKummerCocycle_mul (A : SAV.AbVar L) (e : AlgebraicClosure L ≃ₐ[L] Kbar L L)
    (c : SAV.GK L → A.Point (AlgebraicClosure L))
    (hc : ∀ g h, c (g * h) = c g + A.act g (c h)) (σ τ : GK L L) :
    transportKummerCocycle A e c (σ * τ) =
      transportKummerCocycle A e c σ + A.map σ.toAlgHom (transportKummerCocycle A e c τ) := by
  have hcomp : e.toAlgHom.comp (SAV.galHom L (e.autCongr.symm σ)) = σ.toAlgHom.comp e.toAlgHom := by
    refine AlgHom.ext fun x ↦ ?_
    change e (e.symm (σ (e x))) = σ (e x)
    exact e.apply_symm_apply _
  simp only [transportKummerCocycle, map_mul, hc, map_add, SAV.AbVar.act,
    ← A.map_comp e.toAlgHom (SAV.galHom L (e.autCongr.symm σ)), hcomp,
    A.map_comp σ.toAlgHom e.toAlgHom]

open _root_.ValuationSubring
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers)

/-- Embeddings of the algebraic closure that agree on the base field differ by
an automorphism over that base field. -/
theorem exists_aut_of_agree {L N : Type} [Field L] [Field N]
    (j t : Kbar L L →+* N)
    (h : ∀ a : L, j (algebraMap L (Kbar L L) a) = t (algebraMap L (Kbar L L) a)) :
    ∃ τ : GK L L, ∀ x, j x = t (τ x) := by
  let : Algebra (Kbar L L) N := t.toAlgebra
  let : Algebra L N := (t.comp (algebraMap L (Kbar L L))).toAlgebra
  have : IsScalarTower L (Kbar L L) N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j' : Kbar L L →ₐ[L] N := ⟨j, h⟩
  let e := Normal.algHomEquivAut (E := Kbar L L) L N
  refine ⟨e j', fun x ↦ ?_⟩
  exact (DFunLike.congr_fun (e.symm_apply_apply j') x).symm

/-- If the completion is identified with the local prime field compatibly with the base
embedding, the associated decomposition subgroup is conjugate into the image of the local
absolute Galois group. This transports the local tests of draft Lemma 8.1 (`lem:avoid`). -/
theorem exists_splitConjugacy [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (e : AlgebraicClosure L ≃ₐ[L] Kbar L L) (p : ℕ) [Fact p.Prime] (j : Kbar L L →+* Qpbar p)
    (χ : (SAV.Place.finite w).Completion ≃+* ℚ_[p])
    (hχ : ∀ a : L, j (algebraMap L (Kbar L L) a) =
      algebraMap ℚ_[p] (Qpbar p) (χ (algebraMap L (SAV.Place.finite w).Completion a))) :
    ∃ τ : GK L L, ∀ g ∈ decompositionSubgroup L ((integers (Qpbar p)).comap j),
      τ * g * τ⁻¹ ∈ (localGaloisRestriction e w).range := by
  let v := SAV.Place.finite w
  let β := IsAlgClosure.equivOfEquiv (AlgebraicClosure v.Completion) (Qpbar p) χ
  have hβ (a : v.Completion) : β (algebraMap v.Completion (AlgebraicClosure v.Completion) a) =
      algebraMap ℚ_[p] (Qpbar p) (χ a) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ χ a
  let t := β.toRingHom.comp (localConstantEmbedding e w).toRingHom
  have hbase (a : L) : j (algebraMap L (Kbar L L) a) = t (algebraMap L (Kbar L L) a) := by
    change j (algebraMap L (Kbar L L) a) =
      β ((v.lift L).top (e.symm (algebraMap L (Kbar L L) a)))
    rw [e.symm.commutes, (v.lift L).comm, hβ]
    exact hχ a
  obtain ⟨τ, hτ⟩ := exists_aut_of_agree j t hbase
  let V := (integers (Qpbar p)).comap j
  obtain ⟨k, _, _, ρ, _, _, hρ, hρact⟩ := exists_decomposition_realization ⊤ V p j rfl
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq] at hρ
  refine ⟨τ, fun g hg ↦ ?_⟩
  have hg' : g ∈ ρ.range := hρ.symm ▸ hg
  obtain ⟨s, hs⟩ := hg'
  let s' : GQp p := s.restrictScalars ℚ_[p]
  let q : SAV.GK v.Completion := AlgEquiv.ofRingEquiv (f := (β.trans s'.toRingEquiv).trans β.symm)
    (fun a ↦ β.injective (by
      change β (β.symm (s' (β (algebraMap v.Completion (AlgebraicClosure v.Completion) a)))) =
        β (algebraMap v.Completion (AlgebraicClosure v.Completion) a)
      rw [β.apply_symm_apply, hβ]
      exact s'.commutes _))
  refine ⟨q, AlgEquiv.ext fun x ↦ t.injective ?_⟩
  have hq : t (localGaloisRestriction e w q x) = s' (t x) := by
    change β (localConstantEmbedding e w (localGaloisRestriction e w q x)) =
      s' (β (localConstantEmbedding e w x))
    rw [localConstantEmbedding_equivariant]
    exact β.apply_symm_apply _
  calc
    t (localGaloisRestriction e w q x) = s' (t x) := hq
    _ = s (j (τ.symm x)) := by rw [hτ, τ.apply_symm_apply]; rfl
    _ = j (g (τ.symm x)) := by rw [← hρact, hs]
    _ = t ((τ * g * τ⁻¹) x) := hτ _

end SectionConjecture.PartI

namespace SectionConjecture.PartI

open TauCeti IsDedekindDomain
open scoped _root_.NumberField

/-- A cocycle is a coboundary on a subgroup if it is a coboundary there at
each finite Tate level. The finite nonempty sets of witnesses form an inverse
system, so Kőnig's lemma gives compatible witnesses without surjectivity of
the transition maps. -/
theorem exists_tate_coboundary_of_level {G M : Type} [Group G] [AddCommGroup M]
    (q : ℕ) [Fact q.Prime] [∀ n, Finite (TateModuleLevel q M n)]
    (H : Subgroup G) (ρ : G → M →+ M) (z : G → TateModule q M)
    (h : ∀ n : ℕ, ∃ t : M, q ^ n • t = 0 ∧
      ∀ g ∈ H, (TateModule.proj n (z g)).val = ρ g t - t) :
    ∃ t : TateModule q M, ∀ g ∈ H, z g = TateModule.mapLinearMap (ρ g) t - t := by
  let C (n : ℕ) := {t : TateModuleLevel q M n //
    ∀ g ∈ H, (TateModule.proj n (z g)).val = ρ g t.val - t.val}
  have (n : ℕ) : Finite (C n) := inferInstance
  have (n : ℕ) : Nonempty (C n) := by
    obtain ⟨t, ht, hg⟩ := h n
    exact ⟨⟨⟨t, AddSubgroup.torsionBy.nsmul_iff.mpr ht⟩, hg⟩⟩
  let π {i j : ℕ} (hij : i ≤ j) (t : C j) : C i := by
    refine ⟨⟨q ^ (j - i) • t.val.val, ?_⟩, ?_⟩
    · apply AddSubgroup.torsionBy.nsmul_iff.mpr
      rw [← mul_nsmul, ← pow_add, show j - i + i = j by omega]
      exact AddSubgroup.torsionBy.nsmul_iff.mp t.val.property
    · intro g hg
      change (TateModule.proj i (z g)).val =
        ρ g (q ^ (j - i) • t.val.val) - q ^ (j - i) • t.val.val
      rw [TateModule.coe_proj_eq_pow_sub_nsmul (z g) hij, t.property g hg, map_nsmul, smul_sub]
  have hπ_id ⦃i : ℕ⦄ (a : C i) : π (le_refl i) a = a := by
    apply Subtype.ext
    apply Subtype.ext
    change q ^ (i - i) • a.val.val = a.val.val
    rw [Nat.sub_self, pow_zero, one_nsmul]
  have hπ_comp ⦃i j k : ℕ⦄ (hij : i ≤ j) (hjk : j ≤ k) (a : C k) :
      π hij (π hjk a) = π (hij.trans hjk) a := by
    apply Subtype.ext
    apply Subtype.ext
    change q ^ (j - i) • (q ^ (k - j) • a.val.val) = q ^ (k - i) • a.val.val
    rw [← mul_nsmul, ← pow_add, show (k - j) + (j - i) = k - i by omega]
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite π hπ_id hπ_comp
    (fun _ _ ↦ Set.toFinite _)
  let t := TateModule.mk (fun n ↦ (f n).val) fun n ↦ by
    apply Subtype.ext
    have hn := congrArg (fun a : C n ↦ a.val.val) (hf (Nat.le_succ n))
    change q ^ (n + 1 - n) • (f (n + 1)).val.val = (f n).val.val at hn
    simpa only [tateModuleTransition_apply, Nat.add_sub_cancel_left, pow_one] using hn
  refine ⟨t, fun g hg ↦ TateModule.ext fun n ↦ Subtype.ext ?_⟩
  change (TateModule.proj n (z g)).val = ρ g (f n).val.val - (f n).val.val
  exact (f n).property g hg

/-- At a finite place, a Kummer representative at level `N` is a coboundary with an
`N`-torsion parameter exactly when the point is divisible by `N` over the completion.
This is the finite-level local Kummer comparison used in draft Lemma 8.1 (`lem:avoid`). -/
theorem exists_torsion_coboundary_iff_exists_nsmul_completion {L : Type} [Field L] [NumberField L]
    (A : SAV.AbVar L) (w : HeightOneSpectrum (𝓞 L)) (V : Subgroup (GK L L))
    (φ : Kbar L L →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion)
    (γ : SAV.GK (SAV.Place.finite w).Completion →* GK L L)
    (hγr : γ.range = V)
    (hγ : ∀ g x, φ (γ g x) = g (φ x))
    (y : A.Point (SAV.Place.finite w).Completion) (N : ℕ) (hN : 0 < N)
    (z : GK L L → A.Point (Kbar L L))
    (b : A.Point (AlgebraicClosure (SAV.Place.finite w).Completion))
    (hb : N • b = A.toGeom (SAV.Place.finite w).Completion y)
    (he : ∀ g : SAV.GK (SAV.Place.finite w).Completion, A.act g b - b = A.map φ (z (γ g))) :
    (∃ t : A.Point (Kbar L L), N • t = 0 ∧
      ∀ σ ∈ V, z σ = A.map σ.toAlgHom t - t) ↔
      ∃ x : A.Point (SAV.Place.finite w).Completion, N • x = y := by
  let v := SAV.Place.finite w
  have hact (g : SAV.GK v.Completion) (t : A.Point (Kbar L L)) :
      A.map φ (A.map (γ g).toAlgHom t) = A.act g (A.map φ t) := by
    change A.map φ (A.map (γ g).toAlgHom t) = A.map (SAV.galHom L g) (A.map φ t)
    rw [← A.map_comp φ (γ g).toAlgHom, ← A.map_comp (SAV.galHom L g) φ]
    exact congrArg (fun i ↦ A.map i t) (AlgHom.ext (hγ g))
  constructor
  · rintro ⟨t, hNt, ht⟩
    have hfixed (g : SAV.GK v.Completion) : A.act g (b - A.map φ t) = b - A.map φ t := by
      have hm : γ g ∈ V := by
        rw [← hγr]
        exact ⟨g, rfl⟩
      have hd : A.act g b - b = A.act g (A.map φ t) - A.map φ t := by
        rw [he g, ht _ hm, map_sub, hact]
      rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp hd
    obtain ⟨x, hx⟩ := A.descent _ hfixed
    change A.toGeom v.Completion x = b - A.map φ t at hx
    refine ⟨x, A.map_injective (SAV.toClosure L v.Completion) ?_⟩
    change A.toGeom v.Completion (N • x) = A.toGeom v.Completion y
    rw [map_nsmul, hx, smul_sub, hb, ← map_nsmul, hNt, map_zero, sub_zero]
  · rintro ⟨x, hx⟩
    have hgeom (g : SAV.GK v.Completion) : A.act g (A.toGeom v.Completion x) =
        A.toGeom v.Completion x := by
      change A.map (SAV.galHom L g) (A.map (SAV.toClosure L v.Completion) x) =
        A.map (SAV.toClosure L v.Completion) x
      rw [← A.map_comp (SAV.galHom L g) (SAV.toClosure L v.Completion),
        show (SAV.galHom L g).comp (SAV.toClosure L v.Completion) = SAV.toClosure L v.Completion
          from AlgHom.ext g.commutes]
    have htor : N • (b - A.toGeom v.Completion x) = 0 := by
      rw [smul_sub, hb, ← map_nsmul, hx, sub_self]
    let : IsAlgClosed (Kbar L L) := IsAlgClosure.isAlgClosed L
    obtain ⟨t, ht, hmap⟩ := SAV.PowAPI.desc A hN φ _ htor
    refine ⟨t, ht, fun σ hσ ↦ ?_⟩
    obtain ⟨g, rfl⟩ : σ ∈ γ.range := hγr.symm ▸ hσ
    apply A.map_injective φ
    rw [map_sub, hact, hmap, map_sub, hgeom, ← he g]
    abel

/-- A nonzero local point fails divisibility by some prime power, by the finite
quotient argument of draft Lemma 8.1 (`lem:avoid`). -/
theorem exists_not_dvd_prime_pow_completion {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (A : SAV.AbVar L)
    (x : A.Point (SAV.Place.finite w).Completion) (hx : x ≠ 0) :
    ∃ q : Nat.Primes, ∃ n : ℕ, ¬ ∃ y : A.Point (SAV.Place.finite w).Completion,
      (q.val ^ n) • y = x := by
  by_contra! h
  apply hx
  apply AV.Local.eq_zero_of_forall_nsmul_local (G := A) x
  refine Nat.recOnPrimeCoprime
    (motive := fun m => 0 < m → ∃ y : A.Point (SAV.Place.finite w).Completion, m • y = x)
    (by simp) (fun p n hp _ => h ⟨p, hp⟩ n) ?_
  intro a b ha hb hab hA hB _
  obtain ⟨u, hu⟩ := hA (zero_lt_one.trans ha)
  obtain ⟨v, hv⟩ := hB (zero_lt_one.trans hb)
  have hu' : (a : ℤ) • u = x := by simpa only [natCast_zsmul] using hu
  have hv' : (b : ℤ) • v = x := by simpa only [natCast_zsmul] using hv
  refine ⟨Nat.gcdA a b • v + Nat.gcdB a b • u, ?_⟩
  calc
    (a * b) • (Nat.gcdA a b • v + Nat.gcdB a b • u) =
        ((a : ℤ) * b) • (Nat.gcdA a b • v + Nat.gcdB a b • u) := by
      rw [← Nat.cast_mul, natCast_zsmul]
    _ = ((a : ℤ) * Nat.gcdA a b) • ((b : ℤ) • v) +
        ((b : ℤ) * Nat.gcdB a b) • ((a : ℤ) • u) := by
      simp only [smul_add, ← mul_smul, mul_comm, mul_left_comm, mul_assoc]
    _ = x := by
      rw [hv', hu', ← add_smul, ← Nat.gcd_eq_gcd_ab, hab, Nat.cast_one, one_smul]

variable {L : Type} [Field L] [NumberField L]

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

/-- Finite division-level cocycles of one abelian test in §8 of the draft
(`lem:avoid`). The torsion primes and the levels are independent of the prime
at which the simultaneous logarithm test is applied. -/
structure DivisionTest (A : SAV.AbVar L) where
  /-- Differences of division points. -/
  z : Nat.Primes → ℕ → GK L L → A.Point (Kbar L L)
  /-- At finite level there are locally constant torsion values. -/
  loc : ∀ q n, IsLocallyConstant (z q n)
  /-- The level is killed by the corresponding prime power. -/
  torsion : ∀ q n g, (q.val ^ n) • z q n g = 0
  /-- Multiplication by the prime projects to the preceding level. -/
  step : ∀ q n g, q.val • z q (n + 1) g = z q n g
  /-- Each finite level satisfies the crossed identity. -/
  cocycle : ∀ q n g h, z q n (g * h) = z q n g + A.map g.toAlgHom (z q n h)

namespace DivisionTest

variable {A : SAV.AbVar L} (C : DivisionTest A)

/-- A local value of the test realizes its finite cocycles by Kummer differences.
Only a separate division point at each level is needed. -/
def HasValue (V : Subgroup (GK L L)) (w : HeightOneSpectrum (𝓞 L))
    (y : A.Point (SAV.Place.finite w).Completion) : Prop :=
  let v := SAV.Place.finite w
  ∃ (φ : Kbar L L →ₐ[L] AlgebraicClosure v.Completion) (γ : SAV.GK v.Completion →* GK L L),
    γ.range = V ∧ (∀ g x, φ (γ g x) = g (φ x)) ∧
    ∀ (q : Nat.Primes) (n : ℕ), ∃ b : A.Point (AlgebraicClosure v.Completion),
      (q.val ^ n) • b = A.toGeom v.Completion y ∧
      ∀ g, A.act g b - b = A.map φ (C.z q n (γ g))

/-- The cocycle on the inverse limit of the division levels in draft §8. -/
noncomputable def tate (q : Nat.Primes) (g : GK L L) :
    TateModule q.val (A.Point (Kbar L L)) :=
  TateModule.mk
    (fun n ↦ ⟨C.z q n g, AddSubgroup.torsionBy.nsmul_iff.mpr (C.torsion q n g)⟩)
    fun n ↦ Subtype.ext ((tateModuleTransition_apply q.val _ n _).trans (C.step q n g))

omit [NumberField L] in
/-- Evaluation of the inverse limit cocycle. -/
theorem proj_tate (q : Nat.Primes) (g : GK L L) (n : ℕ) :
    (TateModule.proj n (C.tate q g)).val = C.z q n g := by
  unfold tate
  rw [TateModule.proj_mk]

omit [NumberField L] in
/-- Continuity of the Tate class in draft §8 follows from the finite levels. -/
theorem continuous_tate (q : Nat.Primes) : Continuous (C.tate q) := by
  refine TateModule.continuous_iff.mpr fun n ↦ ?_
  refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
  change IsLocallyConstant (fun g : GK L L ↦ (TateModule.proj n (C.tate q g)).val)
  simp_rw [proj_tate]
  exact C.loc q n

omit [NumberField L] in
/-- The cocycle identity passes to the inverse limit. -/
theorem tate_mul (q : Nat.Primes) (g h : GK L L) :
    C.tate q (g * h) = C.tate q g + TateModule.mapLinearMap (A.map g.toAlgHom) (C.tate q h) := by
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  rw [map_add, AddSubgroup.coe_add]
  change (TateModule.proj n (C.tate q (g * h))).val = (TateModule.proj n (C.tate q g)).val +
    A.map g.toAlgHom (TateModule.proj n (C.tate q h)).val
  simp only [proj_tate, C.cocycle]

/-- Finite coboundaries are exactly the local divisibility conditions in draft §8. -/
theorem coboundary_iff {V : Subgroup (GK L L)}
    {w : HeightOneSpectrum (𝓞 L)} {y : A.Point (SAV.Place.finite w).Completion}
    (hy : C.HasValue V w y) (q : Nat.Primes) (n : ℕ) :
    (∃ t : A.Point (Kbar L L), (q.val ^ n) • t = 0 ∧ ∀ g ∈ V,
      C.z q n g = A.map g.toAlgHom t - t) ↔
      ∃ x : A.Point (SAV.Place.finite w).Completion, (q.val ^ n) • x = y := by
  obtain ⟨φ, γ, hγr, hγ, h⟩ := hy
  obtain ⟨b, hb, he⟩ := h q n
  exact exists_torsion_coboundary_iff_exists_nsmul_completion A w V φ γ hγr hγ y _
    (pow_pos q.property.pos n) (C.z q n) b hb he

/-- A nonzero local value detects a nontrivial integral class in some component
of the full Kummer map (draft Lemma 8.1, `lem:avoid`). -/
theorem exists_not_coboundary {V : Subgroup (GK L L)}
    {w : HeightOneSpectrum (𝓞 L)} {y : A.Point (SAV.Place.finite w).Completion}
    (hy : C.HasValue V w y) (hne : y ≠ 0) :
    ∃ q : Nat.Primes, ¬ ∃ t, ∀ g, C.tate q g = TateModule.mapLinearMap (A.map g.toAlgHom) t - t := by
  obtain ⟨q, n, hn⟩ := exists_not_dvd_prime_pow_completion w A y hne
  refine ⟨q, ?_⟩
  rintro ⟨t, ht⟩
  apply hn
  apply (C.coboundary_iff hy q n).mp
  refine ⟨(TateModule.proj n t).val,
    AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n t).property, fun g _ ↦ ?_⟩
  rw [← proj_tate, ht, map_sub]
  rfl

/-- At a zero of a test in draft §8, all integral Tate components vanish locally.
The separate finite-level division points need not be compatible. -/
theorem local_coboundary_of_zero {V : Subgroup (GK L L)}
    {w : HeightOneSpectrum (𝓞 L)} (hy : C.HasValue V w 0) (q : Nat.Primes) :
    ∃ t, ∀ g ∈ V, C.tate q g = TateModule.mapLinearMap (A.map g.toAlgHom) t - t := by
  have : IsAlgClosed (Kbar L L) := IsAlgClosure.isAlgClosed L
  obtain ⟨r, hr⟩ := AV.tate_card A (Kbar L L) q.val
  have (n : ℕ) : Finite (TateModuleLevel q.val (A.Point (Kbar L L)) n) :=
    Nat.finite_of_card_ne_zero (by rw [hr n]; exact pow_ne_zero _ (pow_ne_zero _ q.property.ne_zero))
  apply exists_tate_coboundary_of_level q.val (V)
    (fun g ↦ A.map g.toAlgHom) (C.tate q)
  intro n
  simp_rw [proj_tate]
  exact (C.coboundary_iff hy q n).mpr ⟨0, smul_zero _⟩

end DivisionTest

end SectionConjecture.PartI
