import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The local criterion of flatness

Let `A` be a Noetherian ring, `I` an ideal, `S` an `A`-algebra such that `S ⧸ I S` is flat over
`A ⧸ I` and `S ⊗ I → S` is injective, and `T` a Noetherian flat `S`-algebra whose Jacobson radical
contains `I T`. Then `T` is flat over `A`; see [Stacks, Tag 00MK].

The two hypotheses are used through a presentation `0 → K → F → S → 0` with `F` free: they say that
`K ⊗ N → F ⊗ N` is injective for `N = A ⧸ I`, hence for all `N` killed by a power of `I`.
-/

open TensorProduct

universe u v

namespace SectionConjecture.Standard.ConnectedFibres

section Snake

variable {A X Y C K F T : Type*} [CommRing A]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup C] [Module A C]
  [AddCommGroup K] [Module A K] [AddCommGroup F] [Module A F] [AddCommGroup T] [Module A T]
  {i : X →ₗ[A] Y} {p : Y →ₗ[A] C} {j : K →ₗ[A] F} {q : F →ₗ[A] T}

/-- The snake lemma for the tensor product of two right exact sequences `X → Y → C → 0` and
`K → F → T → 0`: if `X ⊗ F → Y ⊗ F` and `C ⊗ K → C ⊗ F` are injective, so is `X ⊗ T → Y ⊗ T`. -/
theorem rTensor_injective_of_lTensor_injective (hip : Function.Exact i p)
    (hp : Function.Surjective p) (hjq : Function.Exact j q)
    (hq : Function.Surjective q)
    (h1 : Function.Injective (i.rTensor F)) (h2 : Function.Injective (j.lTensor C)) :
    Function.Injective (i.rTensor T) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective X hq x
  have e1 : q.lTensor Y (i.rTensor F x) = 0 := by
    rw [← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  obtain ⟨k, hk⟩ := (lTensor_exact Y hjq hq _).mp e1
  have e2 : j.lTensor C (p.rTensor K k) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hk]
    exact (rTensor_exact F hip hp).apply_apply_eq_zero x
  obtain ⟨k, rfl⟩ := (rTensor_exact K hip hp _).mp (h2 (e2.trans (map_zero _).symm))
  have e3 : j.lTensor X k = x := h1 (by
    rw [← hk, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor])
  rw [← e3]
  exact (lTensor_exact X hjq hq).apply_apply_eq_zero k

/-- The snake lemma with the two sequences exchanged. -/
theorem lTensor_injective_of_rTensor_injective (hip : Function.Exact i p)
    (hp : Function.Surjective p) (hjq : Function.Exact j q)
    (hq : Function.Surjective q)
    (h1 : Function.Injective (j.lTensor Y)) (h2 : Function.Injective (i.rTensor T)) :
    Function.Injective (j.lTensor C) := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj] at h1 ⊢
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj] at h2
  exact rTensor_injective_of_lTensor_injective hjq hq hip hp h1 h2

/-- If `N ⊗ K → N ⊗ F` is injective for `N = X` and `N = C`, then also for `N = Y`. -/
theorem lTensor_injective_of_exact (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) [Module.Flat A F]
    (h1 : Function.Injective (j.lTensor X)) (h2 : Function.Injective (j.lTensor C)) :
    Function.Injective (j.lTensor Y) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have e1 : j.lTensor C (p.rTensor K x) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hx, map_zero]
  obtain ⟨x, rfl⟩ := (rTensor_exact K hip hp _).mp (h2 (e1.trans (map_zero _).symm))
  have e2 : j.lTensor X x = 0 := Module.Flat.rTensor_preserves_injective_linearMap (M := F) i hi (by
    rw [map_zero, ← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor])
  rw [h1 (e2.trans (map_zero _).symm), map_zero]

end Snake

section Cancel

variable {R C Q N F M : Type*} [CommRing R] [CommRing C] [Algebra R C]
  [AddCommGroup Q] [Module C Q] [Module R Q] [IsScalarTower R C Q]
  [AddCommGroup N] [AddCommGroup F] [AddCommGroup M] [Module R N] [Module R F] [Module R M]

/-- `Q ⊗ N → Q ⊗ F` is injective if it is so after writing `Q ⊗[R] -` as `Q ⊗[C] (C ⊗[R] -)`. -/
theorem lTensor_injective_of_baseChange (f : N →ₗ[R] F)
    (h : Function.Injective ((f.baseChange C).lTensor Q)) : Function.Injective (f.lTensor Q) := by
  have h5 (x : Q ⊗[C] (C ⊗[R] N)) :
      AlgebraTensorModule.cancelBaseChange R C C Q F ((f.baseChange C).lTensor Q x) =
        f.lTensor Q (AlgebraTensorModule.cancelBaseChange R C C Q N x) := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul q y =>
      induction y with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul c n => simp
  intro x y hxy
  obtain ⟨x, rfl⟩ := (AlgebraTensorModule.cancelBaseChange R C C Q N).surjective x
  obtain ⟨y, rfl⟩ := (AlgebraTensorModule.cancelBaseChange R C C Q N).surjective y
  rw [← h5, ← h5] at hxy
  rw [h ((AlgebraTensorModule.cancelBaseChange R C C Q F).injective hxy)]

/-- Injectivity of `S ⊗ N → S ⊗ F` passes to flat `S`-modules. -/
theorem lTensor_injective_of_flat [Module.Flat C Q] (f : N →ₗ[R] F)
    (h : Function.Injective (f.lTensor C)) : Function.Injective (f.lTensor Q) :=
  lTensor_injective_of_baseChange (C := C) f
    (Module.Flat.lTensor_preserves_injective_linearMap (M := Q) (f.baseChange C) h)

/-- An exact sequence `0 → N → F → M → 0` stays exact after `Q ⊗ -` if `Q` is a module over an
algebra `C` with `C ⊗ N → C ⊗ F` injective over which `M` becomes flat. -/
theorem lTensor_injective_of_flat_baseChange (f : N →ₗ[R] F) (g : F →ₗ[R] M)
    (hf : Function.Injective (f.lTensor C)) (hg : Function.Surjective g) (h : Function.Exact f g)
    [Module.Flat C (C ⊗[R] M)] : Function.Injective (f.lTensor Q) :=
  lTensor_injective_of_baseChange (C := C) f
    (LinearMap.lTensor_injective_of_exact_of_flat (g.baseChange C)
      (LinearMap.lTensor_surjective C hg) (f.baseChange C) hf (lTensor_exact C h hg) Q)

end Cancel

section Criterion

variable {A : Type u} [CommRing A] {K F M : Type u} [AddCommGroup K] [Module A K]
  [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M]
  {j : K →ₗ[A] F} {q : F →ₗ[A] M}

/-- If `K ⊗ N → F ⊗ N` is injective for `N = A ⧸ I` and `M ⧸ I M` is flat over `A ⧸ I`, then it is
injective for all `N` killed by a power of `I`. -/
theorem lTensor_injective_of_pow (hjq : Function.Exact j q)
    (hq : Function.Surjective q)
    [Module.Flat A F] (I : Ideal A) [Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M)]
    (h : Function.Injective (j.lTensor (A ⧸ I))) (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N]
    (hN : I ^ n • (⊤ : Submodule A N) = ⊥) : Function.Injective (j.lTensor N) := by
  have key (N : Type u) [AddCommGroup N] [Module A N] (hN : I • (⊤ : Submodule A N) = ⊥) :
      Function.Injective (j.lTensor N) := by
    have hT : Module.IsTorsionBySet A N I := fun x r =>
      (Submodule.mem_bot A).mp (hN ▸ Submodule.smul_mem_smul r.2 Submodule.mem_top)
    let : Module (A ⧸ I) N := hT.module
    let : IsScalarTower A (A ⧸ I) N := hT.isScalarTower
    exact lTensor_injective_of_flat_baseChange (C := A ⧸ I) j q h hq hjq
  induction n generalizing N with
  | zero =>
    have : Subsingleton N := by
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hN
      exact (Submodule.subsingleton_iff A).mp (subsingleton_of_bot_eq_top hN.symm)
    exact Function.injective_of_subsingleton _
  | succ n ih =>
    let W : Submodule A N := I • ⊤
    refine lTensor_injective_of_exact W.injective_subtype (LinearMap.exact_subtype_mkQ W)
      W.mkQ_surjective (ih W ?_) (key (N ⧸ W) ?_)
    · apply Submodule.map_injective_of_injective W.injective_subtype
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Submodule.map_bot,
        ← hN, pow_succ, Submodule.mul_smul]
    · rw [← Submodule.range_mkQ W, ← Submodule.map_top, ← Submodule.map_smul'']
      exact Submodule.mkQ_map_self W

variable {S : Type u} [CommRing S] [Algebra A S]

/-- **The local criterion of flatness** [Stacks, Tag 00MK], for a flat algebra `T` over the
`A`-algebra `S`. -/
theorem flat_of_flat_quotient [IsNoetherianRing A] {q : F →ₗ[A] S} (hjq : Function.Exact j q)
    (hq : Function.Surjective q)
    [Module.Flat A F] (I : Ideal A) [Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] S)]
    (h : Function.Injective (j.lTensor (A ⧸ I)))
    (T : Type u) [CommRing T] [IsNoetherianRing T] [Algebra S T] [Algebra A T] [IsScalarTower A S T]
    [Module.Flat S T] (hI : I.map (algebraMap A T) ≤ Ideal.jacobson ⊥) : Module.Flat A T := by
  -- `T ⊗ J → T` is injective if `J` contains a power of `I`
  have step (J : Ideal A) (n : ℕ) (hJ : I ^ n ≤ J) :
      Function.Injective (J.subtype.lTensor T) := by
    refine lTensor_injective_of_flat (C := S) _ ?_
    rw [LinearMap.lTensor_inj_iff_rTensor_inj]
    refine rTensor_injective_of_lTensor_injective (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective
      hjq hq (Module.Flat.rTensor_preserves_injective_linearMap _ J.injective_subtype)
      (lTensor_injective_of_pow hjq hq I h n _ ?_)
    rw [← Submodule.range_mkQ J, ← Submodule.map_top, ← Submodule.map_smul'']
    exact LinearMap.le_ker_iff_map.mp (by
      rw [Submodule.ker_mkQ, smul_eq_mul, Ideal.mul_top]; exact hJ)
  refine Module.Flat.iff_lTensor_injective'.mpr fun J => ?_
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have hK : (⨅ m : ℕ, (I.map (algebraMap A T)) ^ m • (⊤ : Submodule T (T ⊗[A] J))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ hI
  refine (Submodule.mem_bot T).mp (hK ▸ (Submodule.mem_iInf _).mpr fun m => ?_)
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul J
  let L := J ⊔ I ^ (m + k)
  let ι : J →ₗ[A] L := Submodule.inclusion le_sup_left
  let W : Submodule A L := Submodule.comap L.subtype (I ^ (m + k))
  have hx1 : ι.lTensor T x = 0 := step L _ le_sup_right (by
    rw [map_zero, ← hx, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl)
  have hs : Function.Surjective (W.mkQ.comp ι) := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := W.mkQ_surjective y
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨⟨a, ha⟩, (Submodule.Quotient.eq W).mpr ?_⟩
    change a - (a + b) ∈ I ^ (m + k)
    rw [sub_add_cancel_left]
    exact neg_mem hb
  have hx2 : (W.mkQ.comp ι).lTensor T x = 0 := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hx1, map_zero]
  obtain ⟨y, rfl⟩ := (lTensor_exact T (LinearMap.exact_subtype_ker_map _) hs x).mp hx2
  clear hx hx1 hx2
  induction y with
  | add y z hy hz => rw [map_add]; exact add_mem hy hz
  | tmul t a =>
    obtain ⟨a, ha⟩ := a
    have ha' : (a : A) ∈ I ^ m • J := by
      have h1 : (a : A) ∈ I ^ (m + k) • (⊤ : Submodule A A) ⊓ J := by
        rw [smul_eq_mul, Ideal.mul_top]
        exact ⟨(Submodule.Quotient.mk_eq_zero W).mp ha, a.2⟩
      rw [hk _ (Nat.le_add_left k m), Nat.add_sub_cancel] at h1
      exact (smul_mono_right (I ^ m) inf_le_right : _ ≤ I ^ m • J) h1
    have ha'' : a ∈ I ^ m • (⊤ : Submodule A J) := (Submodule.mem_smul_top_iff _ _ _).mpr ha'
    change t ⊗ₜ[A] a ∈ _
    clear ha ha'
    induction ha'' using Submodule.smul_induction_on' with
    | smul r hr b _ =>
      have : t ⊗ₜ[A] (r • b) = algebraMap A T r • (t ⊗ₜ[A] b) := by
        rw [algebraMap_smul, tmul_smul]
      rw [this, ← Ideal.map_pow]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top
    | add b _ c _ hb hc => rw [tmul_add]; exact add_mem hb hc

end Criterion

end SectionConjecture.Standard.ConnectedFibres
