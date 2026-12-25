import SectionConjecture.Standard.ConnectedFibres.LocalCriterion
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.FiniteType

/-!
# The obstruction to flatness after a change of base

Let `S` be an algebra over `B` and `I` an ideal of `B`. The kernel of `S ⊗ I → S` is the
obstruction to flatness of `S` along `I`. If `R ⊗ S` is flat over `R`, it dies over a finitely
generated subalgebra of `R` (`exists_kernelDies`). If it dies over `E`, and `S ⧸ I S` is flat over
`B ⧸ I`, the obstruction of `E ⊗ S` along `I E` vanishes (`lTensor_relations_injective`).
-/

open TensorProduct

universe u

namespace SectionConjecture.Standard.ConnectedFibres

section Obstruction

variable {B : Type u} [CommRing B] {S : Type u} [CommRing S] [Algebra B S]

/-- The map `I → I A` for an ideal `I` of `B` and a `B`-algebra `A`. -/
def idealMap (I : Ideal B) (A : Type u) [CommRing A] [Algebra B A] :
    I →ₗ[B] I.map (algebraMap B A) :=
  (Algebra.linearMap B A).restrict (p := I) (q := (I.map (algebraMap B A)).restrictScalars B)
    fun _ h => Ideal.mem_map_of_mem _ h

/-- The kernel of `S ⊗ I → S` dies over the `B`-algebra `A`. -/
def KernelDies (S : Type u) [CommRing S] [Algebra B S] (I : Ideal B) (A : Type u) [CommRing A]
    [Algebra B A] : Prop :=
  ∀ x : S ⊗[B] I, I.subtype.lTensor S x = 0 → (idealMap I A).lTensor S x = 0

theorem KernelDies.of_algebra {I : Ideal B} {A : Type u} [CommRing A] [Algebra B A]
    (h : KernelDies S I A) (E : Type u) [CommRing E] [Algebra B E] [Algebra A E]
    [IsScalarTower B A E] : KernelDies S I E := by
  intro x hx
  let t : I.map (algebraMap B A) →ₗ[B] I.map (algebraMap B E) :=
    ((IsScalarTower.toAlgHom B A E).toLinearMap).restrict
      (p := (I.map (algebraMap B A)).restrictScalars B)
      (q := (I.map (algebraMap B E)).restrictScalars B) fun a ha => by
        have := Ideal.mem_map_of_mem (algebraMap A E) ha
        rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this
  have ht : t.comp (idealMap I A) = idealMap I E := by
    ext r
    exact (IsScalarTower.algebraMap_apply B A E r.1).symm
  rw [← ht, LinearMap.lTensor_comp, LinearMap.comp_apply, h x hx, map_zero]

theorem ideal_rTensor_injective (R : Type u) [CommRing R] [Algebra B R] [Module.Flat R (R ⊗[B] S)]
    (J : Ideal R) : Function.Injective ((J.subtype.restrictScalars B).lTensor S) := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj]
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := R ⊗[B] S) J.subtype
    J.injective_subtype
  have h5 (x : J ⊗[R] (R ⊗[B] S)) :
      AlgebraTensorModule.cancelBaseChange B R R R S (J.subtype.rTensor _ x) =
        (J.subtype.restrictScalars B).rTensor S
          (AlgebraTensorModule.cancelBaseChange B R R J S x) := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul q y =>
      induction y with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul c n => simp
  intro x y hxy
  obtain ⟨x, rfl⟩ := (AlgebraTensorModule.cancelBaseChange B R R J S).surjective x
  obtain ⟨y, rfl⟩ := (AlgebraTensorModule.cancelBaseChange B R R J S).surjective y
  rw [← h5, ← h5] at hxy
  rw [h ((AlgebraTensorModule.cancelBaseChange B R R R S).injective hxy)]

/-- The inclusion of `I D` into `I R` for a subalgebra `D` of `R`. -/
def idealMapVal (I : Ideal B) {R : Type u} [CommRing R] [Algebra B R] (D : Subalgebra B R) :
    I.map (algebraMap B D) →ₗ[B] I.map (algebraMap B R) :=
  D.val.toLinearMap.restrict (p := (I.map (algebraMap B D)).restrictScalars B)
    (q := (I.map (algebraMap B R)).restrictScalars B) fun a ha => by
      have := Ideal.mem_map_of_mem (algebraMap D R) ha
      rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this

theorem idealMapVal_injective (I : Ideal B) {R : Type u} [CommRing R] [Algebra B R]
    (D : Subalgebra B R) : Function.Injective (idealMapVal I D) :=
  fun x y h => by
    have h' : (idealMapVal I D x).1 = (idealMapVal I D y).1 := by rw [h]
    exact Subtype.ext (Subtype.ext h')

theorem exists_mem_range_idealMapVal (I : Ideal B) {R : Type u} [CommRing R] [Algebra B R]
    (c : I.map (algebraMap B R)) : ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D →
      ∃ c', idealMapVal I D c' = c := by
  classical
  obtain ⟨c, hc⟩ := c
  suffices ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D →
      ∃ c' ∈ I.map (algebraMap B D), (c' : R) = c by
    obtain ⟨t, ht⟩ := this
    refine ⟨t, fun D hD => ?_⟩
    obtain ⟨c', h, h'⟩ := ht D hD
    exact ⟨⟨c', h⟩, Subtype.ext h'⟩
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨∅, fun D _ => ⟨algebraMap B D b, Ideal.mem_map_of_mem _ hb, rfl⟩⟩
  | zero => exact ⟨∅, fun D _ => ⟨0, zero_mem _, rfl⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨t', ht'⟩ := hy
    refine ⟨t ∪ t', fun D hD => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hD
    obtain ⟨a, ha, rfl⟩ := ht D hD.1
    obtain ⟨b, hb, rfl⟩ := ht' D hD.2
    exact ⟨a + b, add_mem ha hb, rfl⟩
  | smul r x _ hx =>
    obtain ⟨t, ht⟩ := hx
    refine ⟨insert r t, fun D hD => ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff] at hD
    obtain ⟨a, ha, rfl⟩ := ht D hD.2
    exact ⟨⟨r, hD.1⟩ * a, Ideal.mul_mem_left _ _ ha, rfl⟩

theorem exists_mem_range_lTensor_idealMapVal (I : Ideal B) {R : Type u} [CommRing R] [Algebra B R]
    (K : Type u) [AddCommGroup K] [Module B K] (w : K ⊗[B] I.map (algebraMap B R)) :
    ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D →
      ∃ w', (idealMapVal I D).lTensor K w' = w := by
  classical
  induction w with
  | tmul k c =>
    obtain ⟨t, ht⟩ := exists_mem_range_idealMapVal I c
    refine ⟨t, fun D hD => ?_⟩
    obtain ⟨c', rfl⟩ := ht D hD
    exact ⟨k ⊗ₜ c', rfl⟩
  | add x y hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨t', ht'⟩ := hy
    refine ⟨t ∪ t', fun D hD => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hD
    obtain ⟨a, rfl⟩ := ht D hD.1
    obtain ⟨b, rfl⟩ := ht' D hD.2
    exact ⟨a + b, map_add _ _ _⟩

theorem exists_lTensor_idealMap_eq_zero (R : Type u) [CommRing R]
    [Algebra B R] [Module.Flat R (R ⊗[B] S)] (I : Ideal B) {K F : Type u} [AddCommGroup K]
    [Module B K] [AddCommGroup F] [Module B F] [Module.Flat B F] {j : K →ₗ[B] F} {q : F →ₗ[B] S}
    (hjq : Function.Exact j q) (hq : Function.Surjective q)
    (x : S ⊗[B] I) (hx : I.subtype.lTensor S x = 0) :
    ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D → (idealMap I D).lTensor S x = 0 := by
  have hcomp (D : Subalgebra B R) : (idealMapVal I D).comp (idealMap I D) = idealMap I R := rfl
  have hxR : (idealMap I R).lTensor S x = 0 := ideal_rTensor_injective R (I.map _) (by
    have : ((I.map (algebraMap B R)).subtype.restrictScalars B).comp (idealMap I R) =
      (Algebra.linearMap B R).comp I.subtype := rfl
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this, LinearMap.lTensor_comp,
      LinearMap.comp_apply, hx, map_zero])
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective I hq x
  have h1 : q.rTensor _ ((idealMap I R).lTensor _ y) = 0 := by
    rw [← hxR, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  obtain ⟨w, hw⟩ := (rTensor_exact _ hjq hq _).mp h1
  obtain ⟨t, ht⟩ := exists_mem_range_lTensor_idealMapVal I _ w
  refine ⟨t, fun D hD => ?_⟩
  obtain ⟨w', rfl⟩ := ht D hD
  have h2 : j.rTensor _ w' = (idealMap I D).lTensor _ y :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := F) _ (idealMapVal_injective I D)
      (by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.lTensor _ _),
          ← LinearMap.lTensor_comp, hcomp, ← hw, LinearMap.lTensor_comp_rTensor,
          ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor])
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, ← h2]
  exact (rTensor_exact _ hjq hq).apply_apply_eq_zero w'

/-- If `R ⊗ S` is flat over `R`, the kernel of `S ⊗ I → S` dies over all subalgebras of `R` that
contain a certain finite set. -/
theorem exists_kernelDies [IsNoetherianRing B] [Algebra.FiniteType B S] (R : Type u) [CommRing R]
    [Algebra B R] [Module.Flat R (R ⊗[B] S)] (I : Ideal B) :
    ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D → KernelDies S I D := by
  classical
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing B S
  obtain ⟨F, _, _, _, q, hq⟩ : ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module B F)
      (_ : Module.Flat B F) (q : F →ₗ[B] S), Function.Surjective q :=
    ⟨S →₀ B, inferInstance, inferInstance, inferInstance, Finsupp.linearCombination B id,
      Finsupp.linearCombination_id_surjective B S⟩
  have one := exists_lTensor_idealMap_eq_zero (S := S) R I q.exact_subtype_ker_map hq
  let N := LinearMap.ker (I.subtype.baseChange S)
  obtain ⟨s, hs⟩ : N.FG := IsNoetherian.noetherian N
  have hsN (x : s) : I.subtype.lTensor S x.1 = 0 := by
    have : x.1 ∈ N := hs ▸ Submodule.subset_span x.2
    exact this
  choose t ht using fun x : s => one x.1 (hsN x)
  refine ⟨Finset.univ.biUnion t, fun D hD x hx => ?_⟩
  have h : N ≤ LinearMap.ker ((idealMap I D).baseChange S) := by
    rw [← hs, Submodule.span_le]
    intro x hx
    exact ht ⟨x, hx⟩ D (fun y hy => hD (by
      simp only [Finset.coe_biUnion, Set.mem_iUnion]
      exact ⟨⟨x, hx⟩, Finset.mem_univ _, hy⟩))
  exact h hx

/-- The kernel of a linear map over a `B`-algebra `E`, with its universal property for `B`-linear
maps, as an abstract module. -/
theorem exists_kernel (B : Type u) [CommRing B] {E F M : Type u} [CommRing E] [Algebra B E]
    [AddCommGroup F] [Module E F] [Module B F] [IsScalarTower B E F] [AddCommGroup M] [Module E M]
    (q : F →ₗ[E] M) : ∃ (K : Type u) (_ : AddCommGroup K) (_ : Module E K) (_ : Module B K)
      (_ : IsScalarTower B E K) (j : K →ₗ[E] F), Function.Injective j ∧ Function.Exact j q ∧
      ∀ (N : Type u) [AddCommGroup N] [Module B N] (g : N →ₗ[B] F), (∀ z, q (g z) = 0) →
        ∃ ρ : N →ₗ[B] K, ∀ z, j (ρ z) = g z :=
  ⟨LinearMap.ker q, inferInstance, inferInstance, inferInstance, inferInstance,
    (LinearMap.ker q).subtype, (LinearMap.ker q).injective_subtype, q.exact_subtype_ker_map,
    fun _ _ _ g hg => ⟨g.codRestrict ((LinearMap.ker q).restrictScalars B) hg, fun _ => rfl⟩⟩

variable {F N : Type u} [AddCommGroup F] [Module B F] [AddCommGroup N] [Module B N]
  {i : N →ₗ[B] F} {q : F →ₗ[B] S}

/-- If the kernel of `S ⊗ I → S` dies over `E`, relations of `S` with coefficients in `I` become
trivial modulo `I E`. -/
theorem one_tmul_relation_eq_zero (hiq : Function.Exact i q)
    (hq : Function.Surjective q) (E : Type u) [CommRing E] [Algebra B E] (I : Ideal B)
    (h : KernelDies S I E) (Q : Type u) [CommRing Q] [Algebra E Q]
    (hQ : ∀ c ∈ I.map (algebraMap B E), algebraMap E Q c = 0)
    {K : Type u} [AddCommGroup K] [Module E K] [Module B K] [IsScalarTower B E K]
    {j : K →ₗ[E] E ⊗[B] F} (hj : Function.Injective j)
    (ρ : N →ₗ[B] K) (hρ : ∀ z, j (ρ z) = 1 ⊗ₜ i z)
    (z : N) (y : F ⊗[B] I) (hy : TensorProduct.rid B F (I.subtype.lTensor F y) = i z) :
    (1 : Q) ⊗ₜ[E] ρ z = 0 := by
  have h1 : I.subtype.lTensor S (q.rTensor I y) = 0 := by
    apply (TensorProduct.rid B S).injective
    have (w : F ⊗[B] B) : TensorProduct.rid B S (q.rTensor B w) = q (TensorProduct.rid B F w) := by
      induction w with
      | tmul f b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, this, hy, map_zero]
    exact hiq.apply_apply_eq_zero z
  have h2 : q.rTensor _ ((idealMap I E).lTensor F y) = 0 := by
    rw [← h _ h1, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  obtain ⟨w, hw⟩ := (rTensor_exact _ hiq hq _).mp h2
  let κ : N ⊗[B] I.map (algebraMap B E) →ₗ[B] K :=
    TensorProduct.lift (LinearMap.mk₂ B (fun k c => (c : E) • ρ k)
      (fun _ _ _ => by rw [map_add, smul_add])
      (fun r k c => by rw [map_smul, smul_comm])
      (fun _ _ _ => by rw [Submodule.coe_add, add_smul])
      (fun r k c => by
        change (r • (c : E)) • _ = _
        rw [smul_assoc]))
  let θ : F ⊗[B] I.map (algebraMap B E) →ₗ[B] E ⊗[B] F :=
    ((Submodule.subtype _).restrictScalars B).rTensor F ∘ₗ (TensorProduct.comm B _ _).toLinearMap
  have hθ1 (w) : j (κ w) = θ (i.rTensor _ w) := by
    induction w with
    | tmul k c =>
      change j ((c : E) • ρ k) = (c : E) ⊗ₜ i k
      rw [map_smul, hρ, smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hθ2 (y : F ⊗[B] I) : θ ((idealMap I E).lTensor F y) =
      1 ⊗ₜ TensorProduct.rid B F (I.subtype.lTensor F y) := by
    induction y with
    | tmul k c =>
      change algebraMap B E c.1 ⊗ₜ[B] k = 1 ⊗ₜ (c.1 • k)
      rw [← smul_tmul, Algebra.smul_def, mul_one]
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  have h3 : ρ z = κ w := hj (by rw [hθ1, hw, hθ2, hy, hρ])
  rw [h3]
  clear h3 hw
  induction w with
  | tmul k c =>
    change _ ⊗ₜ[E] ((c : E) • ρ k) = 0
    have h4 : (c : E) • (1 : Q) = 0 := by
      rw [Algebra.smul_def, mul_one, hQ _ c.2]
    rw [← smul_tmul, h4, zero_tmul]
  | add x y hx hy => rw [map_add, tmul_add, hx, hy, add_zero]

theorem relation_liftBaseChange_surjective (hiq : Function.Exact i q)
    (hq : Function.Surjective q) (E : Type u) [CommRing E] [Algebra B E]
    {K : Type u} [AddCommGroup K] [Module E K] [Module B K] [IsScalarTower B E K]
    {j : K →ₗ[E] E ⊗[B] F} (hj : Function.Injective j) (hjq : Function.Exact j (q.baseChange E))
    (ρ : N →ₗ[B] K) (hρ : ∀ z, j (ρ z) = 1 ⊗ₜ i z) :
    Function.Surjective (ρ.liftBaseChange E) := by
  have hv (w) : j (ρ.liftBaseChange E w) = i.lTensor E w := by
    induction w with
    | tmul a z =>
      rw [LinearMap.liftBaseChange_tmul, map_smul, hρ, smul_tmul', smul_eq_mul, mul_one]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  intro x
  obtain ⟨w, hw⟩ := (lTensor_exact E hiq hq (j x)).mp (hjq.apply_apply_eq_zero x)
  exact ⟨w, hj (by rw [hv, hw])⟩

theorem exists_tmul_of_one_tmul_eq_zero {F : Type u} [AddCommGroup F] [Module B F]
    (B' : Type u) [CommRing B'] [Algebra B B'] (hB : Function.Surjective (algebraMap B B'))
    (I : Ideal B) (hI : RingHom.ker (algebraMap B B') = I) (z : F) (h1 : (1 : B') ⊗ₜ[B] z = 0) :
    ∃ y : F ⊗[B] I, TensorProduct.rid B F (I.subtype.lTensor F y) = z := by
  have h2 : (Algebra.linearMap B B').lTensor F (z ⊗ₜ 1) = 0 := by
    refine (TensorProduct.comm B F B').map_eq_zero_iff.mp ?_
    rw [← h1]
    change (algebraMap B B' 1) ⊗ₜ[B] z = _
    rw [map_one]
  have h3 : Function.Exact I.subtype (Algebra.linearMap B B') := fun b => by
    rw [← hI]
    exact ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, by rintro ⟨⟨c, hc⟩, rfl⟩; exact hc⟩
  obtain ⟨y, hy⟩ := (lTensor_exact F h3 hB _).mp h2
  exact ⟨y, by rw [hy]; simp⟩

theorem exists_tensor_lift {B' E Q N K K' : Type u} [CommRing B'] [Algebra B B']
    (hB : Function.Surjective (algebraMap B B')) [CommRing E] [Algebra B E] [CommRing Q]
    [Algebra E Q] [Algebra B Q] [IsScalarTower B E Q] [Algebra B' Q] [IsScalarTower B B' Q]
    [AddCommGroup N] [Module B N] [AddCommGroup K] [Module E K] [Module B K] [IsScalarTower B E K]
    [AddCommGroup K'] [Module B' K'] [Module B K'] [IsScalarTower B B' K'] (ν : N →ₗ[B] K')
    (hν : Function.Surjective ν) (ρ : N →ₗ[B] K)
    (h : LinearMap.ker ν ≤
      LinearMap.ker (((TensorProduct.mk E Q K 1).restrictScalars B).comp ρ)) :
    ∃ τ : Q ⊗[B'] K' →+ Q ⊗[E] K, ∀ (a : Q) (z : N), τ (a ⊗ₜ ν z) = a ⊗ₜ ρ z := by
  let μ : N →ₗ[B] Q ⊗[E] K := ((TensorProduct.mk E Q K 1).restrictScalars B).comp ρ
  let μ' : K' →ₗ[B] Q ⊗[E] K :=
    ((LinearMap.ker ν).liftQ μ h).comp (ν.quotKerEquivOfSurjective hν).symm.toLinearMap
  have hμ' (z) : μ' (ν z) = μ z := by
    have : (ν.quotKerEquivOfSurjective hν).symm (ν z) = Submodule.Quotient.mk z :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    change (LinearMap.ker ν).liftQ μ h ((ν.quotKerEquivOfSurjective hν).symm (ν z)) = _
    rw [this]
    rfl
  refine ⟨TensorProduct.liftAddHom
    { toFun := fun a => (DistribSMul.toAddMonoidHom (Q ⊗[E] K) a).comp μ'.toAddMonoidHom
      map_zero' := by ext x; exact zero_smul Q (μ' x)
      map_add' := fun a b => by ext x; exact add_smul a b (μ' x) } ?_, ?_⟩
  · intro r a n
    obtain ⟨b, rfl⟩ := hB r
    change (algebraMap B B' b • a) • μ' n = a • μ' (algebraMap B B' b • n)
    have h1 : algebraMap B B' b • n = b • n := algebraMap_smul B' b n
    have h2 : algebraMap B B' b • a = b • a := algebraMap_smul B' b a
    rw [h1, h2, map_smul, smul_assoc, smul_comm]
  · intro a z
    change a • μ' (ν z) = _
    rw [hμ']
    change a • ((1 : Q) ⊗ₜ[E] ρ z) = _
    rw [smul_tmul', smul_eq_mul, mul_one]

theorem lTensor_injective_of_relations {B' E Q N K K' F : Type u} [CommRing B'] [Algebra B B']
    (hB : Function.Surjective (algebraMap B B')) [CommRing E] [Algebra B E] [CommRing Q]
    [Algebra E Q] [Algebra B Q] [IsScalarTower B E Q] [Algebra B' Q] [IsScalarTower B B' Q]
    (hs : Function.Surjective (algebraMap E Q))
    [AddCommGroup F] [Module B F] [AddCommGroup N] [Module B N] (i : N →ₗ[B] F)
    [AddCommGroup K] [Module E K] [Module B K] [IsScalarTower B E K] (jK : K →ₗ[E] E ⊗[B] F)
    [AddCommGroup K'] [Module B' K'] [Module B K'] [IsScalarTower B B' K']
    (jK' : K' →ₗ[B'] B' ⊗[B] F) (hinj : Function.Injective (jK'.lTensor Q))
    (ν : N →ₗ[B] K') (hν : Function.Surjective ν) (hiν : ∀ z, jK' (ν z) = 1 ⊗ₜ i z)
    (ρ : N →ₗ[B] K) (hρ' : Function.Surjective (ρ.liftBaseChange E))
    (hiρ : ∀ z, jK (ρ z) = 1 ⊗ₜ i z) (h : ∀ z, ν z = 0 → (1 : Q) ⊗ₜ[E] ρ z = 0) :
    Function.Injective (jK.lTensor Q) := by
  obtain ⟨τ, hτ⟩ := exists_tensor_lift (Q := Q) hB ν hν ρ h
  let e : Q ⊗[B'] (B' ⊗[B] F) ≃+ Q ⊗[E] (E ⊗[B] F) :=
    (AlgebraTensorModule.cancelBaseChange B B' Q Q F).toAddEquiv.trans
      (AlgebraTensorModule.cancelBaseChange B E Q Q F).symm.toAddEquiv
  have t1 (a : E) (z : N) : τ (algebraMap E Q a ⊗ₜ[B'] ν z) =
      (1 : Q) ⊗ₜ (ρ.liftBaseChange E (a ⊗ₜ z)) := by
    rw [hτ, LinearMap.liftBaseChange_tmul, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
  have e1 (a : E) (z : N) :
      e (jK'.lTensor Q (algebraMap E Q a ⊗ₜ[B'] ν z)) =
        jK.lTensor Q ((1 : Q) ⊗ₜ (ρ.liftBaseChange E (a ⊗ₜ z))) := by
    rw [LinearMap.liftBaseChange_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_smul,
      tmul_smul, smul_tmul', hiν, hiρ]
    change (AlgebraTensorModule.cancelBaseChange B E Q Q F).symm
      (AlgebraTensorModule.cancelBaseChange B B' Q Q F
        (algebraMap E Q a ⊗ₜ (1 ⊗ₜ i z))) = (a • (1 : Q)) ⊗ₜ (1 ⊗ₜ i z)
    rw [LinearEquiv.symm_apply_eq]
    simp only [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    rw [Algebra.smul_def, mul_one]
  have key (w : E ⊗[B] N) : ∃ v : Q ⊗[B'] K',
      τ v = (1 : Q) ⊗ₜ (ρ.liftBaseChange E w) ∧
      e (jK'.lTensor Q v) =
        jK.lTensor Q ((1 : Q) ⊗ₜ (ρ.liftBaseChange E w)) := by
    induction w with
    | tmul a z => exact Exists.intro (algebraMap E Q a ⊗ₜ[B'] ν z) (And.intro (t1 a z) (e1 a z))
    | add x y hx hy =>
      obtain ⟨v, h1, h2⟩ := hx
      obtain ⟨w, h3, h4⟩ := hy
      exact ⟨v + w, by rw [map_add, map_add, tmul_add, h1, h3],
        by rw [map_add, map_add, map_add, tmul_add, map_add, h2, h4]⟩
  have hρ (x : Q ⊗[E] K) : ∃ w, (1 : Q) ⊗ₜ (ρ.liftBaseChange E w) = x := by
    obtain ⟨z, hz⟩ := TensorProduct.mk_surjective E K Q hs x
    obtain ⟨w, hw⟩ := hρ' z
    exact ⟨w, by rw [← hz, ← hw]; rfl⟩
  have main (x : Q ⊗[E] K) (hx : jK.lTensor Q x = 0) : x = 0 := by
    obtain ⟨w, hw⟩ := hρ x
    obtain ⟨v, h1, h2⟩ := key w
    rw [hw] at h1 h2
    rw [hx] at h2
    have h3 : jK'.lTensor Q v = 0 := e.map_eq_zero_iff.mp h2
    have h4 : v = 0 := hinj (h3.trans (map_zero _).symm)
    rw [← h1, h4, map_zero]
  intro x y hxy
  exact sub_eq_zero.mp (main _ (by rw [map_sub]; exact sub_eq_zero.mpr hxy))

/-- Let `I` be an ideal of `B` such that `S ⧸ I S` is flat over an algebra `C`, flat over
`B' = B ⧸ I`. If the kernel of `S ⊗ I → S` dies over a `B`-algebra `E`, and `Q = E ⧸ I E` is an
algebra over `C`, the relations of `E ⊗ S` stay injective modulo `I E`. -/
theorem lTensor_relations_injective (hiq : Function.Exact i q) (hq : Function.Surjective q)
    (E : Type u) [CommRing E] [Algebra B E] (I : Ideal B)
    (h : KernelDies S I E) (B' : Type u) [CommRing B'] [Algebra B B']
    (hB : Function.Surjective (algebraMap B B')) (hI : RingHom.ker (algebraMap B B') = I)
    (C : Type u) [CommRing C]
    [Algebra B' C] [Module.Flat B' C] [Module.Flat C (C ⊗[B'] (B' ⊗[B] S))]
    (Q : Type u) [CommRing Q] [Algebra E Q] [Algebra B Q] [IsScalarTower B E Q]
    [Algebra B' Q] [Algebra C Q] [IsScalarTower B' C Q] [IsScalarTower B B' Q]
    (hQ : ∀ c ∈ I.map (algebraMap B E), algebraMap E Q c = 0)
    (hs : Function.Surjective (algebraMap E Q))
    {K : Type u} [AddCommGroup K] [Module E K] [Module B K] [IsScalarTower B E K]
    {j : K →ₗ[E] E ⊗[B] F} (hj : Function.Injective j) (hjq : Function.Exact j (q.baseChange E))
    (ρ : N →ₗ[B] K) (hρ : ∀ z, j (ρ z) = 1 ⊗ₜ i z) :
    Function.Injective (j.lTensor Q) := by
  obtain ⟨K', _, _, _, _, j', hj', hjq', hl⟩ := exists_kernel B (q.baseChange B')
  obtain ⟨ν, hν⟩ := hl N ((TensorProduct.mk B B' F 1).comp i) fun z => by
    change q.baseChange B' (1 ⊗ₜ i z) = 0
    rw [LinearMap.baseChange_tmul, hiq.apply_apply_eq_zero, tmul_zero]
  have hν' : Function.Surjective ν := by
    intro x
    obtain ⟨w, rfl⟩ := relation_liftBaseChange_surjective hiq hq B' hj' hjq' ν hν x
    obtain ⟨n, rfl⟩ := TensorProduct.mk_surjective B N B' hB w
    exact ⟨n, by rw [mk_apply, LinearMap.liftBaseChange_tmul, one_smul]⟩
  have hinj : Function.Injective (j'.lTensor Q) :=
    lTensor_injective_of_flat_baseChange (C := C) j' (q.baseChange B')
      (Module.Flat.lTensor_preserves_injective_linearMap _ hj') (LinearMap.lTensor_surjective _ hq)
      hjq'
  refine lTensor_injective_of_relations hB hs i j j' hinj ν hν' hν ρ
    (relation_liftBaseChange_surjective hiq hq E hj hjq ρ hρ) hρ fun z hz => ?_
  obtain ⟨y, hy⟩ := exists_tmul_of_one_tmul_eq_zero B' hB I hI (i z) (by
    have := hν z
    rw [hz, map_zero] at this
    exact this.symm)
  exact one_tmul_relation_eq_zero hiq hq E I h Q hQ hj ρ hρ z y hy

end Obstruction

end SectionConjecture.Standard.ConnectedFibres
