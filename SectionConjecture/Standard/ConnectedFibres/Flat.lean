import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Submodule
import SectionConjecture.Standard.ConnectedFibres.GenericFlatness
import SectionConjecture.Standard.ConnectedFibres.Relations

/-!
# Flatness descends to a finite stage

Let `B` be a Noetherian ring, `S` a finitely generated `B`-algebra and `R` a `B`-algebra such that
`R ⊗[B] S` is flat over `R`. Then `D ⊗[B] S` is flat over `D` for all subalgebras `D` of `R` that
contain a certain finite set (`exists_finset_flat`); see [Stacks, Tag 00R6] and
[EGA IV₃, Théorème 11.2.6].

For a prime `p` of `B`, generic flatness gives `f ∉ p` such that `S ⧸ pS` is flat over `B ⧸ p`
after inverting `f`, and the finitely generated kernel of `S ⊗ p → S` dies over `D` if `D` is large
enough. By the local criterion, `D ⊗ S` is then flat over `D` at all points over `V(p) ∩ D(f)`.
Finitely many such sets cover `Spec B`.
-/

open TensorProduct

universe u

namespace SectionConjecture.Standard.ConnectedFibres

variable {B : Type u} [CommRing B] {S : Type u} [CommRing S] [Algebra B S]

/-- `S ⧸ I S` becomes flat over `B ⧸ I` after inverting `f`. -/
def FlatModAway (S : Type u) [CommRing S] [Algebra B S] (I : Ideal B) (f : B) : Prop :=
  Module.Flat (Localization.Away (Ideal.Quotient.mk I f))
    (Localization.Away (Ideal.Quotient.mk I f) ⊗[B ⧸ I] ((B ⧸ I) ⊗[B] S))

theorem flat_quotient_of_tower {B' C E Q : Type u} [CommRing B'] [Algebra B B'] [CommRing C]
    [Algebra B' C] [Module.Flat C (C ⊗[B'] (B' ⊗[B] S))] [CommRing E] [Algebra B E] [CommRing Q]
    [Algebra E Q] [Algebra B Q] [IsScalarTower B E Q] [Algebra B' Q] [IsScalarTower B B' Q]
    [Algebra C Q] [IsScalarTower B' C Q] : Module.Flat Q (Q ⊗[E] (E ⊗[B] S)) := by
  have h1 : Module.Flat Q (Q ⊗[C] (C ⊗[B'] (B' ⊗[B] S))) := inferInstance
  exact .of_linearEquiv ((AlgebraTensorModule.cancelBaseChange B E Q Q S).trans
    ((AlgebraTensorModule.cancelBaseChange B' C Q Q _).trans
      (AlgebraTensorModule.cancelBaseChange B B' Q Q S)).symm)

/-- If `f` is invertible in the Noetherian `B`-algebra `E`, `S ⧸ I S` is flat over `B ⧸ I` after
inverting `f`, and the kernel of `S ⊗ I → S` dies over `E`, then `E ⊗ S` is flat over `E` at the
primes that contain `I`. -/
theorem flat_localization_of_kernelDies [Algebra.FiniteType B S] {I : Ideal B} {f : B}
    (hf : FlatModAway S I f) (E : Type u) [CommRing E] [IsNoetherianRing E] [Algebra B E]
    (hfE : IsUnit (algebraMap B E f)) (h : KernelDies S I E)
    (P : Ideal (E ⊗[B] S)) [P.IsPrime]
    (hP : (I.map (algebraMap B E)).map (algebraMap E (E ⊗[B] S)) ≤ P) :
    Module.Flat E (Localization.AtPrime P) := by
  let J := I.map (algebraMap B E)
  let Q := E ⧸ J
  let C := Localization.Away (Ideal.Quotient.mk I f)
  let i1 : Algebra (B ⧸ I) Q := (Ideal.quotientMap J (algebraMap B E) Ideal.le_comap_map).toAlgebra
  have i2 : IsScalarTower B (B ⧸ I) Q := .of_algebraMap_eq fun _ => rfl
  have hu : IsUnit (algebraMap (B ⧸ I) Q (Ideal.Quotient.mk I f)) :=
    hfE.map (algebraMap E Q)
  let i3 : Algebra C Q := (IsLocalization.Away.lift (Ideal.Quotient.mk I f) hu).toAlgebra
  have i4 : IsScalarTower (B ⧸ I) C Q := .of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq (Ideal.Quotient.mk I f) hu x).symm
  have i5 : Module.Flat C (C ⊗[B ⧸ I] ((B ⧸ I) ⊗[B] S)) := hf
  have i6 : Module.Flat Q (Q ⊗[E] (E ⊗[B] S)) := flat_quotient_of_tower (B' := B ⧸ I) (C := C)
  have i7 : Module.Flat (B ⧸ I) C := IsLocalization.flat C (.powers (Ideal.Quotient.mk I f))
  have i8 : IsNoetherianRing (E ⊗[B] S) := Algebra.FiniteType.isNoetherianRing E _
  obtain ⟨F, _, _, _, q, hq⟩ : ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module B F)
      (_ : Module.Flat B F) (q : F →ₗ[B] S), Function.Surjective q :=
    ⟨S →₀ B, inferInstance, inferInstance, inferInstance, Finsupp.linearCombination B id,
      Finsupp.linearCombination_id_surjective B S⟩
  obtain ⟨N, _, _, i, hiq⟩ : ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module B N) (i : N →ₗ[B] F),
      Function.Exact i q :=
    ⟨LinearMap.ker q, inferInstance, inferInstance, (LinearMap.ker q).subtype,
      q.exact_subtype_ker_map⟩
  obtain ⟨K, _, _, _, _, j, hj, hjq, hl⟩ := exists_kernel B (q.baseChange E)
  obtain ⟨ρ, hρ⟩ := hl N ((TensorProduct.mk B E F 1).comp i) fun z => by
    change q.baseChange E (1 ⊗ₜ i z) = 0
    rw [LinearMap.baseChange_tmul, hiq.apply_apply_eq_zero, tmul_zero]
  have key : Function.Injective (j.lTensor Q) :=
    lTensor_relations_injective hiq hq E I h (B ⧸ I) Ideal.Quotient.mk_surjective
      Ideal.mk_ker C Q (fun c hc => Ideal.Quotient.eq_zero_iff_mem.mpr hc)
      Ideal.Quotient.mk_surjective hj hjq ρ hρ
  have i9 : Module.Flat (E ⊗[B] S) (Localization.AtPrime P) := IsLocalization.flat _ P.primeCompl
  have i10 : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  refine flat_of_flat_quotient (S := E ⊗[B] S) hjq (LinearMap.lTensor_surjective _ hq) J key _ ?_
  refine le_trans ?_ (IsLocalRing.maximalIdeal_le_jacobson _)
  rw [IsScalarTower.algebraMap_eq E (E ⊗[B] S), ← Ideal.map_map]
  refine (Ideal.map_mono hP).trans ?_
  rw [Localization.AtPrime.map_eq_maximalIdeal]

/-- The points of `Spec B` over which `D ⊗ S` is flat over `D` for a trivial reason. -/
def GoodAt (S : Type u) [CommRing S] [Algebra B S] (D : Type u) [CommRing D] [Algebra B D]
    (q : Ideal B) : Prop :=
  ∃ (I : Ideal B) (f : B), I ≤ q ∧ f ∉ q ∧ FlatModAway S I f ∧ KernelDies S I D

theorem flat_of_goodAt [IsNoetherianRing B] [Algebra.FiniteType B S] (D : Type u) [CommRing D]
    [Algebra B D] [IsNoetherianRing D] (h : ∀ q : Ideal B, q.IsPrime → GoodAt S D q) :
    Module.Flat D (D ⊗[B] S) := by
  refine Module.flat_of_isLocalized_maximal (S := D ⊗[B] S) (R := D) (D ⊗[B] S)
    (fun P _ => Localization.AtPrime P) (fun P _ => Algebra.linearMap _ _) fun P hPm => ?_
  have hPp : P.IsPrime := hPm.isPrime
  let q := P.comap (algebraMap D (D ⊗[B] S))
  let E := Localization.AtPrime q
  obtain ⟨I, f, hI, hfq, hf, hK⟩ := h (q.comap (algebraMap B D)) inferInstance
  have hK' : KernelDies S I E := hK.of_algebra E
  let φ : D ⊗[B] S →ₐ[B] E ⊗[B] S :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom B D E) (AlgHom.id B S)
  let : Algebra (D ⊗[B] S) (E ⊗[B] S) := φ.toAlgebra
  have : IsScalarTower D (D ⊗[B] S) (E ⊗[B] S) := .of_algebraMap_eq fun d => by
    change algebraMap D E d ⊗ₜ 1 = φ (d ⊗ₜ 1)
    simp [φ]
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (D ⊗[B] S) q.primeCompl) (E ⊗[B] S) :=
    IsLocalization.tensorProduct_tensorProduct B S q.primeCompl E (by
      ext s
      change φ (1 ⊗ₜ s) = 1 ⊗ₜ s
      simp [φ])
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid (D ⊗[B] S) q.primeCompl : Set (D ⊗[B] S))
      P := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx h
  let P' := P.map (algebraMap (D ⊗[B] S) (E ⊗[B] S))
  have hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ P inferInstance hdisj
  have hPP' : P'.comap (algebraMap (D ⊗[B] S) (E ⊗[B] S)) = P :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ hPp hdisj
  have hflat : Module.Flat E (Localization.AtPrime P') := by
    refine flat_localization_of_kernelDies hf E ?_ hK' P' ?_
    · rw [IsScalarTower.algebraMap_apply B D E]
      exact IsLocalization.map_units E (⟨algebraMap B D f, hfq⟩ : q.primeCompl)
    · rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro b hb
      have h1 : algebraMap D (D ⊗[B] S) (algebraMap B D b) ∈ P := hI hb
      have h2 := Ideal.mem_map_of_mem (algebraMap (D ⊗[B] S) (E ⊗[B] S)) h1
      rw [← IsScalarTower.algebraMap_apply D (D ⊗[B] S) (E ⊗[B] S)] at h2
      rw [Ideal.mem_comap, RingHom.comp_apply, IsScalarTower.algebraMap_apply B D E]
      have h3 : algebraMap E (E ⊗[B] S) (algebraMap D E (algebraMap B D b)) =
          algebraMap D (E ⊗[B] S) (algebraMap B D b) :=
        (IsScalarTower.algebraMap_apply D E (E ⊗[B] S) _).symm
      rw [h3]
      exact h2
  have h1 : IsLocalization.AtPrime (Localization.AtPrime P') P := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid (D ⊗[B] S) q.primeCompl) (Localization.AtPrime P') P'
    convert this
    exact hPP'.symm
  have h2 : Module.Flat D (Localization.AtPrime P') := by
    have : Module.Flat D E := IsLocalization.flat E q.primeCompl
    exact Module.Flat.trans D E _
  exact .of_linearEquiv ((IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime P')).restrictScalars D).toLinearEquiv

theorem exists_flatModAway [IsNoetherianRing B] [Algebra.FiniteType B S] (p : Ideal B)
    [p.IsPrime] : ∃ f ∉ p, FlatModAway S p f := by
  obtain ⟨x, hx, h⟩ := genericFlat_of_finiteType (R := B ⧸ p) ((B ⧸ p) ⊗[B] S) ((B ⧸ p) ⊗[B] S)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨f, fun hf => hx (Ideal.Quotient.eq_zero_iff_mem.mpr hf), flatAway_iff.mp h⟩

/-- **Flatness descends to a finite stage** [Stacks, Tag 00R6]. -/
theorem exists_finset_flat [IsNoetherianRing B] [Algebra.FiniteType B S] (R : Type u) [CommRing R]
    [Algebra B R] [Module.Flat R (R ⊗[B] S)] :
    ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D → IsNoetherianRing D →
      Module.Flat D (D ⊗[B] S) := by
  classical
  suffices ∀ J : Ideal B, ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D →
      ∀ q : Ideal B, q.IsPrime → J ≤ q → GoodAt S D q by
    obtain ⟨t, ht⟩ := this ⊥
    exact ⟨t, fun D hD _ => flat_of_goodAt D fun q hq => ht D hD q hq bot_le⟩
  intro J
  induction J using WellFoundedGT.induction with
  | ind J ih =>
  by_cases htop : J = ⊤
  · exact ⟨∅, fun D _ q hq hJ => (hq.ne_top (top_le_iff.mp (htop ▸ hJ))).elim⟩
  by_cases hJ : J.IsPrime
  · obtain ⟨f, hf, hflat⟩ := exists_flatModAway (S := S) J
    obtain ⟨t, ht⟩ := exists_kernelDies (S := S) R J
    obtain ⟨t', ht'⟩ := ih (J ⊔ Ideal.span {f}) (lt_of_le_of_ne le_sup_left fun h =>
      hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))
    refine ⟨t ∪ t', fun D hD q hq hJq => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hD
    by_cases hfq : f ∈ q
    · exact ht' D hD.2 q hq (sup_le hJq ((Ideal.span_singleton_le_iff_mem q).mpr hfq))
    · exact ⟨J, f, hJq, hfq, hflat, ht D hD.1⟩
  · obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∉ J, ∃ b ∉ J, a * b ∈ J := by
      by_contra! h
      refine hJ ⟨htop, fun {a b} hab => ?_⟩
      by_contra! h'
      exact h a h'.1 b h'.2 hab
    have hlt {a : B} (ha : a ∉ J) : J < J ⊔ Ideal.span {a} := lt_of_le_of_ne le_sup_left fun h =>
      ha (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
    obtain ⟨t, ht⟩ := ih _ (hlt ha)
    obtain ⟨t', ht'⟩ := ih _ (hlt hb)
    refine ⟨t ∪ t', fun D hD q hq hJq => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hD
    rcases hq.mem_or_mem (hJq hab) with h | h
    · exact ht D hD.1 q hq (sup_le hJq ((Ideal.span_singleton_le_iff_mem q).mpr h))
    · exact ht' D hD.2 q hq (sup_le hJq ((Ideal.span_singleton_le_iff_mem q).mpr h))

end SectionConjecture.Standard.ConnectedFibres
