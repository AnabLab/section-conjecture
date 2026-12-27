import SectionConjecture.Standard.NodeInvariantValuation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.MvPowerSeries.RegularLocal

/-!
# The local ring of a semistable model at a node

Let `S` be an algebra of finite type over a local ring `O` with principal maximal ideal `(ϖ)`, and
`A` the local ring of `S` at a maximal ideal over that of `O`. Suppose that the completed local
rings of the geometric special fibre are `κ⟦t⟧` or `κ⟦x, y⟧ / (x y)`. If `A` has two distinct
minimal prime ideals `P` and `Q` over `ϖ`, then these satisfy the conditions of `NodeMiddle.IsNode`
(`isNode_of_chart`): `P = (ϖ, y)`, `Q = (ϖ, x)`, `P + Q` is the maximal ideal and `P ∩ Q = (ϖ)`. The
two branches are thus defined over `A`, although the residue field of `O` is arbitrary. The proof is
descent along the flat local map from `A / ϖ` to the completed local ring (`IsNodeRing.descend`).

For the completed equation of a node over a field see
[Stacks Project, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46); the relative completed
equation of a split node is given in [Tag 0CBX](https://stacks.math.columbia.edu/tag/0CBX).
Here only the completed geometric special fibre is needed.
-/

noncomputable section

namespace SectionConjecture.NodeMiddle

open IsLocalRing TensorProduct

/-- `x` and `y` generate the maximal ideal of the local ring `N`, their product is `0`, and `(x)`
and `(y)` are prime ideals with intersection `0`. -/
structure IsNodeRing {N : Type*} [CommRing N] [IsLocalRing N] (x y : N) : Prop where
  mul_eq_zero : x * y = 0
  maximalIdeal_eq : maximalIdeal N = Ideal.span {x, y}
  prime_left : (Ideal.span {x}).IsPrime
  prime_right : (Ideal.span {y}).IsPrime
  eq_zero : ∀ z, x ∣ z → y ∣ z → z = 0

/-- Interchanging the two branch generators preserves the nodal ring conditions. -/
theorem IsNodeRing.symm {N : Type*} [CommRing N] [IsLocalRing N] {x y : N} (h : IsNodeRing x y) :
    IsNodeRing y x where
  mul_eq_zero := mul_comm x y ▸ h.mul_eq_zero
  maximalIdeal_eq := by rw [h.maximalIdeal_eq, Set.pair_comm]
  prime_left := h.prime_right
  prime_right := h.prime_left
  eq_zero := fun z h1 h2 => h.eq_zero z h2 h1

section Descent

variable {D N : Type*} [CommRing D] [IsLocalRing D] [CommRing N] [IsLocalRing N] [Algebra D N]
  [Module.Flat D N] [IsLocalHom (algebraMap D N)]

omit [IsLocalRing D] [IsLocalRing N] [IsLocalHom (algebraMap D N)] in
/-- An element outside a prime `p` is not a zero divisor modulo `p N`, by flatness. -/
theorem mem_map_of_mul_eq_zero {p : Ideal D} [_hp : p.IsPrime] {b : D} (hb : b ∉ p) {z : N}
    (hz : algebraMap D N b * z = 0) : z ∈ p.map (algebraMap D N) := by
  let L : D ⧸ p →ₗ[D] D ⧸ p := LinearMap.mulLeft D (Ideal.Quotient.mk p b)
  have hL : Function.Injective L :=
    mul_right_injective₀ fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := N) L hL
  have h2 : (z ⊗ₜ[D] (1 : D ⧸ p)) = 0 := h1 (by
    rw [map_zero, LinearMap.lTensor_tmul]
    have : L 1 = b • (1 : D ⧸ p) := by
      rw [Algebra.smul_def]
      rfl
    rw [this, tmul_smul, smul_tmul', Algebra.smul_def, hz, zero_tmul])
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine (Algebra.TensorProduct.quotIdealMapEquivTensorQuot N p).injective ?_
  rw [map_zero]
  exact h2

/-- If an ideal becomes principal in a faithfully flat local extension, it is
principal. -/
theorem exists_eq_span_singleton {p : Ideal D} {x : N}
    (h : p.map (algebraMap D N) = Ideal.span {x}) : ∃ y, p = Ideal.span {y} := by
  have hff : Module.FaithfullyFlat D N := .of_flat_of_isLocalHom
  by_cases hex : ∃ y ∈ p, ∃ c, IsUnit c ∧ algebraMap D N y = x * c
  · obtain ⟨y, hy, c, hc, hyc⟩ := hex
    refine ⟨y, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hy)⟩
    have h1 : p.map (algebraMap D N) ≤ (Ideal.span {y}).map (algebraMap D N) := by
      rw [h, Ideal.map_span, Set.image_singleton, hyc, Ideal.span_singleton_mul_right_unit hc]
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := N) (Ideal.span {y})]
    exact Ideal.map_le_iff_le_comap.mp h1
  · -- all generators lie in `x 𝔪`, so `x = 0` by Nakayama
    push Not at hex
    have h1 : p.map (algebraMap D N) ≤ maximalIdeal N * Ideal.span {x} := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      have h2 : algebraMap D N y ∈ Ideal.span {x} := h ▸ Ideal.mem_map_of_mem _ hy
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h2
      rw [Ideal.mem_comap, hc, mul_comm x c]
      exact Ideal.mul_mem_mul ((mem_maximalIdeal c).mpr fun hu => hex y hy c hu hc)
        (Ideal.mem_span_singleton_self x)
    have h3 : Ideal.span {x} = (⊥ : Ideal N) := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal N) _ ?_ (h ▸ h1)
        (IsLocalRing.maximalIdeal_le_jacobson _)
      exact Submodule.fg_span_singleton x
    refine ⟨0, ?_⟩
    rw [Ideal.span_singleton_zero, ← le_bot_iff,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := N) (⊥ : Ideal D), Ideal.map_bot, ← h3, ← h]
    exact Ideal.le_comap_map

/-- **Descent of the node.** Let `D → N` be a flat local homomorphism to a ring as in `IsNodeRing`,
and `p ≠ q` two minimal primes of `D`. Then `p` and `q` are principal, their sum
is the maximal ideal, and their intersection is `0`.

Up to order, `p` lies under `(x)` and `q` under `(y)`. An element `b` of `q` outside `p` is a
multiple of `y` in `N`, so `b x = 0`. By flatness, `b` is not a zero divisor modulo `p N`, so
`x ∈ p N`, and `p N = (x)`. The same holds for `q`, and everything descends since `N` is faithfully
flat. This is the flat-descent step from the completed nodal equation of Stacks Project,
Tag 0C46, to the two branches in the local ring of the special fibre. -/
theorem IsNodeRing.descend {x y : N} (h : IsNodeRing x y) {p q : Ideal D}
    (hp : p ∈ minimalPrimes D) (hq : q ∈ minimalPrimes D) (hpq : p ≠ q) :
    (∃ a, p = Ideal.span {a}) ∧ (∃ b, q = Ideal.span {b}) ∧ p ⊔ q = maximalIdeal D ∧ p ⊓ q = ⊥ := by
  have hff : Module.FaithfullyFlat D N := .of_flat_of_isLocalHom
  have hp1 := hp.1.1
  have hq1 := hq.1.1
  let f := algebraMap D N
  have hunder {p : Ideal D} (hp : p ∈ minimalPrimes D) :
      (Ideal.span {x}).comap f = p ∨ (Ideal.span {y}).comap f = p := by
    have := hp.1.1
    obtain ⟨P, hP⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := D) (B := N) ⟨p, this⟩
    have hP' : P.asIdeal.comap f = p := congrArg PrimeSpectrum.asIdeal hP
    have key {z : N} (hz : (Ideal.span {z}).IsPrime) (hzP : z ∈ P.asIdeal) :
        (Ideal.span {z}).comap f = p := by
      have h1 : (Ideal.span {z}).comap f ≤ p :=
        hP' ▸ Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).mpr hzP)
      exact h1.antisymm (hp.2 ⟨inferInstance, bot_le⟩ h1)
    have h0 : x * y ∈ P.asIdeal := h.mul_eq_zero ▸ zero_mem _
    exact (P.2.mem_or_mem h0).imp (key h.prime_left) (key h.prime_right)
  wlog hx : (Ideal.span {x}).comap f = p generalizing x y
  · have hy := (hunder hp).resolve_left hx
    exact this h.symm (fun hp => (hunder hp).symm) hy
  have hy : (Ideal.span {y}).comap f = q := (hunder hq).resolve_left fun h => hpq (hx.symm.trans h)
  have hle {p q : Ideal D} (hp : p ∈ minimalPrimes D) (hq : q ∈ minimalPrimes D) (hpq : p ≠ q) :
      ∃ b ∈ q, b ∉ p :=
    SetLike.not_le_iff_exists.mp fun h => hpq ((hp.2 ⟨hq.1.1, bot_le⟩ h).antisymm h)
  have key {x y : N} (h0 : x * y = 0) {p q : Ideal D} (hp : p ∈ minimalPrimes D)
      (hq : q ∈ minimalPrimes D) (hpq : p ≠ q) (hx : (Ideal.span {x}).comap f = p)
      (hy : (Ideal.span {y}).comap f = q) : p.map f = Ideal.span {x} := by
    have := hp.1.1
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr hx.ge) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨b, hbq, hbp⟩ := hle hp hq hpq
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hy.ge hbq : f b ∈ Ideal.span {y})
    exact mem_map_of_mul_eq_zero hbp (by
      change f b * x = 0
      rw [hc]
      linear_combination c * h0)
  have hpN := key h.mul_eq_zero hp hq hpq hx hy
  have hqN := key h.symm.mul_eq_zero hq hp hpq.symm hy hx
  refine ⟨exists_eq_span_singleton hpN,
    exists_eq_span_singleton hqN, ?_, ?_⟩
  · refine le_antisymm (sup_le (le_maximalIdeal_of_isPrime p) (le_maximalIdeal_of_isPrime q)) ?_
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := N) (p ⊔ q)]
    change _ ≤ ((p ⊔ q).map f).comap f
    rw [Ideal.map_sup, hpN, hqN, ← Ideal.span_union, Set.singleton_union, ← h.maximalIdeal_eq]
    have h1 : (maximalIdeal N).comap f = maximalIdeal D := ((local_hom_TFAE f).out 1 5).mp ‹_›
    exact h1.ge
  · rw [eq_bot_iff]
    rintro a ⟨ha, hb⟩
    refine FaithfulSMul.algebraMap_injective D N ?_
    rw [map_zero]
    exact h.eq_zero _ (Ideal.mem_span_singleton.mp (hx.ge ha))
      (Ideal.mem_span_singleton.mp (hy.ge hb))

/-- If `D → N` is flat and local and `N` is a domain, then `D` has only one minimal prime. -/
theorem eq_of_isDomain [IsDomain N] {p q : Ideal D} (hp : p ∈ minimalPrimes D)
    (hq : q ∈ minimalPrimes D) : p = q := by
  have hff : Module.FaithfullyFlat D N := .of_flat_of_isLocalHom
  have : IsDomain D := (FaithfulSMul.algebraMap_injective D N).isDomain _
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hp hq
  exact hp.trans hq.symm

end Descent

section PowerSeries

variable {κ : Type*} [Field κ]

/-- `κ⟦x, y⟧ → κ⟦t⟧` that sends the variable `i` to `t` and the other one to `0`. -/
private def branch (κ : Type*) [Field κ] (i : Fin 2) :
    MvPowerSeries (Fin 2) κ →+* PowerSeries κ where
  toFun f := PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single i n) f
  map_zero' := by ext n; simp
  map_one' := by ext n; simp [MvPowerSeries.coeff_one, PowerSeries.coeff_one]
  map_add' f g := by ext n; simp
  map_mul' f g := by
    ext n
    rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finsupp.antidiagonal_single, Finset.sum_map]
    simp

private theorem ker_branch {i j : Fin 2} (hij : i ≠ j) :
    RingHom.ker (branch κ i) = Ideal.span {MvPowerSeries.X j} := by
  ext f
  rw [Ideal.mem_span_singleton, MvPowerSeries.X_dvd_iff, RingHom.mem_ker]
  constructor
  · intro hf m hm
    have h : m = Finsupp.single i (m i) := by
      ext l
      rcases eq_or_ne l i with rfl | hl
      · simp
      · have : l = j := by omega
        rw [this, hm, Finsupp.single_eq_of_ne hij.symm]
    have h1 : PowerSeries.coeff (m i) (branch κ i f) = 0 := by rw [hf, map_zero]
    rw [h]
    simpa [branch] using h1
  · intro hf
    ext n
    simpa [branch] using hf (Finsupp.single i n) (Finsupp.single_eq_of_ne hij.symm)

/-- The ring `κ⟦x, y⟧ / (x y)`. -/
theorem isNodeRing_of_ringEquiv {N : Type*} [CommRing N] [IsLocalRing N]
    (e : (MvPowerSeries (Fin 2) κ ⧸
      Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}) ≃+* N) :
    ∃ x y : N, IsNodeRing x y := by
  let I := Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}
  let π : MvPowerSeries (Fin 2) κ →+* N := (e : _ →+* N).comp (Ideal.Quotient.mk I)
  have hπ : Function.Surjective π := e.surjective.comp Ideal.Quotient.mk_surjective
  have hker (f) : π f = 0 ↔ MvPowerSeries.X 0 * MvPowerSeries.X 1 ∣ f := by
    rw [← Ideal.mem_span_singleton]
    change e _ = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hprime {i j : Fin 2} (hij : i ≠ j) : (Ideal.span {π (MvPowerSeries.X j)}).IsPrime := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← ker_branch hij]
    have := RingHom.ker_isPrime (branch κ i)
    refine Ideal.map_isPrime_of_surjective hπ fun f hf => ?_
    rw [ker_branch hij, Ideal.mem_span_singleton]
    have h1 : (MvPowerSeries.X j : MvPowerSeries (Fin 2) κ) ∣
        MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
      fin_cases j
      exacts [Dvd.intro _ rfl, Dvd.intro_left _ rfl]
    exact h1.trans ((hker f).mp hf)
  have hdvd {j : Fin 2} (hjk : j = 0 ∨ j = 1) {f : MvPowerSeries (Fin 2) κ}
      (h : π (MvPowerSeries.X j) ∣ π f) : MvPowerSeries.X j ∣ f := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨g, rfl⟩ := hπ c
    rw [← map_mul, ← sub_eq_zero, ← map_sub, hker] at hc
    have h1 : (MvPowerSeries.X j : MvPowerSeries (Fin 2) κ) ∣
        MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
      rcases hjk with rfl | rfl
      exacts [Dvd.intro _ rfl, Dvd.intro_left _ rfl]
    exact (dvd_sub_left (Dvd.intro _ rfl)).mp (h1.trans hc)
  refine ⟨π (MvPowerSeries.X 0), π (MvPowerSeries.X 1), ?_, ?_, hprime (i := 1) (by decide),
    hprime (i := 0) (by decide), fun z h0 h1 => ?_⟩
  · rw [← map_mul, hker]
  · rw [← map_maximalIdeal_of_surjective _ hπ, maximalIdeal_mvPowerSeries_eq_span_X,
      Ideal.map_span]
    congr 1
    ext x
    simp [Set.mem_range, Fin.exists_fin_succ, eq_comm]
  · obtain ⟨f, rfl⟩ := hπ z
    rw [hker]
    have h2 := hdvd (.inl rfl) h0
    obtain ⟨g, rfl⟩ := h2
    have h3 := hdvd (.inr rfl) h1
    refine mul_dvd_mul_left _ ?_
    have h4 : (Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}).IsPrime := by
      rw [← ker_branch (i := 0) (by decide)]
      exact RingHom.ker_isPrime _
    refine Ideal.mem_span_singleton.mp ((h4.mem_or_mem
      (Ideal.mem_span_singleton.mpr h3)).resolve_left fun h5 => ?_)
    have h6 := (MvPowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp h5))
      (Finsupp.single 0 1) (by simp)
    simp at h6

end PowerSeries

section Chart

variable {O : Type} [CommRing O] [IsLocalRing O]

/-- The base change of a chart to a field `κ` over the residue field of `O` is flat over the special
fibre of the chart. -/
theorem flat_specialFibre {κ S : Type} [Field κ] [CommRing S] [Algebra O κ] [Algebra O S]
    (hκ : RingHom.ker (algebraMap O κ) = maximalIdeal O) :
    ∃ f : S ⧸ (maximalIdeal O).map (algebraMap O S) →+* κ ⊗[O] S, f.Flat ∧
      ∀ s, f (Ideal.Quotient.mk _ s) = 1 ⊗ₜ s := by
  have hloc : IsLocalHom (algebraMap O κ) := ⟨fun a ha => by
    by_contra h
    have h1 : a ∈ RingHom.ker (algebraMap O κ) := hκ ▸ (mem_maximalIdeal a).mpr h
    exact ha.ne_zero h1⟩
  let : Algebra (ResidueField O) κ := (ResidueField.lift (algebraMap O κ)).toAlgebra
  have : IsScalarTower O (ResidueField O) κ := .of_algebraMap_eq fun _ => rfl
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (maximalIdeal O)
  let g : ResidueField O ⊗[O] S →ₐ[ResidueField O] κ ⊗[O] S :=
    Algebra.TensorProduct.map (Algebra.ofId (ResidueField O) κ) (AlgHom.id O S)
  have hg : g.toRingHom.Flat := RingHom.Flat.tensorProductMap
    (.of_isField (Field.toIsField _) _) (.id S)
  let e' : S ⧸ (maximalIdeal O).map (algebraMap O S) →+* ResidueField O ⊗[O] S :=
    e.toRingEquiv.toRingHom
  have he' : e'.Flat := .of_bijective e.bijective
  refine ⟨g.toRingHom.comp e', he'.comp hg, fun s => ?_⟩
  have h1 : e' (Ideal.Quotient.mk _ s) = (1 : ResidueField O) ⊗ₜ[O] s := rfl
  rw [RingHom.comp_apply, h1]
  change g _ = _
  simp [g]

/-- A closed point of the special fibre of a chart is the image of a rational closed point of the
geometric special fibre. -/
theorem exists_isMaximal_over {κ S : Type} [Field κ] [IsAlgClosed κ] [CommRing S] [Algebra O κ]
    [Algebra O S] [Algebra.FiniteType O S] (hκ : RingHom.ker (algebraMap O κ) = maximalIdeal O)
    (𝔭 : Ideal S) [𝔭.IsMaximal] (h𝔭 : (maximalIdeal O).map (algebraMap O S) ≤ 𝔭) :
    ∃ 𝔫 : Ideal (κ ⊗[O] S), 𝔫.IsMaximal ∧ (∀ b, ∃ c : κ, b - algebraMap κ (κ ⊗[O] S) c ∈ 𝔫) ∧
      ∀ s, (1 : κ) ⊗ₜ[O] s ∈ 𝔫 ↔ s ∈ 𝔭 := by
  have hloc : IsLocalHom (algebraMap O κ) := ⟨fun a ha => by
    by_contra h
    have h1 : a ∈ RingHom.ker (algebraMap O κ) := hκ ▸ (mem_maximalIdeal a).mpr h
    exact ha.ne_zero h1⟩
  let : Algebra (ResidueField O) κ := (ResidueField.lift (algebraMap O κ)).toAlgebra
  have : IsScalarTower O (ResidueField O) κ := .of_algebraMap_eq fun _ => rfl
  let : Field (S ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have h0 (o : O) (ho : o ∈ maximalIdeal O) : algebraMap O (S ⧸ 𝔭) o = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h𝔭 (Ideal.mem_map_of_mem _ ho))
  have hloc' : IsLocalHom (algebraMap O (S ⧸ 𝔭)) := ⟨fun o ho => by
    by_contra ho'
    exact ho.ne_zero (h0 o ho')⟩
  let : Algebra (ResidueField O) (S ⧸ 𝔭) := (ResidueField.lift (algebraMap O (S ⧸ 𝔭))).toAlgebra
  have : IsScalarTower O (ResidueField O) (S ⧸ 𝔭) := .of_algebraMap_eq fun _ => rfl
  have h1 : Algebra.FiniteType O (S ⧸ 𝔭) :=
    .of_surjective (Ideal.Quotient.mkₐ O 𝔭) Ideal.Quotient.mk_surjective
  have h2 : Algebra.FiniteType (ResidueField O) (S ⧸ 𝔭) :=
    .of_restrictScalars_finiteType O (ResidueField O) (S ⧸ 𝔭)
  have h3 : Module.Finite (ResidueField O) (S ⧸ 𝔭) := finite_of_finite_type_of_isJacobsonRing _ _
  let j : S ⧸ 𝔭 →ₐ[O] κ := (IsAlgClosed.lift (R := ResidueField O)).restrictScalars O
  let g : κ ⊗[O] S →ₐ[κ] κ := Algebra.TensorProduct.lift (AlgHom.id κ κ)
    (j.comp (Ideal.Quotient.mkₐ O 𝔭)) fun _ _ => .all _ _
  have hg : Function.Surjective g := fun c => ⟨algebraMap κ _ c, g.commutes c⟩
  refine ⟨RingHom.ker g, RingHom.ker_isMaximal_of_surjective g hg, fun b => ⟨g b, ?_⟩, fun s => ?_⟩
  · rw [RingHom.mem_ker, map_sub, g.commutes]
    exact sub_self _
  · rw [RingHom.mem_ker]
    have : g ((1 : κ) ⊗ₜ[O] s) = j (Ideal.Quotient.mk 𝔭 s) := by
      simp [g]
    rw [this, map_eq_zero_iff j j.toRingHom.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- **The local ring at a node of a semistable model.** Let `S` be a finitely generated algebra over
the local ring `O` with maximal ideal `(ϖ)`, and `A` its localization at a maximal ideal `𝔭` over
`(ϖ)`, a domain. Suppose that the completed local rings at the rational closed points of the
geometric special fibre are `κ⟦t⟧` or `κ⟦x, y⟧ / (x y)`. If `P ≠ Q` are two prime ideals of `A` that
are minimal over `(ϖ)`, then `A` is as in `IsNode`: `P` and `Q` are generated by `ϖ` and one more
element, `P + Q` is the maximal ideal and `P ∩ Q = (ϖ)`.

This supplies the local algebra input to `IsNode.exists_invariant`, descending the geometric
nodal equation of Stacks Project, Tag 0C46, to the model. -/
theorem isNode_of_chart {S A : Type} [CommRing S] [Algebra O S] [Algebra.FiniteType O S]
    [IsNoetherianRing O] {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) (𝔭 : Ideal S) [𝔭.IsMaximal]
    (h𝔭 : algebraMap O S ϖ ∈ 𝔭) [CommRing A] [IsLocalRing A] [Algebra S A]
    [IsLocalization.AtPrime A 𝔭] (h0 : algebraMap S A (algebraMap O S ϖ) ≠ 0)
    (hnode : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [Algebra O κ],
      RingHom.ker (algebraMap O κ) = maximalIdeal O → ∀ 𝔫 : Ideal (κ ⊗[O] S), ∀ _ : 𝔫.IsMaximal,
      (∀ b, ∃ c : κ, b - algebraMap κ (κ ⊗[O] S) c ∈ 𝔫) →
      ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R),
        Nonempty (R ≃+* Localization.AtPrime 𝔫) ∧
        (Nonempty (AdicCompletion (maximalIdeal R) R ≃+* PowerSeries κ) ∨
          Nonempty (AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries (Fin 2) κ ⧸
            Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)})))
    {P Q : Ideal A} (hP : P ∈ (Ideal.span {algebraMap S A (algebraMap O S ϖ)}).minimalPrimes)
    (hQ : Q ∈ (Ideal.span {algebraMap S A (algebraMap O S ϖ)}).minimalPrimes) (hPQ : P ≠ Q) :
    IsNode (algebraMap S A (algebraMap O S ϖ)) P Q := by
  let κ := AlgebraicClosure (ResidueField O)
  let : Algebra O κ := ((algebraMap (ResidueField O) κ).comp (residue O)).toAlgebra
  have hκ : RingHom.ker (algebraMap O κ) = maximalIdeal O := by
    rw [← ker_residue]
    ext x
    exact map_eq_zero (algebraMap (ResidueField O) κ)
  let I : Ideal S := (maximalIdeal O).map (algebraMap O S)
  have hI : I = Ideal.span {algebraMap O S ϖ} := by
    simp only [I]
    rw [hϖ, Ideal.map_span, Set.image_singleton]
  have hI𝔭 : I ≤ 𝔭 := by
    rwa [hI, Ideal.span_singleton_le_iff_mem]
  obtain ⟨𝔫, h𝔫, hrat, hcomap⟩ := exists_isMaximal_over hκ 𝔭 hI𝔭
  obtain ⟨R, _, _, ⟨e⟩, hR⟩ := hnode κ hκ 𝔫 h𝔫 hrat
  have : Algebra.FiniteType κ (κ ⊗[O] S) := inferInstance
  have : IsNoetherianRing (κ ⊗[O] S) := Algebra.FiniteType.isNoetherianRing κ _
  have : IsNoetherianRing (Localization.AtPrime 𝔫) :=
    IsLocalization.isNoetherianRing 𝔫.primeCompl _ inferInstance
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ e.symm
  let N := AdicCompletion (maximalIdeal R) R
  -- the homomorphism from the special fibre of the chart to the completed local ring
  obtain ⟨f, hf, hf1⟩ := flat_specialFibre (S := S) hκ
  let e' : Localization.AtPrime 𝔫 →+* R := e.symm.toRingHom
  have he' : e'.Flat := .of_bijective e.symm.bijective
  let g : S ⧸ I →+* N := (algebraMap R N).comp (e'.comp
    ((algebraMap (κ ⊗[O] S) (Localization.AtPrime 𝔫)).comp f))
  have hg : g.Flat := by
    refine ((hf.comp ?_).comp he').comp ?_
    · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ 𝔫.primeCompl)
    · exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hloc : IsLocalHom (algebraMap R N) := inferInstance
  have hgu (s : S) : IsUnit (g (Ideal.Quotient.mk I s)) ↔ s ∉ 𝔭 := by
    change IsUnit (algebraMap R N (e.symm (algebraMap _ _ (f (Ideal.Quotient.mk I s))))) ↔ _
    rw [isUnit_map_iff (algebraMap R N), MulEquiv.isUnit_map e.symm, hf1,
      IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔫, ← hcomap]
    rfl
  -- the special fibre of `A`
  let J : Ideal A := I.map (algebraMap S A)
  have hJ : J = Ideal.span {algebraMap S A (algebraMap O S ϖ)} := by
    simp only [J]
    rw [hI, Ideal.map_span, Set.image_singleton]
  let D := A ⧸ J
  let 𝔐 := Algebra.algebraMapSubmonoid (S ⧸ I) 𝔭.primeCompl
  have hD : IsLocalization 𝔐 D := inferInstance
  have hunit (y : 𝔐) : IsUnit (g y) := by
    obtain ⟨_, s, hs, rfl⟩ := y
    exact (hgu s).mpr hs
  have hJm : J ≤ maximalIdeal A := by
    rw [hJ, Ideal.span_singleton_le_iff_mem]
    exact (IsLocalization.AtPrime.under_maximalIdeal A 𝔭).ge h𝔭
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr
    fun h => (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ hJm))
  have hDloc : IsLocalRing D := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let l : D →+* N := IsLocalization.lift hunit
  have hl (s : S ⧸ I) : l (algebraMap _ D s) = g s := IsLocalization.lift_eq hunit s
  let : Algebra D N := l.toAlgebra
  let : Algebra (S ⧸ I) N := g.toAlgebra
  have : IsScalarTower (S ⧸ I) D N := .of_algebraMap_eq fun s => (hl s).symm
  have : Module.Flat (S ⧸ I) N := hg
  have hflat : Module.Flat D N := (Module.flat_iff_of_isLocalization D 𝔐 N).mpr this
  have hlocD : IsLocalHom (algebraMap D N) := by
    refine ⟨fun d hd => ?_⟩
    obtain ⟨s, y, rfl⟩ := IsLocalization.exists_mk'_eq 𝔐 d
    have h1 : IsUnit (g s) := by
      rw [← hl, ← IsLocalization.mk'_spec D s y, map_mul]
      exact hd.mul ((IsLocalization.map_units D y).map l)
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    have h2 : IsUnit (algebraMap (S ⧸ I) D (Ideal.Quotient.mk I s)) :=
      IsLocalization.map_units D (⟨_, s, (hgu s).mp h1, rfl⟩ : 𝔐)
    rw [← IsLocalization.mk'_spec D _ y] at h2
    exact isUnit_of_mul_isUnit_left h2
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing O S
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔭.primeCompl A inferInstance
  -- the images of `P` and `Q`
  let m := Ideal.Quotient.mk J
  have hm : Function.Surjective m := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker m = J := Ideal.mk_ker
  rw [← hJ] at hP hQ
  have hcm {P : Ideal A} (hP : P ∈ J.minimalPrimes) : (P.map m).comap m = P := by
    rw [Ideal.comap_map_of_surjective m hm, ← RingHom.ker_eq_comap_bot, hker]
    exact sup_eq_left.mpr hP.1.2
  have hmin {P : Ideal A} (hP : P ∈ J.minimalPrimes) : P.map m ∈ minimalPrimes D := by
    have := hP.1.1
    refine ⟨⟨Ideal.map_isPrime_of_surjective hm (hker.trans_le hP.1.2), bot_le⟩, fun r hr hrP => ?_⟩
    have := hr.1
    rw [Ideal.map_le_iff_le_comap]
    exact hP.2 ⟨inferInstance, hker.ge.trans (Ideal.ker_le_comap m)⟩
      ((Ideal.comap_mono hrP).trans (hcm hP).le)
  have hne : P.map m ≠ Q.map m := fun h => hPQ (by rw [← hcm hP, h, hcm hQ])
  obtain ⟨h1, h2, h3, h4⟩ : (∃ a, P.map m = Ideal.span {a}) ∧ (∃ b, Q.map m = Ideal.span {b}) ∧
      P.map m ⊔ Q.map m = maximalIdeal D ∧ P.map m ⊓ Q.map m = ⊥ := by
    rcases hR with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · have : IsDomain N := φ.injective.isDomain φ.toRingHom
      exact absurd (eq_of_isDomain (N := N) (hmin hP) (hmin hQ)) hne
    · obtain ⟨x, y, h⟩ := isNodeRing_of_ringEquiv φ.symm
      exact h.descend (hmin hP) (hmin hQ) hne
  have hgen {P : Ideal A} (hP : P ∈ J.minimalPrimes) (h : ∃ a, P.map m = Ideal.span {a}) :
      ∃ y, P = Ideal.span {algebraMap S A (algebraMap O S ϖ), y} := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨y, rfl⟩ := hm a
    refine ⟨y, ?_⟩
    rw [← hcm hP, ha, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective m hm,
      ← RingHom.ker_eq_comap_bot, hker, hJ, ← Ideal.span_union, Set.union_comm,
      Set.singleton_union]
  have hnle {P Q : Ideal A} (hP : P ∈ J.minimalPrimes) (hQ : Q ∈ J.minimalPrimes) (h : P ≠ Q) :
      ¬ P ≤ Q := fun hle => h (hle.antisymm (hQ.2 hP.1 hle))
  refine ⟨h0, hP.1.1, hQ.1.1, hgen hP h1, hgen hQ h2, ?_, ?_, hnle hP hQ hPQ, hnle hQ hP hPQ.symm⟩
  · have := hP.1.1
    have := hQ.1.1
    refine le_antisymm (sup_le (le_maximalIdeal_of_isPrime P) (le_maximalIdeal_of_isPrime Q)) ?_
    have h5 : maximalIdeal A ≤ (maximalIdeal D).comap m := by
      have : IsLocalHom m := .of_surjective m hm
      have h6 : (maximalIdeal D).comap m = maximalIdeal A := ((local_hom_TFAE m).out 1 5).mp this
      exact h6.ge
    refine h5.trans ?_
    rw [← h3, ← Ideal.map_sup, Ideal.comap_map_of_surjective m hm, ← RingHom.ker_eq_comap_bot,
      hker]
    exact sup_le le_rfl (hP.1.2.trans le_sup_left)
  · rw [← hJ, ← hcm hP, ← hcm hQ, ← Ideal.comap_inf, h4, ← RingHom.ker_eq_comap_bot, hker]

end Chart

end SectionConjecture.NodeMiddle
