import SectionConjecture.Standard.HochschildSerreEdgeRational.Lifting
import SectionConjecture.Standard.TateModuleH1

/-!
# Continuous primitives for families of coboundaries
-/

noncomputable section

open CategoryTheory Topology

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime] {N : Type} [Group N] [TopologicalSpace N]
  [CompactSpace N] [IsTopologicalGroup N]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [CompleteSpace V]
  [IsUltrametricDist C(N, V)]

/-- A continuous family of one-coboundaries of a compact group has continuous
primitives if the first cohomology is finite-dimensional. Work in the Banach space
of continuous cocycles with the uniform norm. -/
theorem exists_continuous_primitives_of_finiteDimensional
    (ρ : ContRepresentation ℚ_[p] N V) (hc : Continuous fun x : N × V ↦ ρ x.1 x.2)
    [FiniteDimensional ℚ_[p] (continuousCohomology 1 (TopRep.of ρ))]
    {T : Type} [TopologicalSpace T] [CompactSpace T]
    (D : C(T × N, V)) (hD : ∀ t : T, ∃ v : V, ∀ n : N, D (t, n) = ρ n v - v) :
    ∃ A : C(T, V), ∀ (t : T) (n : N), D (t, n) = ρ n (A t) - A t := by
  let X := TopRep.of ρ
  have hX : Continuous fun x : N × X.V ↦ X.ρ x.1 x.2 := hc
  let P : C(N, V) →ₗ[ℚ_[p]] (N → V) := ContinuousMap.coeFnLinearMap ℚ_[p]
  let Z := (contZ1 X).comap P
  have hz : IsClosed (Z : Set C(N, V)) := by
    have he : (Z : Set C(N, V)) =
        ⋂ g : N, ⋂ h : N, {u : C(N, V) | u (g * h) = u g + ρ g (u h)} := by
      ext u
      rw [Set.mem_iInter]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨u.continuous, h⟩⟩
    rw [he]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun h ↦ isClosed_eq
      (continuous_eval_const _) ((continuous_eval_const _).add
        ((ρ g).continuous.comp (continuous_eval_const _)))
  have : CompleteSpace Z := hz.completeSpace_coe
  let i : Z →ₗ[ℚ_[p]] contZ1 X :=
    (P.comp Z.subtype).codRestrict _ (fun u ↦ u.2)
  let q := (cocycleClassₗ hX).comp i
  let d (v : V) : C(N, V) := ⟨fun g ↦ ρ g v - v,
    (hc.comp (continuous_id.prodMk continuous_const)).sub continuous_const⟩
  let f : V →L[ℚ_[p]] Z :=
    { toFun := fun v ↦ ⟨d v, coboundary_mem_contZ1 hX v⟩
      map_add' := fun x y ↦ Subtype.ext (ContinuousMap.ext fun g ↦ by
        change ρ g (x + y) - (x + y) = (ρ g x - x) + (ρ g y - y)
        rw [map_add, add_sub_add_comm])
      map_smul' := fun a v ↦ Subtype.ext (ContinuousMap.ext fun g ↦ by
        change ρ g (a • v) - a • v = a • (ρ g v - v)
        rw [map_smul, smul_sub])
      cont := Continuous.subtype_mk (f := d)
        (ContinuousMap.continuous_of_continuous_uncurry d
          ((hc.comp continuous_swap).sub continuous_fst)) _ }
  have hex : Function.Exact f q := by
    intro w
    constructor
    · intro hw
      obtain ⟨v, hv⟩ := coboundary_of_cocycleClass_eq_zero hX (i w) hw
      exact ⟨v, Subtype.ext (ContinuousMap.ext fun g ↦ (hv g).symm)⟩
    · rintro ⟨v, rfl⟩
      exact cocycleClass_coboundary hX v
  have hm (t : T) : D.curry t ∈ Z := by
    obtain ⟨v, hv⟩ := hD t
    rw [show D.curry t = d v from ContinuousMap.ext hv]
    exact (f v).2
  let z (t : T) : Z := ⟨D.curry t, hm t⟩
  have hzero (t : T) : q (z t) = 0 := by
    obtain ⟨v, hv⟩ := hD t
    exact (hex _).mpr ⟨v, Subtype.ext (ContinuousMap.ext fun n ↦ (hv n).symm)⟩
  obtain ⟨u, hu, he⟩ := Foundations.exists_continuous_lift_of_exact_ultrametric
    f q hex z (D.curry.continuous.subtype_mk hm) hzero
  exact ⟨⟨u, hu⟩, fun t n ↦ congrArg (fun a : Z ↦ a.val n) (he t).symm⟩

end SectionConjecture.Standard
