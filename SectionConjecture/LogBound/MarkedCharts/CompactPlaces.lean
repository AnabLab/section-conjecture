import OAI.NumberTheory.Transcendence.AffineSol
import OAI.NumberTheory.ShaAV.Analytic.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Roots

/-!
# Uniform finite coordinate tests over all algebraic places

Each entry of the origin has just finitely many complex conjugates.
Compactness of the resulting space of embeddings allows the same
finite tests and tolerance to be used before choosing a place.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence Filter Topology
open OAI.NumberTheory.RankCircuits.EC

local notation "Pt" => Sol (algebraMap ℤ ℂ)

variable {k S : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [CommRing S]

def complexPoint {A : Type} [CommRing A] (q : A →+* ℂ) : Pt A :=
  ⟨q, fun a => by simp⟩

private theorem closed_places :
    IsClosed (Set.range fun x : Pt k => (x : k → ℂ)) := by
  have eq : (Set.range fun x : Pt k => (x : k → ℂ)) =
      {f : k → ℂ | f 0 = 0} ∩ {f | f 1 = 1} ∩
      (⋂ a, ⋂ b, {f | f (a + b) = f a + f b}) ∩
      (⋂ a, ⋂ b, {f | f (a * b) = f a * f b}) := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨⟨map_zero x, map_one x⟩, map_add x⟩, map_mul x⟩
    · rintro ⟨⟨⟨hz, ho⟩, ha⟩, hm⟩
      let q : k →+* ℂ :=
        { toFun := f
          map_one' := ho
          map_mul' := hm
          map_zero' := hz
          map_add' := ha }
      exact ⟨complexPoint q, rfl⟩
  rw [eq]
  have ev (i : k) : Continuous (fun f : k → ℂ => f i) := continuous_apply i
  apply IsClosed.inter
  · apply IsClosed.inter
    · exact (isClosed_eq (continuous_apply _) continuous_const).inter
        (isClosed_eq (continuous_apply _) continuous_const)
    · exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_apply _) ((ev a).add (ev b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((ev a).mul (ev b))

theorem compact_places (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] :
    IsCompact (Set.univ : Set (Pt k)) := by
  have fin (a : k) : (Set.range fun ψ : Pt k => ψ a).Finite := by
    obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    refine (p.rootSet_finite ℂ).subset ?_
    rintro _ ⟨ψ, rfl⟩
    apply Polynomial.mem_rootSet.mpr
    refine ⟨hp, ?_⟩
    change Polynomial.aeval (ψ.toRingHom.toRatAlgHom a) p = 0
    rw [Polynomial.aeval_algHom_apply, he, map_zero]
  rw [Sol.isEmbedding.isCompact_iff, Set.image_univ]
  refine (isCompact_univ_pi fun a => (fin a).isCompact).of_isClosed_subset closed_places ?_
  rintro _ ⟨ψ, rfl⟩ a _
  exact ⟨ψ, rfl⟩

private theorem neighbourhood_test (o : Pt S) (V : Set (Pt S)) (hv : V ∈ 𝓝 o) :
    ∃ (F : Finset S) (δ : ℝ), 0 < δ ∧
      ∀ q : Pt S, (∀ a ∈ F, dist (q a) (o a) < δ) → q ∈ V := by
  rw [Sol.isEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at hv
  obtain ⟨U, hU, sub⟩ := hv
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨F, t, ht, small⟩ := hU
  choose ε pos inside using fun a => Metric.mem_nhds_iff.mp (ht a)
  obtain ⟨δ, hδ, less⟩ := World.exists_pos_lt (r := fun a : ↥F => ε a.val)
    (fun a => pos a.val)
  refine ⟨F, δ, hδ, fun q hq => sub ?_⟩
  change (fun a => q a) ∈ U
  exact small fun a ha => inside a (Metric.mem_ball.mpr ((hq a ha).trans (less ⟨a, ha⟩)))

set_option maxHeartbeats 400000 in
theorem uniform_place_tests (χ : S →+* k) (V : Pt k → Set (Pt S))
    (op : ∀ j, IsOpen (V j)) (inside : ∀ j, complexPoint (j.toRingHom.comp χ) ∈ V j) :
    ∃ (F : Finset S) (δ : ℝ), 0 < δ ∧
      ∀ ψ : k →+* ℂ, ∃ j, ∀ q : Pt S, (∀ a ∈ F, dist (q a) (ψ (χ a)) < δ) → q ∈ V j := by
  classical
  choose T r hr test using fun j => neighbourhood_test _ _ ((op j).mem_nhds (inside j))
  let U (j : Pt k) := ⋂ a ∈ T j, {i : Pt k | dist (i (χ a)) (j (χ a)) < r j / 2}
  have hopen (j) : IsOpen (U j) := isOpen_biInter_finset fun a _ =>
    isOpen_lt ((Sol.continuous_apply _).dist continuous_const) continuous_const
  have mem (j) : j ∈ U j := Set.mem_iInter₂.mpr fun a _ => by
    simpa only [Set.mem_ofPred_eq, dist_self] using half_pos (hr j)
  obtain ⟨D, hD⟩ := (compact_places k).elim_finite_subcover U hopen
    (fun j _ => Set.mem_iUnion.mpr ⟨j, mem j⟩)
  obtain ⟨δ, hδ, less⟩ := World.exists_pos_lt (r := fun j : ↥D => r j.val / 2)
    (fun j => half_pos (hr j.val))
  refine ⟨D.biUnion T, δ, hδ, fun ψ => ?_⟩
  obtain ⟨j, hj, close⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ (complexPoint ψ)))
  refine ⟨j, fun q hq => test j q fun a ha => ?_⟩
  have h₁ := (hq a (Finset.mem_biUnion.mpr ⟨j, hj, ha⟩)).trans (less ⟨j, hj⟩)
  have h₂ : dist (ψ (χ a)) (j (χ a)) < r j / 2 := Set.mem_iInter₂.mp close a ha
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves _))

end SectionConjecture.LogBound.MarkedCharts
