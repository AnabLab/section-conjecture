import SectionConjecture.LogBound.PlaneAnchor.TreeWaist
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Data.Set.UnionLift

/-!
# Reading the meridians on the closed exterior

The cover is of the punctured joining component. On the exterior use the
identity, and on each punctured closed disk take the radial projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set NormedSpace OAI.NumberTheory.Transcendence Betti Analytic

variable {J : Type} [TopologicalSpace J] [Plots J] {S O : Set J}

/-- On the disk with centre removed, a continuous nonzero coordinate whose
unit circle is on the exterior. Only the inverse equation on the seam is used. -/
structure Rim {i : S} (D : Disk i) (O : Set J) where
  patch : Set (Sᶜ : Set J)
  closed : IsClosed patch
  z : C(patch, Cn 1)
  nz : ∀ x, z x ≠ 0
  outer : ∀ y, ‖y‖ = 1 → D.chart y ∈ O
  seam : ∀ x : patch, x.val.val ∈ O → ‖z x‖ = 1 ∧ D.chart (z x) = x.val.val

variable {i : S} {D : Disk i}

/-- Project through the nonzero coordinate to the outer boundary. -/
def Rim.radial (A : Rim D O) : C(A.patch, O) where
  toFun x := ⟨D.chart (NormedSpace.normalize (A.z x)), A.outer _ (norm_normalize (A.nz x))⟩
  continuous_toFun := by
    have h : Continuous (fun x => NormedSpace.normalize (A.z x)) :=
      (A.z.continuous.norm.inv₀ fun x => norm_ne_zero_iff.mpr (A.nz x)).smul A.z.continuous
    exact (D.chart.continuous.comp h).subtype_mk _

/-- The projection and the exterior identity agree on their overlap. -/
lemma Rim.radial_eq (A : Rim D O) (x : A.patch) (h : x.val.val ∈ O) :
    (A.radial x).val = x.val.val := by
  change D.chart (NormedSpace.normalize (A.z x)) = _
  rw [normalize_eq_self_of_norm_eq_one (A.seam x h).1, (A.seam x h).2]

variable [Fintype S]

/-- The simultaneous radial retraction from the punctured surface. -/
lemma exterior_map (D : ∀ i : S, Disk i) (A : ∀ i, Rim (D i) O) (ho : IsClosed O)
    (cover : ∀ x : (Sᶜ : Set J), x.val ∈ O ∨ ∃ i, x ∈ (A i).patch)
    (apart : ∀ i j, i ≠ j → Disjoint (A i).patch (A j).patch) :
    ∃ r : C(↥(Sᶜ), O), ∀ x : (Sᶜ : Set J), x.val ∈ O → (r x).val = x.val := by
  let U : Option S → Set (Sᶜ : Set J)
    | none => Subtype.val ⁻¹' O
    | some i => (A i).patch
  have hc : ∀ a, IsClosed (U a)
    | none => ho.preimage continuous_subtype_val
    | some i => (A i).closed
  have hu : (⋃ a, U a) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    rcases cover x with h | ⟨i, h⟩
    · exact ⟨none, h⟩
    · exact ⟨some i, h⟩
  let p : ∀ a, C(U a, O)
    | none => ⟨fun x => ⟨x.val.val, x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    | some i => (A i).radial
  have hp (a b : Option S) (x : (Sᶜ : Set J)) (ha : x ∈ U a) (hb : x ∈ U b) :
      p a ⟨x, ha⟩ = p b ⟨x, hb⟩ := by
    cases a <;> cases b
    · rfl
    · rename_i j
      exact Subtype.ext ((A j).radial_eq ⟨x, hb⟩ ha).symm
    · rename_i i
      exact Subtype.ext ((A i).radial_eq ⟨x, ha⟩ hb)
    · rename_i i j
      by_cases e : i = j
      · subst j; rfl
      · exact (Set.disjoint_left.mp (apart i j e) ha hb).elim
  let r := Set.liftCover U (fun a => p a) hp hu
  have hr : Continuous r := by
    rw [continuous_iff_isClosed]
    intro t ht
    unfold r
    rw [Set.preimage_liftCover]
    exact isClosed_iUnion_of_finite fun i =>
      (hc i).isClosedMap_subtype_val _ (ht.preimage (p i).continuous)
  refine ⟨⟨r, hr⟩, ?_⟩
  intro x hx
  change (r x).val = x.val
  unfold r
  rw [Set.liftCover_of_mem (i := none) (show x ∈ U none from hx)]
  rfl

/-- No condition on a Betti class on the closed exterior. The chosen boundary
loops are read in the positive local complex coordinates of the disks. -/
theorem sum_boundary [CompactSpace J] [TracePurity] [Purity]
    (hJ : BettiRegular J) (dim : PureDim J 1) (D : ∀ i : S, Disk i)
    (A : ∀ i, Rim (D i) O) (ho : IsClosed O)
    (cover : ∀ x : (Sᶜ : Set J), x.val ∈ O ∨ ∃ i, x ∈ (A i).patch)
    (apart : ∀ i j, i ≠ j → Disjoint (A i).patch (A j).patch)
    {x : S → O} (p : ∀ i, Path (x i) (x i))
    (hp : ∀ i t, (p i t).val = (D i).chart (positive t).val)
    (u : cohom ℚ O 1) : ∑ i, loopValue (p i) u = 0 := by
  obtain ⟨r, hr⟩ := exterior_map D A ho cover apart
  refine Eq.trans (Finset.sum_congr rfl ?_) (sum_meridians hJ dim D r u)
  intro i _
  refine DFunLike.congr_fun (loopValue_congr (p := p i)
    (q := (D i).meridian.map r.continuous) ?_) u
  intro t
  have h : (p i t).val = ((D i).meridian t).val := hp i t
  exact Subtype.ext (h.trans (hr _ (h ▸ (p i t).property)).symm)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
