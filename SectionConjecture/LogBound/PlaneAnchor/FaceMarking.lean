import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Lemmas
import OAI.AlgebraicTopology.PathDescent.LocalSections

/-!
# Rational frames making the period matrix continuous

Let `U` be a matrix of periods on a simply connected, locally path connected space, and suppose
that near every point some rational change of frame makes `U` continuous. This file chooses one
rational change of frame that works everywhere (C2.13 of the plan on issue #2721).

Near `x` write `V = g U` with `V` continuous and `g` rational. Two such local frames differ by the
rational matrix `V V'⁻¹`, which is continuous with countably many values, hence locally constant.
So the local frames, up to constant rational matrices, trivialize a covering with fibre `GL n ℚ`,
and simple connectedness gives a global section.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Matrix Filter Topology

namespace FaceMarking

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The complex matrix of a rational invertible matrix. -/
def complexify (g : GL n ℚ) : Matrix n n ℂ := g.val.map (algebraMap ℚ ℂ)

/-- Complexification is multiplicative. -/
lemma complexify_mul (g h : GL n ℚ) : complexify (g * h) = complexify g * complexify h := by
  simp only [complexify, Units.val_mul, Matrix.map_mul]

/-- Complexification sends the identity to the identity. -/
lemma complexify_one : complexify (1 : GL n ℚ) = 1 := by
  simp [complexify]

/-- Complexification is injective. -/
lemma complexify_injective : Function.Injective (complexify : GL n ℚ → Matrix n n ℂ) :=
  fun _ _ h => Units.ext (Matrix.map_injective (algebraMap ℚ ℂ).injective h)

/-- Rational invertible matrices form a countable set of complex matrices. -/
lemma countable_range_complexify :
    (Set.range (complexify : GL n ℚ → Matrix n n ℂ)).Countable := by
  have : Countable (Matrix n n ℚ) := inferInstanceAs (Countable (n → n → ℚ))
  have : Countable (GL n ℚ) := Units.val_injective.countable
  exact Set.countable_range _

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]

/-- If two rational corrections of `U` are continuous on an open set, the points where they agree
form an open set: their quotient is continuous with countably many values. -/
lemma isOpen_setOf_eq {O : Set X} (hO : IsOpen O) (U : X → GL n ℂ) (g h : X → GL n ℚ)
    (hg : ContinuousOn (fun y => complexify (g y) * (U y).val) O)
    (hh : ContinuousOn (fun y => complexify (h y) * (U y).val) O) :
    IsOpen {y | y ∈ O ∧ g y = h y} := by
  have hq : ContinuousOn (fun y => complexify (g y * (h y)⁻¹)) O := by
    have hdet (y : X) : IsUnit (complexify (h y) * (U y).val).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact ((h y).isUnit.map (algebraMap ℚ ℂ).mapMatrix).mul (U y).isUnit
    have hinv : ContinuousOn (fun y => (complexify (h y) * (U y).val)⁻¹) O := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      intro y hy
      have hc := hh y hy
      exact ((continuous_id.matrix_det.continuousAt.comp_continuousWithinAt hc).inv₀
        (hdet y).ne_zero).smul
          (continuous_id.matrix_adjugate.continuousAt.comp_continuousWithinAt hc)
    refine (hg.mul hinv).congr fun y _ => ?_
    have e : complexify (g y) * (U y).val =
        complexify (g y * (h y)⁻¹) * (complexify (h y) * (U y).val) := by
      rw [← mul_assoc, ← complexify_mul, inv_mul_cancel_right]
    change _ = (complexify (g y) * (U y).val) * (complexify (h y) * (U y).val)⁻¹
    rw [e, Matrix.mul_nonsing_inv_cancel_right _ _ (hdet y)]
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hgh⟩
  obtain ⟨W, ⟨hW, hWc⟩, hWO⟩ :=
    (path_connected_basis x).mem_iff.mp (hO.mem_nhds hx)
  refine mem_of_superset hW fun y hy => ⟨hWO hy, ?_⟩
  have hsub := Set.Countable.isTotallyDisconnected (X := n → n → ℂ) countable_range_complexify
    ((fun y => complexify (g y * (h y)⁻¹)) '' W)
    (Set.image_subset_iff.mpr fun z _ => ⟨_, rfl⟩)
    (hWc.isConnected.isPreconnected.image _ (hq.mono hWO))
  have := complexify_injective
    (hsub (Set.mem_image_of_mem _ hy) (Set.mem_image_of_mem _ (mem_of_mem_nhds hW)))
  rw [hgh, mul_inv_cancel] at this
  exact mul_inv_eq_one.mp this

/-- Around every point there is a path connected open set on which one rational correction of `U`
is continuous. -/
lemma exists_patch (U : X → GL n ℂ)
    (patches : ∀ x : X, ∃ V : X → Matrix n n ℂ,
      ∀ᶠ y in 𝓝 x, ContinuousAt V y ∧ ∃ g : GL n ℚ, V y = complexify g * (U y).val) (x : X) :
    ∃ (O : Set X) (g : X → GL n ℚ), IsOpen O ∧ IsPathConnected O ∧ x ∈ O ∧
      ContinuousOn (fun y => complexify (g y) * (U y).val) O := by
  obtain ⟨V, hV⟩ := patches x
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.mp hV
  choose! g hg using fun y (hy : y ∈ S) => (hS y hy).2
  refine ⟨pathComponentIn S x, g, hSo.pathComponentIn x, isPathConnected_pathComponentIn hxS,
    mem_pathComponentIn_self hxS, ?_⟩
  have hc : ContinuousOn V S := fun y hy => (hS y hy).1.continuousWithinAt
  exact (hc.congr fun y hy => (hg y hy).symm).mono pathComponentIn_subset

end FaceMarking

/-- Choose rational changes of frame making the regular periods continuous on
a simply connected marking space. Each local matrix only needs to be continuous
near its centre. Neither the original frames nor the changes need be continuous. -/
theorem continuous_face_marking {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {n : Type} [Fintype n] [DecidableEq n]
    (U : X → GL n ℂ)
    (patches : ∀ x : X, ∃ V : X → Matrix n n ℂ,
      ∀ᶠ y in 𝓝 x, ContinuousAt V y ∧
        ∃ g : GL n ℚ, V y = g.val.map (algebraMap ℚ ℂ) * (U y).val) :
    ∃ g : X → GL n ℚ,
      Continuous (fun y => (g y).val.map (algebraMap ℚ ℂ) * (U y).val) := by
  choose O g hO hOc hmem hg using FaceMarking.exists_patch U patches
  have hmul (a : GL n ℚ) (i : X) :
      ContinuousOn (fun y => FaceMarking.complexify (a * g i y) * (U y).val) (O i) := by
    simp only [FaceMarking.complexify_mul, mul_assoc]
    exact continuousOn_const.mul (hg i)
  let D : OAI.AlgebraicTopology.PathDescent.LocalTrivializations
      (fun _ : X => GL n ℚ) (GL n ℚ) O :=
    { isOpen := hO
      isPathConnected := hOc
      cover := fun x => ⟨x, hmem x⟩
      branch := fun i x => Equiv.mulRight (g i x)
      isOpen_agreement := fun i j a b => by
        convert FaceMarking.isOpen_setOf_eq ((hO i).inter (hO j)) U
          (fun y => a * g i y) (fun y => b * g j y)
          ((hmul a i).mono Set.inter_subset_left) ((hmul b j).mono Set.inter_subset_right) using 1
        ext x
        exact ⟨fun ⟨p, q, h⟩ => ⟨⟨p, q⟩, h⟩, fun ⟨⟨p, q⟩, h⟩ => ⟨p, q, h⟩⟩ }
  obtain ⟨b⟩ : Nonempty X := inferInstance
  obtain ⟨s, -, hs⟩ := D.exists_section b 1
  refine ⟨s, continuous_iff_continuousAt.mpr fun x => ?_⟩
  obtain ⟨c, hc⟩ := hs x
  refine ((hmul c x).congr fun y hy => ?_).continuousAt ((hO x).mem_nhds (hmem x))
  change FaceMarking.complexify (s y) * _ = _
  rw [hc ⟨y, hy⟩]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.Transport
