import SectionConjecture.LogBound.PlaneAnchor.ChooseCrossings

/-!
# A return with endpoints at the nodes

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. At a singular vertex
use one common nonzero cut for both incident legs. The resulting finite
part on each leg differs from its original integral by the change of a
function on the vertices. These changes cancel around a closed trace.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open MeasureTheory MvPolynomial Set

variable {J : Type} [Fintype J]

/-- Contributions at the internal cuts cancel. Keeping the two boundary
terms allows a return and a closing segment to be subdivided separately. -/
theorem PeriodBlock.weighted_shifted {n : ℕ}
    (D : Fin n → PeriodBlock J (0 : ℂ) id (0 : ℂ)) (v : J → ℂ)
    (a : Fin (n + 1) → ℝ) (s : Fin (n + 1) → ℂ) {h : ℝ → ℂ}
    (leg : ∀ i : Fin n, IntervalIntegrable h volume (a i.castSucc) (a i.succ) ∧
      (fun j => (D i).total j 0) ⬝ᵥ v =
        (∫ t in a i.castSucc..a i.succ, h t) + (s i.succ - s i.castSucc)) :
    IntervalIntegrable h volume (a 0) (a (Fin.last n)) ∧
      (fun j => (PeriodBlock.pack D).total j 0) ⬝ᵥ v =
        (∫ t in a 0..a (Fin.last n), h t) + (s (Fin.last n) - s 0) := by
  obtain ⟨hi, eq⟩ := PlaneTest.integral_contributions (f := h) a
    (fun i => ∫ t in a i.castSucc..a i.succ, h t) (fun i => ⟨(leg i).1, rfl⟩)
  refine ⟨hi, ?_⟩
  rw [PeriodBlock.weighted_pack, eq]
  simp_rw [fun i => (leg i).2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e := (Fin.sum_univ_succ s).symm.trans (Fin.sum_univ_castSucc s)
  linear_combination e

namespace Node

/-- Choose one nonzero location on the first branch for a vertex at the node. -/
theorem exists_axisCut {r : ℝ} (hr : 0 < r) : ∃ z, AxisCut r z := by
  obtain ⟨t, ht, ht'⟩ := exists_between hr
  refine ⟨((t : ℂ), 0), mul_zero _, fun h => Complex.ofReal_ne_zero.mpr ht.ne'
    (congrArg Prod.fst h), ?_⟩
  rw [Prod.norm_def]
  exact max_lt (by simpa [abs_of_pos ht] using ht') (by simpa using hr)

namespace Chart.Crossings

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {C : Chart S G} {o : ℂ × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ}
    (M : C.Crossings F p o B w P Q) (a : ℂ × ℂ)

/-- The cut on the axes used in place of this vertex. -/
def cut (M : C.Crossings F p o B w P Q) (a z : ℂ × ℂ) : ℂ × ℂ := by
  classical
  exact if z ∈ M.O ∧ z = o then a else C.faceUV p 0 z

/-- Only a vertex at the node can contribute an endpoint correction. -/
def shift (z : ℂ × ℂ) : ℂ :=
  M.primitive.value (M.cut a z) - M.primitive.value (C.faceUV p 0 z)

/-- At a regular endpoint the weighted primitive has not moved. -/
theorem shift_of_ne {z : ℂ × ℂ} (hz : z ≠ o) : M.shift a z = 0 := by
  simp [shift, cut, hz]

/-- The endpoint rule also works when a leg is constant at the node. -/
theorem shifted_leg (ha : AxisCut M.r a) {l b : ℝ} {xy : ℝ → Fin 2 → ℂ} :
    let z := fun t => (xy t 0, xy t 1)
    ContDiffOn ℝ 1 z (uIcc l b) → MapsTo z (uIcc l b) M.O →
    (∀ t ∈ uIcc l b, F.central (p, z t) = 0) →
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume l b ∧
      ∃ E, CrossingChain C p B M.r (M.cut a (z l)) (M.cut a (z b)) E ∧
        (fun j => E.total j 0) ⬝ᵥ w =
          (∫ t in l..b, H t) + (M.shift a (z b) - M.shift a (z l)) := by
  intro z hz hm he H
  have reg (t : ℝ) (ht : t ∈ uIcc l b) : AxisCut M.r (M.cut a (z t)) := by
    by_cases h : z t = o
    · simpa [cut, h, M.centre] using ha
    · simpa [cut, h] using M.axes _ (hm ht) (he t ht) h
  obtain ⟨E, path⟩ := CrossingChain.join M.pos M.read (reg _ left_mem_uIcc)
    (reg _ right_mem_uIcc)
  obtain ⟨hint, eq⟩ := M.primitive.integral (xy := xy) (l := l) (b := b) hz
    (fun _ h => M.sub (hm h))
    (fun t ht => (F.equation_face p 0 _).trans (he t (uIoo_subset_uIcc_self ht)))
  refine ⟨hint, E, path, (path.value M.primitive M.radius).trans ?_⟩
  unfold shift
  change _ = (∫ t in l..b, H t) + _
  have h : (∫ t in l..b, H t) =
      M.primitive.value (C.faceUV p 0 (z b)) - M.primitive.value (C.faceUV p 0 (z l)) := eq
  rw [h]
  abel

end Chart.Crossings

end Node

end SectionConjecture.LogBound.PlaneAnchor
