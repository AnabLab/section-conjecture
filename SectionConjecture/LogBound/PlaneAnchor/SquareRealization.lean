import SectionConjecture.LogBound.PlaneAnchor.AccessEnd
import SectionConjecture.LogBound.PlaneAnchor.PencilSweep
import SectionConjecture.LogBound.PlaneAnchor.PencilModel
import SectionConjecture.LogBound.PlaneAnchor.PlanePointLift
import SectionConjecture.LogBound.PlaneAnchor.TwistReturn

/-!
# Realizing both sweeps in the universal marked family

The comparison uses the projective model over the same coefficient
chart on the access path and on the circle.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat
open AlgebraicGeometry AlgebraicGeometry.PSpace
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems IteratedPeriods.Etale
open OAI.AlgebraicGeometry.ZilberPink PlaneEquation
open scoped unitInterval

variable {d : ℕ} [NeZero d] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    (A : Plain E (Terms d)) {b : ℝ} {x y : A.H.Pt}

local notation "Z" => model A.X

/-- Sweep the starting square in the universal family. The last loop is
read in precisely the specified identification j of the nearby fibre. -/
theorem square_access (hd : 3 ≤ d) (Q : TracedSquare d) (L : Access b)
    (a : Path x y) (ha : ∀ t, form (A.coord (a t)) =
      deformation d (rot d * L.height t) ((L.scale t ^ 2 : ℝ) : ℂ))
    (J : C(FermatGraph.Curve d, (universal A).pt (A.H.seat x)))
    (hJ : ∀ q, Rep ((Z).j.pt (J q).val) (planeVec q.val))
    (j : C((universal A).pt (A.H.seat y), Pencil d (rot d))) (hj : ∀ q, (j q).val.2 = (Z).j.pt q.val)
    (ht : ∀ q, time (j q) = ((b ^ 2 : ℝ) : ℂ)) :
    ∃ (F : C(I × I, (Z).X.pt ℂ)) (w : (universal A).pt (A.H.seat y)) (p : Path w w),
      (∀ t i, (Z).π.pt (F (t,i)) = A.H.seat (a t)) ∧
      (∀ i, F (0,i) = (J ((FermatGraph.square d 0 0) i)).val) ∧
      (∀ i, F (1,i) = (p i).val) ∧ (∀ t, F (t,1) = F (t,0)) ∧
      ∀ i, j (p i) = inPencil hd (rot d) (Q.xy 1 b i) := by
  let base : C(I × I, _) :=
    ⟨fun t => A.H.seat (a t.1), A.H.seat.continuous.comp (a.continuous.comp continuous_fst)⟩
  let xy := fun t : I × I => Q.xy (L.height t.1) (L.scale t.1) t.2
  let pt : C(I × I, CP (Fin 3)) :=
    ⟨fun t => CP.proj (planeVec (xy t)), continuous_planePoint.comp (Q.continuous_xy L)⟩
  have hpt (t) : pt t ∈ (Z).image (base t) := by
    apply (mem_at_pencil A (ha t.1) (affine_rep (xy t))).mpr
    rw [pencil_affine (show planeVec (xy t) 1 = 1 from rfl)]
    exact sub_eq_zero.mpr (Q.on_curve _ _ (L.good t.1).1 t.2)
  obtain ⟨F, hF, hpt', uniq⟩ := plane_point_lift (Z) base pt hpt
  have closed (t : I) : F (t,1) = F (t,0) := by
    apply (Z).pt_ext
    · exact (hF (t,1)).trans (hF (t,0)).symm
    · rw [hpt', hpt']
      exact congrArg (fun v => CP.proj (planeVec v)) (Q.closed _ _)
  have hend (i : I) : (Z).π.pt (F (1,i)) = A.H.seat y := by
    rw [hF]
    change A.H.seat (a 1) = _
    rw [a.target]
  let endp : C(I, (universal A).pt (A.H.seat y)) :=
    ⟨fun i => ⟨F (1, i), hend i⟩,
      (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hend⟩
  let p : Path (endp 0) (endp 0) := ⟨endp, rfl, Subtype.ext (closed 1)⟩
  refine ⟨F, _, p, fun t i => hF _, ?_, fun _ => rfl, closed, ?_⟩
  · intro i
    apply uniq
    · change _ = A.H.seat (a 0)
      rw [a.source]
      exact (J _).property
    · change _ = CP.proj (planeVec (Q.xy (L.height 0) (L.scale 0) i))
      rw [L.src.1, L.src.2, Q.begin_square]
      exact (CP.proj_of_rep (hJ _)).symm
  · intro i
    apply Subtype.ext
    refine Prod.ext (show time (j (p i)) = _ from (ht _).trans ?_) ?_
    · have he := Q.on_curve 1 b zero_le_one i
      rw [Complex.ofReal_one, mul_one] at he
      exact he.symm
    · rw [hj]
      change (Z).j.pt (F (1,i)) = _
      rw [hpt']
      change CP.proj (planeVec (Q.xy (L.height 1) (L.scale 1) i)) = _
      rw [L.dst.1, L.dst.2]
      rfl

omit [NeZero d] in
/-- The lifted pencil motion is a sweep on the family whose marking
is used for the two rotations. -/
theorem square_turn (a : Path y y)
    (ha : ∀ t, form (A.coord (a t)) = deformation d (rot d) (around (b ^ 2) t))
    (j : C((universal A).pt (A.H.seat y), Pencil d (rot d))) (hj : ∀ q, (j q).val.2 = (Z).j.pt q.val)
    (F : C(I × (universal A).pt (A.H.seat y), Pencil d (rot d))) (T : C((universal A).pt (A.H.seat y), (universal A).pt (A.H.seat y)))
    (hF : ∀ t q, time (F (t,q)) = around (b ^ 2) t)
    (gin : ∀ q, F (0,q) = j q) (gout : ∀ q, F (1,q) = j (T q)) :
    ∃ G : C(I × (universal A).pt (A.H.seat y), (Z).X.pt ℂ), (∀ t q, (Z).π.pt (G (t,q)) = A.H.seat (a t)) ∧
      (∀ q, G (0,q) = q.val) ∧ ∀ q, G (1,q) = (T q).val := by
  let base : C(I × (universal A).pt (A.H.seat y), _) :=
    ⟨fun t => A.H.seat (a t.1), A.H.seat.continuous.comp (a.continuous.comp continuous_fst)⟩
  let pt : C(I × (universal A).pt (A.H.seat y), CP (Fin 3)) :=
    ⟨fun t => (F t).val.2, continuous_snd.comp (continuous_subtype_val.comp F.continuous)⟩
  have hpt (t) : pt t ∈ (Z).image (base t) := by
    obtain ⟨v, hv⟩ := exists_rep (pt t)
    apply (mem_at_pencil A (ha t.1) hv).mpr
    rw [← hF t.1 t.2]
    exact (F t).property v hv
  obtain ⟨G, hg, _, eq⟩ := plane_point_lift (Z) base pt hpt
  refine ⟨G, fun t q => hg _, fun q => eq _ _ ?_ ?_, fun q => eq _ _ ?_ ?_⟩
  · change _ = A.H.seat (a 0)
    rw [a.source]
    exact q.property
  · change _ = (F (0,q)).val.2
    rw [gin, hj]
  · change _ = A.H.seat (a 1)
    rw [a.target]
    exact (T q).property
  · change _ = (F (1,q)).val.2
    rw [gout, hj]

end SectionConjecture.LogBound.PlaneAnchor.Fermat
