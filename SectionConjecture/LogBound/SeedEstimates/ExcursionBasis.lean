import SectionConjecture.LogBound.SeedEstimates.ExcursionOrder

/-!
# Transfer of the determinant to the sampled Betti marking

Trcal 238–246. The marking on the chart where the paths are chosen
and the one used by the horizontal visits need not coincide. Their
change is a single integral automorphism on the whole half-plane.
This changes every column on the left and preserves the absolute
determinant even when the entries of the change are large.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ExcursionOrder

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration
open Matrix Filter
open scoped UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {I Z : Type} [Fintype I] [DecidableEq I] {B : MarkedBlock P I}
    {c : ShearRoutes B.gen Z} {n : ℕ}

private theorem change (B : MarkedBlock P I) {p : ℍ → P.U t}
    (u v : MaskedCompletion P p) (z : ℍ) :
    ∃ g : GL I ℤ, ∀ y : ℍ, B.change (u.mark y) (v.mark y)
      ((u.over y).trans (v.over y).symm) = g := by
  let a (y : ℍ) := B.change (u.mark y) (v.mark y) ((u.over y).trans (v.over y).symm)
  have h : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    have cont := (u.continuous.prodMk v.continuous).tendsto y
    filter_upwards [cont.eventually (B.change_local _ _ ((u.over y).trans (v.over y).symm))]
      with w hw
    exact hw ((u.over w).trans (v.over w).symm)
  exact ⟨a z, fun y => h.apply_eq_of_preconnectedSpace y z⟩

theorem abs_det (g : GL I ℤ) (A : Matrix I I ℤ) :
    (g.val * A).det.natAbs = A.det.natAbs := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  rw [det_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp h, one_mul]

/-- Use the already chosen horizontal marking and projection at an
arbitrary reference lift in the same fibre. The note names, subdivision
and determinant remain those of the chosen reference chart. -/
theorem at_mark (o : ExcursionOrder (fun i => (c.line i).n) n)
    (s : HyperbolicMarking P t) {x : P.Y} {f : Z → ℂ}
    (base : P.base x = t) (h : c.Sings f x) :
    ∃ (v : Fin (n + 1) → ℍ) (g : GL I ℤ), v (Fin.last n) = v 0 ∧
      (s.p (v 0)).val = P.z x ∧
      (∀ j, (s.p (v j)).val = o.coord (P.z x) (P.aux (P.base x)) f j) ∧
      (∀ j : Fin n, Jump s.p (v j.castSucc) (v j.succ) ∨ Jump s.p (v j.succ) (v j.castSucc)) ∧
      ∀ i, s.loft.mark (v (o.pos i).succ) ∈ P.landing ∧
        B.gen.note (c.name i) (s.loft.mark (v (o.pos i).succ)) = (g.val * c.mat).col i := by
  obtain ⟨z, hz⟩ := s.fleet.surj ⟨P.z x, base ▸ P.mem x⟩
  have hz' : (s.p z).val = P.z x := congrArg Subtype.val hz
  have hx : P.co x = (t, (s.p z).val) := Prod.ext base hz'.symm
  obtain ⟨m, hm⟩ := MaskedCompletion.exists_mark (p := s.p)
    (show Continuous s.p from s.fleet.cover.continuous) hx
  let r : HyperbolicMarking P t := ⟨s.p, s.fleet, m, z⟩
  have e : r.atMark = x := hm
  obtain ⟨v, start, finish, coord, short, notes⟩ := o.lift r f (e.symm ▸ h)
  obtain ⟨g, hg⟩ := change B m s.loft z
  rw [e] at coord
  refine ⟨v, g, finish.trans start.symm, by rw [start]; exact hz', coord, short, ?_⟩
  intro i
  let y := v (o.pos i).succ
  have eq := (m.over y).trans (s.loft.over y).symm
  have lands : m.mark y ∈ P.landing := (notes i).1
  have note : B.gen.note (c.name i) (m.mark y) = c.mat.col i := (notes i).2
  constructor
  · change P.z (s.loft.mark y) = P.aux (P.base (s.loft.mark y))
    change P.z (m.mark y) = P.aux (P.base (m.mark y)) at lands
    exact (Prod.mk.inj eq).2.symm.trans (lands.trans (congrArg P.aux (Prod.mk.inj eq).1))
  · change B.gen.note _ (s.loft.mark y) = _
    rw [B.gen_move (c.name i) _ _ eq lands, hg, note, col_mul_eq_mulVec_col]

end

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ExcursionOrder
