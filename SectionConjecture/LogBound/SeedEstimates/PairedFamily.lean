import SectionConjecture.LogBound.SeedEstimates.FibreFormula
import SectionConjecture.LogBound.SeedEstimates.FormulaPass
import SectionConjecture.LogBound.SeedEstimates.HoleMotion
import SectionConjecture.LogBound.SeedEstimates.PairedPlacement
import SectionConjecture.LogBound.SeedEstimates.PairedPlays

/-!
# The paired detector over the whole ordered base

Use the loop approximation only at one point. Both projected classes
are carried together to every other fibre of the ordered line. A local
placement can then use these loops even if its own base contains no
reference point. This supplies the monodromy and analyticity inputs
to the marked variation of trmark 155–185.
-/

set_option autoImplicit false
noncomputable section
open scoped unitInterval

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open SectionConjecture.LogBound.LegendreBlock
open MarkedCharts.HallFrames Polynomial

namespace OrderedLoops

variable {J : Hall} (C : Cage J)

def holes (t : J.Pt) (i : ↥C.holes) : ℂ := t i.val

private theorem avoids (z : ↥(HoleMotion.Region (holes C))) :
    ∀ i ∈ C.holes, z.val.2 ≠ z.val.1 i :=
  fun i hi => z.property ⟨i,hi⟩

def back : C(↥(HoleMotion.Region (holes C)), C.W.Pt) where
  toFun z := C.pt z.val.1 z.val.2 (avoids C z)
  continuous_toFun := by
    apply C.coordsHomeo.isEmbedding.continuous_iff.mpr
    apply continuous_induced_rng.mpr
    change Continuous fun z : ↥(HoleMotion.Region (holes C)) =>
      C.coords (C.pt z.val.1 z.val.2 (avoids C z))
    simp only [C.coords_pt]
    exact continuous_subtype_val

theorem transport (aux : C.aux = 1) {X : Type} [TopologicalSpace X]
    (o : X) (x y : J.Pt) (w : Path (1 : ℂ) 1)
    (hw : ∀ t i, w t ≠ holes C x i) :
    ∃ (v : Path (1 : ℂ) 1) (hv : ∀ t i, v t ≠ holes C y i),
      ∀ (f : C(↥(HoleMotion.Region (holes C)), X)) (hf : ∀ z, ∀ h, f ⟨(z,1),h⟩ = o),
        (HoleMotion.read (holes C) f hf x w hw).Homotopic
          (HoleMotion.read (holes C) f hf y v hv) := by
  refine HoleMotion.carry (holes C) ?_ ?_ ?_ o x y w hw
  · intro i
    exact Sol.continuous_apply i.val
  · intro t i j e
    exact Subtype.ext (C.injOn_holes t.toRingHom i.property j.property e)
  · intro t i
    have hu := (C.clear i.val i.property).map t.toRingHom
    rw [aux, map_sub, map_one] at hu
    exact sub_ne_zero.mp hu.ne_zero

end OrderedLoops

open OrderedLoops

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n] {L : Type}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {J : Hall}
    {C : Cage J} {π : T → J.Pt} (p : Placement C P (fun t => (π t).toRingHom))
    {F : Type} [Field F] [Algebra F ℂ] {c v : Option ι ⊕ Option ι → F}

namespace Formula

variable (Q : Formula c v) (b : Option ι ⊕ Option ι → J.A)

private theorem at_base
    (e : Option ι → Option ι ⊕ Option ι) (f : Pass C.W B.U)
    (coords : ∀ s : C.W.Pt,
      B.open.coord (f.pt s) = Q.atPoint (horizontal C b s) (s C.w) ∘ e)
    (t : J.Pt) (z : ℂ) (h : (t,z) ∈ HoleMotion.Region (holes C)) :
    B.open.coord ((f.pt.comp (back C)) ⟨(t,z),h⟩) = Q.atPoint (t ∘ b) z ∘ e := by
  change B.open.coord (f.pt (C.pt t z (avoids C ⟨(t,z),h⟩))) = _
  rw [coords, C.ptW]
  unfold horizontal
  rw [C.ptBase]
  rfl

/-- Holomorphy on every fibre of any placement of the ordered line. -/
theorem on_fibres (e : Option ι → Option ι ⊕ Option ι) (f : Pass C.W B.U)
    (coords : ∀ s : C.W.Pt,
      B.open.coord (f.pt s) = Q.atPoint (horizontal C b s) (s C.w) ∘ e)
    (den : ∀ s : C.W.Pt, aeval (s C.w) Q.D ≠ 0) :
    Diagonal.OnFibres (placed p) f := by
  intro t
  refine ⟨fun w => Q.atPoint (π t ∘ b) w ∘ e, fun z hz => ?_⟩
  subst t
  have h : (π z.val.1,z.val.2) ∈ HoleMotion.Region (holes C) :=
    fun i => (p.mem _ _).mp z.property i
  refine ⟨Q.at_base b e f coords _ _ h, fun i => Q.analytic_coord _ (e i) ?_⟩
  have hd := den (C.pt (π z.val.1) z.val.2 (avoids C ⟨(π z.val.1,z.val.2),h⟩))
  rwa [C.ptW] at hd

private theorem recover {x : P.Y} {y : B.U.Pt} (f : Pass C.W B.U)
    (hf : ∀ z, ∀ h, f.pt.comp (back C) ⟨(z,1),h⟩ = y)
    (ef : f.pt (C.W.loc ((placed p).mark x)) = y)
    (w : Path (1 : ℂ) 1) (hw : ∀ t i, w t ≠ holes C (π (P.base x)) i)
    (q : Path (P.loc x) (P.loc x)) (hq : Marking.Vertical x q)
    (qw : ∀ t, (q t).val.2 = w t) :
    ((placed p).path q).map f.pt.continuous =
      (HoleMotion.read (holes C) (f.pt.comp (back C)) hf (π (P.base x)) w hw).cast ef ef := by
  apply Path.ext
  funext t
  apply congrArg f.pt
  have hq' (t : I) : ∀ i ∈ C.holes, (q t).val.2 ≠ π (q t).val.1 i :=
    fun i hi => (p.mem _ _).mp (q t).property ⟨i, hi⟩
  have hw' (t : I) : ∀ i ∈ C.holes, w t ≠ π (P.base x) i :=
    fun i hi => hw t ⟨i,hi⟩
  apply C.pt_ext
  · change C.baseHom.pt (C.pt (π (q t).val.1) (q t).val.2 (hq' t)) =
      C.baseHom.pt (C.pt (π (P.base x)) (w t) (hw' t))
    rw [C.ptBase, C.ptBase, hq t]
  · change C.pt (π (q t).val.1) (q t).val.2 (hq' t) C.w =
      C.pt (π (P.base x)) (w t) (hw' t) C.w
    rw [C.ptW, C.ptW, qw]

/-- The one reference fibre is enough. The destination may be anywhere
on the ordered chart. The chosen loop must realize the two projected
homotopies simultaneously. -/
theorem full_on_chart
    (V : ArithmeticSystem 2 B.U n) (f g : Pass C.W B.U)
    (aux : C.aux = 1)
    (coords : ∀ s : C.W.Pt,
      B.open.coord (f.pt s) = Q.atPoint (horizontal C b s) (s C.w) ∘ Sum.inl ∧
      B.open.coord (g.pt s) = Q.atPoint (horizontal C b s) (s C.w) ∘ Sum.inr)
    {y : B.U.Pt}
    (hc : algebraMap F ℂ ∘ c = Sum.elim (B.open.coord y) (B.open.coord y))
    (γ : L → Path y y) (h : Spanning V γ) (d : Spanning V.dual (fun j => (γ j).symm))
    {δ : ℝ} (clear : ClearLoops B γ δ)
    {K : Set (Option ι ⊕ Option ι → ℂ)} (shadow : Shadows Q K (pairedLoops B hc γ) δ)
    (r : J.Pt) (hr : (r ∘ b) ∈ K)
    (inside : ∀ w : ℂ, w ≠ 0 → aeval w Q.D ≠ 0 →
      Q.atPoint (r ∘ b) w ∘ Sum.inl ∈ B.open.good →
      Q.atPoint (r ∘ b) w ∘ Sum.inr ∈ B.open.good → ∀ i ∈ C.holes, w ≠ r i) :
    ∀ x ∈ P.landing, (placed p).Full ((V.pull f).tensor (V.dual.pull g)) x := by
  have hf : ∀ z, ∀ hw, (f.pt.comp (back C)) ⟨(z,1),hw⟩ = y := by
    intro z hw
    apply B.open.injective_coord
    rw [Q.at_base b Sum.inl f (fun s => (coords s).1), Q.atPoint_one, hc]
    rfl
  have hg : ∀ z, ∀ hw, (g.pt.comp (back C)) ⟨(z,1),hw⟩ = y := by
    intro z hw
    apply B.open.injective_coord
    rw [Q.at_base b Sum.inr g (fun s => (coords s).2), Q.atPoint_one, hc]
    rfl
  intro x hx
  have hx1 : P.z x = 1 := by
    change P.z x = P.aux (P.base x) at hx
    rw [hx, ← p.aux, aux]
    exact map_one _
  have one : C.W.loc ((placed p).mark x) C.w = 1 := (p.val _).trans hx1
  have ef : f.pt (C.W.loc ((placed p).mark x)) = y := by
    apply B.open.injective_coord
    rw [(coords _).1, one, Q.atPoint_one, hc]
    rfl
  have eg : g.pt (C.W.loc ((placed p).mark x)) = y := by
    apply B.open.injective_coord
    rw [(coords _).2, one, Q.atPoint_one, hc]
    rfl
  refine full_of_pairs (placed p) x V f g ef eg γ h d ?_
  intro i j
  obtain ⟨w,u,h₀,h₁,hnear⟩ := shadow (i,j)
  have near (t : I) :
      ‖Q.atPoint (r ∘ b) (w t) ∘ Sum.inl - B.open.coord (γ i (u t))‖ < δ ∧
      ‖Q.atPoint (r ∘ b) (w t) ∘ Sum.inr - B.open.coord ((γ j).symm (u t))‖ < δ := by
    let Δ := Q.atPoint (r ∘ b) (w t) - pairedLoops B hc γ (i,j) (u t)
    have bd := (hnear t).2.2 (r ∘ b) hr
    exact ⟨lt_of_le_of_lt (pi_norm_comp_le Δ Sum.inl) bd,
      lt_of_le_of_lt (pi_norm_comp_le Δ Sum.inr) bd⟩
  have rev (t : I) : Metric.ball (B.open.coord ((γ j).symm t)) δ ⊆ B.open.good :=
    clear j _
  have hw (t : I) (a) : w t ≠ holes C r a := by
    obtain ⟨hw,hn,_⟩ := hnear t
    have nz : w t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw)
    apply inside _ nz hn _ _ a.val a.property
    · exact clear i (u t) (by rw [Metric.mem_ball, dist_eq_norm]; exact (near t).1)
    · exact rev (u t) (by rw [Metric.mem_ball, dist_eq_norm]; exact (near t).2)
  obtain ⟨v,hv,carried⟩ := OrderedLoops.transport C aux y r (π (P.base x)) w hw
  obtain ⟨q,hq,qv⟩ := vertical_loop x hx1 v (fun t => (p.mem _ _).mpr (hv t))
  refine ⟨q,hq,?_,?_⟩
  · rw [recover p f hf ef v hv q hq qv]
    apply Path.Homotopic.pathCast
    refine ((carried _ hf).symm).trans (close_loop B _ _ u h₀ h₁ (clear i) ?_)
    intro t
    have hwt : (r,w t) ∈ HoleMotion.Region (holes C) := hw t
    change ‖B.open.coord (f.pt.comp (back C) ⟨(r,w t),hwt⟩) - _‖ < δ
    rw [Q.at_base b Sum.inl f (fun s => (coords s).1)]
    exact (near t).1
  · rw [recover p g hg eg v hv q hq qv]
    apply Path.Homotopic.pathCast
    refine ((carried _ hg).symm).trans (close_loop B _ _ u h₀ h₁ rev ?_)
    intro t
    have hwt : (r,w t) ∈ HoleMotion.Region (holes C) := hw t
    change ‖B.open.coord (g.pt.comp (back C) ⟨(r,w t),hwt⟩) - _‖ < δ
    rw [Q.at_base b Sum.inr g (fun s => (coords s).2)]
    exact (near t).2

end Formula
end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
