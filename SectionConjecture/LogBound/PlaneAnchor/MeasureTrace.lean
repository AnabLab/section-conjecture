import SectionConjecture.LogBound.PlaneAnchor.ExteriorChoice
import SectionConjecture.LogBound.PlaneAnchor.JointEndpoints

/-!
# Subdivision of a finite central trace

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Measure the original
parameter interval. The moving endpoint at a cut is a function of the
central point alone. This construction retains the individual blocks,
so the same subdivision serves for the radial family and the turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Set MeasureTheory MvPolynomial
open scoped unitInterval

namespace Arc

/-- The integrand uses the original real clock of the return. -/
def rate (xy : ℝ → Fin 2 → ℂ) (P Q : MvPolynomial (Fin 2) ℂ) (t : ℝ) : ℂ :=
  eval (xy t) P * deriv (fun s => xy s 0) t + eval (xy t) Q * deriv (fun s => xy s 1) t

/-- A closing segment on the joining line contributes zero, for any
choice of its parameter. -/
theorem rate_line (x : ℝ → ℂ) (P Q : MvPolynomial (Fin 2) ℂ)
    (h : ∀ z : ℂ, eval ![z, 0] P = 0) :
    rate (fun t => ![x t, 0]) P Q = 0 := by
  ext t
  simp [rate, h]

end Arc

namespace Node

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ}

local notation "Block" => PeriodBlock J (0 : ℂ) id (0 : ℂ)

/-- One set of analytic choices for all arcs of the return, including
a possible closing segment on the line. -/
structure TraceCharts (F : Pencil S G) (p : S) (a : ι → ℂ × ℂ)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (w : J → ℂ)
    (P Q : MvPolynomial (Fin 2) ℂ) where
  inj : Function.Injective a
  f : MvPolynomial (Fin 2) ℂ
  D : MvPolynomial (Fin 2) ℂ
  equation : ∀ z : ℂ × ℂ, F.central (p,z) = eval ![z.1, z.2] f
  columns : ∀ z : ℂ × ℂ, (∑ j, B j ((p,0,0), z) * w j) =
    eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f)
  off : ∀ z, F.central (p,z) = 0 → z ∉ range a →
    fderiv ℂ (fun x => F.central (p,x)) z ≠ 0
  analytic : ∀ z, AnalyticAt ℂ F.equation ((p,0,0), z)
  numerator : ∀ z j, AnalyticAt ℂ (B j) ((p,0,0), z)
  site : ∀ i, CrossingSite F p (a i) B w P Q
  ends : CrossingSite.Vertices site
  shift : ℂ × ℂ → ℂ
  zero : ∀ z ∉ range a, shift z = 0
  value : ∀ i z, (∀ k, a k = z → k = i) →
    (site i).localData.shift (site i).aux z = shift z

namespace TraceCharts

variable (T : TraceCharts F p a B w P Q)

/-- A regular chain, or a chain with one or two crossings in the same
box. The latter uses the prescribed endpoint sections on both sides. -/
def Piece (γ : I → ℂ × ℂ) (l r : Arc.Endpoint F p 0) (E : Block) : Prop :=
  (∃ L : Arc.ExteriorChain F p B γ l r, E = L.block) ∨
    ∃ i, let M := T.site i
         let x := M.localData.cut M.aux (γ 0)
         let y := M.localData.cut M.aux (γ 1)
         (∀ t, γ t ∈ CrossingSite.core T.site i) ∧
           l.moving = M.chart.moveCut x ∧ r.moving = M.chart.moveCut y ∧
           CrossingChain M.chart p B M.localData.r x y E

variable [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]

set_option maxHeartbeats 400000 in
/-- Either kind of piece gives the same endpoint correction formula. -/
theorem measure_leg {xy : ℝ → Fin 2 → ℂ} {l r : ℝ} :
    let z := fun t => (xy t 0, xy t 1)
    ContDiffOn ℝ 1 z (uIcc l r) →
    ∀ h : ∀ t ∈ uIcc l r, F.central (p, z t) = 0,
    ((∀ t ∈ uIcc l r, z t ∉ range a) ∨
      ∃ i, ∀ t ∈ uIcc l r, z t ∈ CrossingSite.core T.site i ∧
        ∀ k, a k = z t → k = i) →
    IntervalIntegrable (Arc.rate xy P Q) volume l r ∧
      ∃ E, T.Piece (z ∘ Arc.legTime l r)
        (T.ends.vertex (z l) (h _ left_mem_uIcc)) (T.ends.vertex (z r) (h _ right_mem_uIcc)) E ∧
        (fun j => E.total j 0) ⬝ᵥ w =
          (∫ t in l..r, Arc.rate xy P Q t) + (T.shift (z r) - T.shift (z l)) := by
  intro z hc h chart
  rcases chart with reg | ⟨i, hi⟩
  · have hl := reg _ left_mem_uIcc
    have hr := reg _ right_mem_uIcc
    obtain ⟨hint, L, eq⟩ := Arc.exterior_leg (l := l) (r := r) (xy := xy)
      T.equation T.columns _ _ hc h (fun t ht => T.off _ (h t ht) (reg t ht))
      (fun _ _ => T.analytic _) (fun _ _ => T.numerator _)
      (T.ends.regular _ (h _ left_mem_uIcc) hl) (T.ends.regular _ (h _ right_mem_uIcc) hr)
    refine ⟨hint, L.block, Or.inl ⟨L, rfl⟩, ?_⟩
    rw [T.zero _ hr, T.zero _ hl, sub_self, add_zero]
    exact eq
  · let M := T.site i
    obtain ⟨hint, E, crossing, eq⟩ := M.localData.shifted_leg (xy := xy) (l := l) (b := r)
      M.aux M.cut hc (fun _ ht => (hi _ ht).1.1) h
    have hl := hi _ left_mem_uIcc
    have hr := hi _ right_mem_uIcc
    refine ⟨hint, E, Or.inr ⟨i, ?_⟩, ?_⟩
    · simp only [Function.comp_apply, Arc.legTime_start, Arc.legTime_finish]
      exact ⟨fun t => (hi _ (Arc.legTime_mem l r t)).1,
        T.ends.axis _ _ _ hl.1, T.ends.axis _ _ _ hr.1, crossing⟩
    · rw [← T.value i _ hr.2, ← T.value i _ hl.2]
      exact eq

/-- A full subdivision with the original parameter times, moving vertices
and analytic chains, retaining the closed trace for each interval. -/
structure Subdivision (xy : ℝ → Fin 2 → ℂ)
    (h : ∀ t : I, F.central (p, (xy t 0, xy t 1)) = 0) where
  n : ℕ
  cut : Fin (n + 1) → I
  start : cut 0 = 0
  finish : cut (Fin.last n) = 1
  mono : Monotone cut
  blocks : Fin n → Block
  leg : ∀ i : Fin n,
    let l := cut i.castSucc
    let r := cut i.succ
    T.Piece ((fun t => (xy t 0, xy t 1)) ∘ Arc.legTime l r)
      (T.ends.vertex _ (h l)) (T.ends.vertex _ (h r)) (blocks i)

variable {xy : ℝ → Fin 2 → ℂ} {h : ∀ t : I, F.central (p, (xy t 0, xy t 1)) = 0}

omit [FiniteDimensional ℂ S] [FiniteDimensional ℂ G] in
/-- Every interval contributes at least one clock slot. -/
theorem Piece.positive {γ : I → ℂ × ℂ} {l r : Arc.Endpoint F p 0}
    {E : Block} (h : T.Piece γ l r E) : 0 < E.size := by
  rcases h with ⟨L, rfl⟩ | ⟨i, _, _, _, path⟩
  · exact L.positive
  · exact path.size_pos

/-- The packed period block of the subdivision. -/
def Subdivision.block {T : TraceCharts F p a B w P Q} (D : T.Subdivision xy h) : Block := PeriodBlock.pack D.blocks

omit [FiniteDimensional ℂ S] [FiniteDimensional ℂ G] in
/-- The interval from zero to one has at least one piece. -/
theorem Subdivision.nonempty {T : TraceCharts F p a B w P Q} (D : T.Subdivision xy h) :
    0 < D.n := by
  have neq : (0 : Fin (D.n + 1)) ≠ Fin.last D.n := by
    intro eq
    exact zero_ne_one (D.start.symm.trans ((congrArg D.cut eq).trans D.finish))
  exact Nat.pos_of_ne_zero fun e => neq (Fin.ext (by simp [e]))

omit [FiniteDimensional ℂ S] [FiniteDimensional ℂ G] in
/-- Any subdivision gives a nonempty packed chain. -/
theorem Subdivision.positive {T : TraceCharts F p a B w P Q} (D : T.Subdivision xy h) :
    0 < D.block.size :=
  PeriodBlock.pack_pos D.blocks ⟨0, D.nonempty⟩ (Piece.positive T (D.leg _))

set_option maxHeartbeats 400000 in
/-- Sum the finite parts in the original order. No assumption that the
initial or final point is regular is needed. -/
theorem measure [Finite ι]
    (hc : ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (Icc 0 1))
    (h : ∀ t : I, F.central (p, (xy t 0, xy t 1)) = 0) :
    ∃ D : T.Subdivision xy h,
      (fun j => D.block.total j 0) ⬝ᵥ w =
        (∫ t in (0 : ℝ)..1, Arc.rate xy P Q t) +
          (T.shift (xy 1 0, xy 1 1) - T.shift (xy 0 0, xy 0 1)) := by
  let z := fun t => (xy t 0, xy t 1)
  have cont : Continuous (fun t : I => z t) :=
    hc.continuousOn.comp_continuous continuous_subtype_val (fun t => t.property)
  obtain ⟨n, cut, start, finish, mono, cover, _⟩ :=
    Arc.cuts_near_nodes cont a T.inj (CrossingSite.core T.site)
      (CrossingSite.core_open T.site) (CrossingSite.core_centre T.site T.inj)
  let u (i : Fin (n + 1)) := (cut i : ℝ)
  have single (i : Fin n) :
      IntervalIntegrable (Arc.rate xy P Q) volume (u i.castSucc) (u i.succ) ∧
        ∃ E, T.Piece (z ∘ Arc.legTime (u i.castSucc) (u i.succ))
          (T.ends.vertex _ (h (cut i.castSucc))) (T.ends.vertex _ (h (cut i.succ))) E ∧
          (fun j => E.total j 0) ⬝ᵥ w =
            (∫ t in u i.castSucc..u i.succ, Arc.rate xy P Q t) +
              (T.shift (z (u i.succ)) - T.shift (z (u i.castSucc))) := by
    have le : u i.castSucc ≤ u i.succ := mono (Fin.castSucc_le_succ i)
    have sub : uIcc (u i.castSucc) (u i.succ) ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le le]
      exact Icc_subset_Icc (cut i.castSucc).property.1 (cut i.succ).property.2
    apply T.measure_leg (xy := xy) (l := u i.castSucc) (r := u i.succ)
      (hc.mono sub) (fun t ht => h ⟨t, sub ht⟩)
    rcases cover i with reg | ⟨k, site⟩
    · exact Or.inl (fun t ht => reg ⟨t, sub ht⟩ (show t ∈ Icc (u i.castSucc) (u i.succ) from
        (uIcc_of_le le) ▸ ht))
    · exact Or.inr ⟨k, fun t ht => site ⟨t, sub ht⟩ (show t ∈ Icc (u i.castSucc) (u i.succ) from
        (uIcc_of_le le) ▸ ht)⟩
  choose blocks leg value using fun i => (single i).2
  let D : T.Subdivision xy h := ⟨n, cut, start, finish, mono, blocks, leg⟩
  refine ⟨D, ?_⟩
  have total := (PeriodBlock.weighted_shifted blocks w u (fun i => T.shift (z (u i)))
    (h := Arc.rate xy P Q) (fun i => ⟨(single i).1, value i⟩)).2
  simp only [u, start, finish, Set.Icc.coe_zero, Set.Icc.coe_one] at total
  exact total

/-- If no line segment is needed, the endpoint correction cancels
before any comparison with the period matrix. -/
theorem measure_closed [Finite ι]
    (hc : ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (Icc 0 1))
    (h : ∀ t : I, F.central (p, (xy t 0, xy t 1)) = 0)
    (closed : xy 1 = xy 0) :
    ∃ D : T.Subdivision xy h,
      (fun j => D.block.total j 0) ⬝ᵥ w = ∫ t in (0 : ℝ)..1, Arc.rate xy P Q t := by
  obtain ⟨D, eq⟩ := T.measure hc h
  exact ⟨D, by simpa only [closed, sub_self, add_zero] using eq⟩

/-- If the normalization path closes via the joining line, use the
same chart choices on both paths. The two remaining corrections cancel. -/
theorem measure_join [Finite ι]
    (hc : ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (Icc 0 1))
    (h : ∀ t : I, F.central (p, (xy t 0, xy t 1)) = 0)
    {x : ℝ → ℂ} (hx : ContDiffOn ℝ 1 x (Icc 0 1))
    (hl : ∀ t : I, F.central (p, (x t, 0)) = 0)
    (line : ∀ z : ℂ, eval ![z, 0] P = 0)
    (start : xy 1 = ![x 0, 0]) (finish : xy 0 = ![x 1, 0]) :
    ∃ (D : T.Subdivision xy h) (E : T.Subdivision (fun t => ![x t, 0]) hl),
      (fun j => (PeriodBlock.pack ![D.block, E.block]).total j 0) ⬝ᵥ w =
        ∫ t in (0 : ℝ)..1, Arc.rate xy P Q t := by
  obtain ⟨D, eq⟩ := T.measure hc h
  obtain ⟨E, close⟩ := T.measure (xy := fun t => ![x t, 0]) (hx.prodMk contDiffOn_const) hl
  refine ⟨D, E, ?_⟩
  rw [PeriodBlock.weighted_pack, Fin.sum_univ_two]
  change (fun j => D.block.total j 0) ⬝ᵥ w + (fun j => E.block.total j 0) ⬝ᵥ w = _
  rw [Arc.rate_line _ _ _ line] at close
  rw [eq, close, start, finish]
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  abel

end TraceCharts
end Node

end SectionConjecture.LogBound.PlaneAnchor
