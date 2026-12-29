import SectionConjecture.LogBound.PlaneAnchor.FaceLocation
import SectionConjecture.LogBound.PlaneAnchor.ReferenceSheet
import SectionConjecture.LogBound.PlaneAnchor.SheetMark
import SectionConjecture.LogBound.PlaneAnchor.SheetWindow

/-!
# Logarithmic lifts of a chart of the plane pencil

For trperiod, Lemma `lem:gen`, C2.12–15, use the inverse of the same
base chart at both centres. A local sheet may start at any mark. On
the section it must start at a prescribed lift of the positive ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open SectionConjecture.LogBound.PlaneAnchor.Transport
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Fintype ι] [Fintype τ]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F)

local notation "par" => ((ι → ℂ) × (τ → ℂ) × ℂ)

/-- A single continuous choice on all logarithms of the small nonzero times. -/
def LogSheet (e : (ι → ℂ) → S.H.Pt) (p : ι → ℂ) (g : τ → ℂ)
    (m : par → ℂ → P.star.U.H.Mark) : Prop :=
  ∃ U ∈ 𝓝 (p, g, (0 : ℂ)),
    Continuous (fun w : ↥(sheetDomain U) => m w.val.1 w.val.2) ∧
    ∀ y ∈ U, ∀ v, Puiseux.q v = y.2.2 →
      P.coords (P.star.U.H.loc (m y v)) =
        eval₂Hom (e y.1).toRingHom (splice y.2.1 y.2.2)

/-- The choice can be prescribed at any one lift in the smaller window.
The neighbourhood is chosen before the point and mark. -/
def ThroughWindow (e : (ι → ℂ) → S.H.Pt) (p : ι → ℂ) (g : τ → ℂ) : Prop :=
  (∃ m, P.LogSheet e p g m) ∧
    ∃ V ∈ 𝓝 (p, g, (0 : ℂ)), ∀ y ∈ V, ∀ v, Puiseux.q v = y.2.2 →
      ∀ s, P.coords (P.star.U.H.loc s) = eval₂Hom (e y.1).toRingHom (splice y.2.1 y.2.2) →
      ∃ m, P.LogSheet e p g m ∧ m y v = s ∧
        Continuous (fun w : ↥(sheetDomain V) => m w.val.1 w.val.2) ∧
        ∀ t ∈ V, ∀ u, Puiseux.q u = t.2.2 →
          P.coords (P.star.U.H.loc (m t u)) =
            eval₂Hom (e t.1).toRingHom (splice t.2.1 t.2.2)

/-- C2.12–15 of #2721, trperiod Lemma `lem:gen`. Apply `face_location` on
a neighbourhood where the inverse base chart is continuous. Use
`sheet_window` and `sheet_mark` over a single smaller open set, including
when the initial mark is prescribed. For the first conjunct use surjectivity
of the marking and nonemptiness of the logarithmic domain. -/
theorem through_window (hF : IsUnit (aeval (R := S.A) (splice (X : τ → MvPolynomial τ S.A) 0) F))
    (p : ι → ℂ) (g : τ → ℂ) (e : (ι → ℂ) → S.H.Pt) (he : HolAt e p) :
    P.ThroughWindow e p g := by
  obtain ⟨B, hol, open_B, mem_B⟩ := eventually_nhds_iff.mp he.eventually
  let T := ↥{y : par | y.1 ∈ B}
  have open_base : IsOpen {y : par | y.1 ∈ B} := open_B.preimage continuous_fst
  have hb : Continuous fun t : T => e t.val.1 := continuous_iff_continuousAt.mpr fun t =>
    (hol _ t.2).continuousAt.comp (f := fun t : T => t.val.1) (by fun_prop)
  let t₀ : T := ⟨(p, g, 0), mem_B⟩
  obtain ⟨U, hU, mem, x, hx⟩ := P.face_location hF (G := fun t : T => t.val.2.1)
    (w := fun t : T => t.val.2.2) hb (by fun_prop) (by fun_prop) t₀ rfl
  obtain ⟨V, -, hV, sub, simply, paths, turn, join⟩ :=
    sheet_window ((open_base.isOpenMap_subtype_val U hU).mem_nhds ⟨t₀, mem, rfl⟩)
  -- The point of the punctured chart below a logarithm.
  have hit (w : ↥(sheetDomain V)) : ∃ t : T, t ∈ U ∧ t.val = w.val.1 := sub w.2.1
  have base (w : ↥(sheetDomain V)) : w.val.1.1 ∈ B := by
    obtain ⟨t, -, ht⟩ := hit w
    exact ht ▸ t.2
  have inside (w : ↥(sheetDomain V)) : (⟨w.val.1, base w⟩ : T) ∈ U := by
    obtain ⟨t, mem, ht⟩ := hit w
    exact (Subtype.ext ht : t = ⟨w.val.1, base w⟩) ▸ mem
  have time (w : ↥(sheetDomain V)) : w.val.1.2.2 ≠ 0 := w.2.2 ▸ Puiseux.q_ne _
  let ℓ : C(↥(sheetDomain V), P.star.U.H.Pt) :=
    ⟨fun w => x ⟨⟨w.val.1, base w⟩, inside w, time w⟩, x.continuous.comp (by fun_prop)⟩
  have coord (w : ↥(sheetDomain V)) : P.coords (ℓ w) =
      eval₂Hom (e w.val.1.1).toRingHom (splice w.val.1.2.1 w.val.1.2.2) := (hx _).1
  have lift (w : ↥(sheetDomain V)) (s : P.star.U.H.Mark) (hs : P.star.U.H.loc s = ℓ w) :
      ∃ m : par → ℂ → P.star.U.H.Mark, m w.val.1 w.val.2 = s ∧
        Continuous (fun w : ↥(sheetDomain V) => m w.val.1 w.val.2) ∧
        ∀ t ∈ V, ∀ u, Puiseux.q u = t.2.2 → P.coords (P.star.U.H.loc (m t u)) =
          eval₂Hom (e t.1).toRingHom (splice t.2.1 t.2.2) := by
    obtain ⟨m, start, down, cont, -⟩ :=
      sheet_mark (fun _ _ => Iff.rfl) turn join P.star.U.H ℓ w s hs
    exact ⟨m, start, cont, fun t ht u hu =>
      (congrArg P.coords (down ⟨(t, u), ht, hu⟩)).trans (coord ⟨(t, u), ht, hu⟩)⟩
  refine ⟨?_, V, hV, fun y hy v hv s hs => ?_⟩
  · obtain ⟨w⟩ : Nonempty ↥(sheetDomain V) := inferInstance
    obtain ⟨s, hs⟩ := P.star.U.H.surjective (ℓ w)
    obtain ⟨m, -, sheet⟩ := lift w s hs
    exact ⟨m, V, hV, sheet⟩
  · let w : ↥(sheetDomain V) := ⟨(y, v), hy, hv⟩
    obtain ⟨m, start, sheet⟩ := lift w s (P.coords_inj (hs.trans (coord w).symm))
    exact ⟨m, ⟨V, hV, sheet⟩, start, sheet⟩

/-- C2.12–15 of #2721, trperiod Lemma `lem:gen`. Recover the exact
point of the unpunctured chart from the three groups of coordinates.
Use `P.away` and `P.coeff` to check equality on the polynomial generators. -/
theorem LogSheet.projects {P : PlaneChart S z F}
    {e : (ι → ℂ) → S.H.Pt} {p : ι → ℂ} {g : τ → ℂ} {m : par → ℂ → P.star.U.H.Mark}
    (h : P.LogSheet e p g m) (x : P.Y.Pt)
    (atBase : P.x.pt x ∘ z = p) (atFree : ∀ i, x (P.p (X (some i))) = g i)
    (atTime : x (P.p (X none)) = 0)
    (left : ∀ᶠ t : S.H.Pt in 𝓝 (P.x.pt x), e (t ∘ z) = t) :
    ∀ᶠ y in 𝓝 x, ∀ v, Puiseux.q v = y (P.p (X none)) →
      P.star.loc.pt (P.star.U.H.loc (m (P.x.pt y ∘ z,
        fun i => y (P.p (X (some i))), y (P.p (X none))) v)) = y := by
  obtain ⟨U, hU, -, hm⟩ := h
  have hc : Continuous fun y : P.Y.Pt => ((P.x.pt y ∘ z,
      fun i => y (P.p (X (some i))), y (P.p (X none))) : par) :=
    (continuous_pi fun i => (Sol.continuous_apply (z i)).comp P.x.pt.continuous).prodMk
      ((continuous_pi fun i => Sol.continuous_apply (P.p (X (some i)))).prodMk
        (Sol.continuous_apply (P.p (X none))))
  have near : ∀ᶠ y : P.Y.Pt in 𝓝 x, ((P.x.pt y ∘ z,
      fun i => y (P.p (X (some i))), y (P.p (X none))) : par) ∈ U := by
    refine hc.continuousAt.eventually_mem ?_
    rwa [atBase, funext atFree, atTime]
  filter_upwards [near, P.x.pt.continuous.continuousAt.eventually left] with y hy back
  intro v hv
  have read := hm _ hy v hv
  rw [back] at read
  apply Sol.ext
  let := P.p.toRingHom.toAlgebra
  have := P.away
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers F)
    (j := (P.star.loc.pt (P.star.U.H.loc (m _ v))).toRingHom) (k := y.toRingHom) ?_)
  refine Eq.trans read (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_)
  · rw [eval₂Hom_C]
    exact congrArg y (P.coeff a)
  · rw [eval₂Hom_X']
    cases i <;> rfl

/-- C2.12–15 of #2721, trperiod Lemma `lem:gen`. Apply `reference_sheet`
with `P.coords_inj` on a disc lying in the window of the second conjunct.
Use that window at one positive cut. Its chosen sheet then follows the
prescribed ray and gives the endpoint of every positive turn there. -/
theorem ThroughWindow.on_section {P : PlaneChart S z F}
    {e : (ι → ℂ) → S.H.Pt} {p : ι → ℂ} (h : P.ThroughWindow e p 0)
    (l : I → ℂ) (t : I → P.star.U.H.Mark)
    (hl : ContinuousOn l (Set.Ioi 0)) (ht : ContinuousOn t (Set.Ioi 0))
    (lim : Tendsto (fun i => Puiseux.q (l i)) (𝓝[>] 0) (𝓝 0))
    (base : ∀ i, 0 < i → P.coords (P.star.U.H.loc (t i)) =
      eval₂Hom (e p).toRingHom (splice (0 : τ → ℂ) (Puiseux.q (l i)))) :
    ∃ m, P.LogSheet e p 0 m ∧
      ∀ᶠ i in 𝓝[>] (0 : I), m (p, 0, Puiseux.q (l i)) (l i) = t i ∧
        ∀ u (γ : Path (t i) u), (∀ j : I, P.coords (P.star.U.H.loc (γ j)) =
          eval₂Hom (e p).toRingHom (splice (0 : τ → ℂ) (Puiseux.q (l i + (j : ℂ))))) →
          m (p, 0, Puiseux.q (l i)) (l i + 1) = u := by
  obtain ⟨-, V, hV, pick⟩ := h
  have axis : Continuous fun w : ℂ => ((p, 0, w) : par) := by fun_prop
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp (axis.continuousAt.preimage_mem_nhds hV)
  have inside {v : ℂ} (hv : ‖Puiseux.q v‖ < ε) : ((p, 0, Puiseux.q v) : par) ∈ V :=
    sub (mem_ball_zero_iff.mpr hv)
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  obtain ⟨c, ⟨hc, follow⟩, pos⟩ := ((reference_sheet P.star.U.H P.coords P.coords_inj
    (fun w => eval₂Hom (e p).toRingHom (splice (0 : τ → ℂ) w)) l t hl ht lim base hε).and
      self_mem_nhdsWithin).exists
  obtain ⟨m, sheet, start, cont, coord⟩ := pick _ (inside hc) (l c) rfl (t c) (base c pos)
  have path : Continuous fun v : ↥{v : ℂ | ‖Puiseux.q v‖ < ε} =>
      (⟨((p, 0, Puiseux.q v.val), v.val), inside v.2, rfl⟩ : ↥(sheetDomain V)) := by
    fun_prop
  have along := follow (fun v => m (p, 0, Puiseux.q v) v)
    (continuousOn_iff_continuous_domRestrict.mpr (cont.comp path))
    (fun v hv => coord _ (inside hv) v rfl) start
  refine ⟨m, sheet, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT pos] with i hi
  obtain ⟨here, there⟩ := along i hi.1 hi.2
  refine ⟨here, fun u γ hγ => ?_⟩
  have last := there u γ hγ
  rwa [Puiseux.q_add_one] at last

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
