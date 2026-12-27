import SectionConjecture.LogBound.SeedEstimates.WireAuxiliaryRay
import SectionConjecture.LogBound.SeedEstimates.WireNamedColumns
import SectionConjecture.LogBound.SeedEstimates.WireHorizontalFrames
import SectionConjecture.LogBound.TraceCharts.PathCoordinates
import Mathlib.Topology.Homotopy.Lifting

/-!
# From the selected arithmetic notes to the named columns

Trmark 164–220, trcal 193–258. Compare the arithmetic notes in the
selected level frames with the issued auxiliary columns. The finite
change of frame at the origin can be any finite invertible matrix.

The input identifies the displayed chart on the ray on the étale
coordinates only. The comparison of the two covers and the choice of
arithmetic notes in the issued program are inputs as well.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState MarkedSystems TraceCharts Specialize
open scoped Grid Alphabet UpperHalfPlane

private theorem lift_aux {T : Type} [TopologicalSpace T] (P : MarkedLines T)
    (μ : unitInterval → T) (cμ : Continuous μ) :
    ∃ p : unitInterval → P.Y, Continuous p ∧
      (∀ z, P.base (p z) = μ z) ∧ ∀ z, p z ∈ P.landing := by
  let h : C(unitInterval, P.dom) :=
    ⟨fun z => ⟨(μ z, P.aux (μ z)), P.aux_mem _⟩,
      (cμ.prodMk (P.aux_cont.comp cμ)).subtype_mk _⟩
  obtain ⟨y, hy⟩ := P.surj (h 0)
  let p := P.cover.liftPath h y hy.symm
  have hp (z) : P.co (p z) = (μ z, P.aux (μ z)) :=
    congrArg Subtype.val (congrFun (P.cover.liftPath_lifts h y hy.symm) z)
  have hb (z) : P.base (p z) = μ z := congrArg Prod.fst (hp z)
  refine ⟨p, p.continuous, hb, fun z => ?_⟩
  change P.z (p z) = P.aux (P.base (p z))
  rw [hb]
  exact congrArg Prod.snd (hp z)

private theorem push_lies {A T : Type} [CommRing A] [TopologicalSpace T]
    (H : UnmarkedBlock A T) {n : ℕ} {y z : H.levels n →+* ℂ} {u : A →+* ℂ} {c : ℂ}
    (hy : H.Lies y u c) (hz : H.Lies z u c) :
    ∃ g, (H.levels n).push g y = z := by
  let ι := y.comp (algebraMap H.C.B (H.levels n))
  have h : z.comp (algebraMap H.C.B (H.levels n)) = ι :=
    H.C.hom_ext (fun f => (hz.base f).trans (hy.base f).symm) (hz.val.trans hy.val.symm)
  let y₀ : Sol ι (H.levels n) := ⟨y, fun _ => rfl⟩
  let z₀ : Sol ι (H.levels n) := ⟨z, RingHom.congr_fun h⟩
  obtain ⟨g, hg⟩ := ((H.levels n).bijective_pushSol y₀).surjective z₀
  exact ⟨g, congrArg Sol.toRingHom hg⟩

section Base

variable {A T : Type} [CommRing A] [TopologicalSpace T] {ℓ : PrescribedBranch ℂ}
    {σ : qbar →+* ℂ} {b : TensorBand} {w : Wire b ℓ σ}

omit [TopologicalSpace T] in
/-- The displayed chart agrees with the wire on all base functions,
by equality on the étale coordinates and agreement at the start. -/
theorem baseRay_eq {wet : w.Wet} {x : Circle}
    {loc : T → A →+* ℂ} {β : A →+* qbar} {base : w.S.A →+* A}
    {μ : unitInterval → T}
    (start : loc (μ 0) = σ.comp β) (origin : β.comp base = w.M.q)
    (moving : ∀ f, Continuous (fun z => loc (μ z) (base f)))
    (coords : ∀ z j, loc (μ z) (base (w.U.u j)) = σ (w.M.q (w.U.u j)) +
      subPt w.s σ (((z : ℝ) : ℂ) • w.palette (pair x 1)) (some j)) (z) :
    (loc (μ z)).comp base = baseRay wet x z := by
  have h₀ : (loc (μ 0)).comp base = baseRay wet x 0 := by
    rw [baseRay_zero, start, ← origin]
    rfl
  have he := EtaleLift.eqOn_of_coords w.U (a := fun z => (loc (μ z)).comp base)
    (b := baseRay wet x) isPreconnected_univ
    (fun f => (moving f).continuousOn) (fun f => (baseRay_continuous wet x f).continuousOn)
    (fun y _ j => (coords y j).trans (baseRay_coord wet x y j).symm) (Set.mem_univ 0) h₀
  exact he (Set.mem_univ z)

/-- The selected lift identifies all base constants at an ordinary
stop. In particular one such stop suffices to identify the origin. -/
theorem origin_of_selected (H : UnmarkedBlock A T) {n : ℕ}
    {β : A →+* qbar} {base : w.S.A →+* A} {e : w.M.F.A →+* H.levels n}
    (base_e : ∀ f, e (Jet.origin w.S.C w.M.F f) = H.baseMap n (base f))
    {k : Fin (w.r.n + 1)} {s : H.levels n →+* qbar}
    (lies : H.Lies s β (β H.C.aux))
    (marked : ∀ f, s (e f) = ((w.γ k).1 f).coeff 0) :
    β.comp base = w.M.q := by
  refine RingHom.ext fun f => ?_
  have h := marked (Jet.origin w.S.C w.M.F f)
  rw [base_e, lies.base] at h
  change β (base f) = ((w.γ k).1 (algebraMap w.S.C.B w.M.F.A
    (algebraMap w.S.A w.S.C.B f))).coeff 0 at h
  rw [(w.γ k).2.base, LocalSplitting.baseSeries_coeff_zero] at h
  exact h

end Base

section Columns

variable {A : Type} [CommRing A] {T : Type} [TopologicalSpace T]
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (H : UnmarkedBlock A T)
    {K : Region} {level : ℕ}

variable {w : Wire (frameBand H K) ℓ σ} {u : w.Letters}
    {wet : w.Wet} {a : u.Program} {x : Circle} {t : T}
    (F : u.Frames wet a x H.brass t) (name : H.I → H.brass.gen.Name)

/-- Read the arithmetic notes at the actual formal markings, through the
chosen level, along a common chart motion to the sampled fibre. -/
theorem columns_of_matchesFrame
    {D : Set T} {loc : T → A →+* ℂ} {fr : H.Frames}
    {β : A →+* qbar} {v : H.Notes}
    (e : w.M.F.A →+* H.levels level) (d : H.group level →* w.M.G)
    (base : w.S.A →+* A)
    (μ : unitInterval → T) (cμ : Continuous μ) (last : μ 1 = t)
    (inside : ∀ z, μ z ∈ D) (shown : H.ShownOn D loc fr)
    (start : loc (μ 0) = σ.comp β)
    (moving : ∀ f, Continuous (fun z => loc (μ z) (base f)))
    (coords : ∀ z j, loc (μ z) (base (w.U.u j)) = σ (w.M.q (w.U.u j)) +
      subPt w.s σ (((z : ℝ) : ℂ) • w.palette (pair x 1)) (some j))
    (sound : H.MatchesFrame v β σ (μ 0) fr)
    (base_e : ∀ f, e (Jet.origin w.S.C w.M.F f) = H.baseMap level (base f))
    (coord_e : e (Jet.coord w.S.C w.M.F) = H.coord level)
    (push : ∀ g (y : H.levels level →+* ℂ),
      w.M.F.push (d g) (y.comp e) = ((H.levels level).push g y).comp e)
    (frame : F.fr = fun y => (fr level y).comp e)
    (size : K.len ≤ level)
    (reduce : a.down.comp d = LevelTorsors.reduce size)
    (zero : ∀ i, w.r.arc (a.pos i).succ = 0)
    (aux : ∀ i, base (w.r.centre (a.pos i).succ) = H.C.aux)
    (selected : H.I → H.levels level →+* qbar)
    (lies : ∀ i, H.Lies (selected i) β (β H.C.aux))
    (marked : ∀ i f, selected i (e f) = ((w.γ (a.pos i).succ).1 f).coeff 0)
    (col : ∀ i, a.col i = fun j =>
      ZMod.castHom (pow_dvd_pow 2 size) (Word K) (v level (selected i) (name i) j)) :
    u.Columns wet F name := by
  obtain ⟨p, cp, hp, land⟩ := lift_aux H.P μ cμ
  have inside' (z) : H.P.base (p z) ∈ D := (hp z).symm ▸ inside z
  let r (z : unitInterval) := (fr level (p z)).comp e
  have cr (f) : Continuous (fun z => r z f) :=
    (shown.cont level (e f)).comp_continuous cp inside'
  have hr (z) : H.Lies (fr level (p z)) (loc (μ z)) (loc (μ z) H.C.aux) := by
    have he := shown.lies level (p z) (inside' z)
    have hz : H.P.z (p z) = H.P.aux (H.P.base (p z)) := land z
    rwa [hz, hp, ← shown.aux _ (inside z)] at he
  apply columnsAlong F name
  intro i
  obtain ⟨q, cq, qb, qz, first, tip⟩ := auxiliary_ray wet x (zero i)
  have start_base := origin_of_selected H base_e (lies i) (marked i)
  have same (z) : (q z).comp (algebraMap w.S.C.B w.M.F.A) =
      (r z).comp (algebraMap w.S.C.B w.M.F.A) := by
    have eq := baseRay_eq (wet := wet) start start_base moving coords z
    apply w.S.C.hom_ext
    · intro f
      change q z (Jet.origin w.S.C w.M.F f) = fr level (p z) (e (Jet.origin w.S.C w.M.F f))
      rw [base_e, (hr z).base]
      exact RingHom.congr_fun ((qb z).trans eq.symm) f
    · change q z (Jet.coord w.S.C w.M.F) = fr level (p z) (e (Jet.coord w.S.C w.M.F))
      rw [coord_e, (hr z).val, qz, ← eq, RingHom.comp_apply, aux]
  refine ⟨p, q, r, cp, land, (hp 1).trans last, cq, cr, same, tip, by rw [frame], ?_⟩
  intro g hg
  have hs : H.Lies (σ.comp (selected i)) (loc (μ 0)) (loc (μ 0) H.C.aux) := by
    rw [start]
    exact ⟨fun f => congrArg σ ((lies i).base f), congrArg σ (lies i).val⟩
  obtain ⟨m, hm⟩ := push_lies H hs (hr 0)
  have q₀ : q 0 = (σ.comp (selected i)).comp e :=
    RingHom.ext fun f => (first f).trans (congrArg σ (marked i f).symm)
  have hd : w.M.F.push (d m) (q 0) = r 0 := by
    rw [q₀, push, hm]
  have := CompositeHeights.countable_cage w.S.C
  have hg' := (w.M.F.unique_push (q 0) (r 0) (same 0)).unique hg hd
  have hv := sound level (selected i) (lies i) m (p 0) (hp 0) (land 0) hm (name i)
  rw [hg', ← MonoidHom.comp_apply, reduce, col]
  let ρ := ZMod.castHom (pow_dvd_pow 2 size) (Word K)
  funext j
  exact ((ρ.map_mulVec m.val (v level (selected i) (name i)) j).symm.trans
    (congrArg ρ (congrFun hv j))).trans (map_intCast ρ _)

/-- Construct the horizontal frames and certify the named columns in
those very frames. The origin identity also covers an empty list of
auxiliary stops. -/
theorem frames_columns_of_matchesFrame (wet : w.Wet) (a : u.Program) (x : Circle)
    {D : Set T} {loc : T → A →+* ℂ} {fr : H.Frames}
    {β : A →+* qbar} {v : H.Notes}
    (e : w.M.F.A →+* H.levels level) (d : H.group level →* w.M.G)
    (base : w.S.A →+* A)
    (μ : unitInterval → T) (cμ : Continuous μ) (last : μ 1 = t)
    (inside : ∀ z, μ z ∈ D) (shown : H.ShownOn D loc fr)
    (start : loc (μ 0) = σ.comp β) (origin : β.comp base = w.M.q)
    (moving : ∀ f, Continuous (fun z => loc (μ z) (base f)))
    (coords : ∀ z j, loc (μ z) (base (w.U.u j)) = σ (w.M.q (w.U.u j)) +
      subPt w.s σ (((z : ℝ) : ℂ) • w.palette (pair x 1)) (some j))
    (sound : H.MatchesFrame v β σ (μ 0) fr)
    (base_e : ∀ f, e (Jet.origin w.S.C w.M.F f) = H.baseMap level (base f))
    (coord_e : e (Jet.coord w.S.C w.M.F) = H.coord level)
    (push : ∀ g (y : H.levels level →+* ℂ),
      w.M.F.push (d g) (y.comp e) = ((H.levels level).push g y).comp e)
    (size : K.len ≤ level)
    (reduce : a.down.comp d = LevelTorsors.reduce size)
    (zero : ∀ i, w.r.arc (a.pos i).succ = 0)
    (aux : ∀ i, base (w.r.centre (a.pos i).succ) = H.C.aux)
    (selected : H.I → H.levels level →+* qbar)
    (lies : ∀ i, H.Lies (selected i) β (β H.C.aux))
    (marked : ∀ i f, selected i (e f) = ((w.γ (a.pos i).succ).1 f).coeff 0)
    (col : ∀ i, a.col i = fun j =>
      ZMod.castHom (pow_dvd_pow 2 size) (Word K) (v level (selected i) (name i) j)) :
    ∃ F : u.Frames wet a x H.brass t,
      F.fr = (fun y => (fr level y).comp e) ∧ u.Columns wet F name := by
  have foot_eq : (loc t).comp base = foot wet x := by
    rw [← last, baseRay_eq (wet := wet) start origin moving coords, baseRay_one]
  obtain ⟨G, hG⟩ := Frames.ofShown H wet a x shown (last ▸ inside 1) e d base base_e
    foot_eq coord_e push (Program.reduce_turn H a d size reduce)
  exact ⟨G, hG, columns_of_matchesFrame H G name e d base μ cμ last inside shown start
    moving coords sound base_e coord_e push hG size reduce zero aux selected lies marked col⟩

end Columns
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
