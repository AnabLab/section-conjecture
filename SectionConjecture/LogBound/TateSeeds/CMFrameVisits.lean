import SectionConjecture.LogBound.TateSeeds.CMFrameRays

/-!
# Booked scalar visits on the measured rays

Trmark 194–220 and trcal 194–258. Use the ticket of the logarithmic
marking throughout the sampling circle. The endpoint on the line is
identified by the two measured coordinates. The visit, annular test
and closed trip use its prescribed full frame.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration MarkedSystems DigitWindows ScalarFrame
open scoped Grid Alphabet UpperHalfPlane Classical

variable {b : TensorBand} {w : CuspRoute Unit}
    {H : Hall} {C : Cage H} {X : ArithmeticSystem 2 C.W b.n} {I : X.Integral}
    {F : ArithmeticSystem.TorsorFrame I} {n : ℕ} {level : TableLevel w.M C (F.T n)}
    {σ : qbar →+* ℂ} {Q : Pool}

/-- Already at one sample the evaluation on all frame functions
determines the formal ticket. A prescribed sheet can only be used
unchanged if it agrees with the nomination of the chosen marking. -/
theorem ticket_rigidity (st : w.Stops) {S : Bool → ℝ}
    (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
    (θ : Circle) (u v : w.M.MixedMarking w.U)
    (eq : ∀ f, eval σ (Q.tint S (pair 1 θ) ∘ cuspSlot) ((TateSeeds.fibre w.U).run (u.1 f)) =
      eval σ (Q.tint S (pair 1 θ) ∘ cuspSlot) ((TateSeeds.fibre w.U).run (v.1 f))) :
    u = v := by
  have init : IsVertex w.M w.U w.S.c Polynomial.X (w.γ 0).1 :=
    (congrArg₂ (fun c a => IsVertex w.M w.U c a (w.γ 0).1) st.start st.arc).mp (w.γ 0).2
  rw [isVertex_iff_isMixed] at init
  obtain ⟨g, left⟩ := w.M.exists_push_eq w.U ⟨_, init⟩ u
  obtain ⟨h, right⟩ := w.M.exists_push_eq w.U ⟨_, init⟩ v
  let p := markedAt wet θ 0
  have he : w.M.F.push g p = w.M.F.push h p := by
    rw [← left, ← right] at eq
    exact RingHom.ext fun f => eq f
  have same : g = h := by
    have := CompositeHeights.countable_cage w.S.C
    refine (w.M.F.unique_push p (w.M.F.push h p) ?_).unique he rfl
    exact RingHom.ext fun f => (congrArg p ((w.M.F.act h⁻¹).commutes f)).symm
  exact Subtype.ext (left.symm.trans
    ((congrArg (fun g => w.M.F.push g (w.γ 0).1) same).trans right))

variable (F level) in
/-- Keep the prescribed algebraic ticket even when it precedes the
choice of embedding. Its shift `D` is fixed first. The change `A` to
the logarithmic marking depends on the lift of the centre, and works
at every phase and depth. On the ticket itself it acts inversely. -/
theorem ticket_with_change (st : w.Stops) (ticket : w.M.MixedMarking w.U) :
    let deck := onLevel (b := b) (w := w) F level
    ∃ D : GL b.n ℤ_[2],
      w.M.F.push (deck D) (w.γ 0).1 = ticket.1 ∧
      w.M.F.push (deck D) (w.γ (Fin.last w.r.n)).1 = ticket.1 ∧
    ∀ (σ : qbar →+* ℂ) (U : C.TangentialMarking) (x : H.Mark),
      (H.loc x).toRingHom.comp level.base.toRingHom = σ.comp w.M.q →
      level.base w.S.c = 0 →
      level.base '' (w.S.C.holes : Set w.S.A) = (C.holes : Set H.A) →
    ∃ A : GL b.n ℤ_[2], ∀ (ℓ : PrescribedBranch ℂ) (Q : Pool),
      Q.e = w.M.e → Q.e = ℓ.d →
    ∀ (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint ℓ.S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
      {k R : ℝ}, Cleared wet k R → ∀ (θ : Circle),
      let τ := M5.cuspLog ℓ (M5.rootAngle ℓ (pair 1 θ))
      ∃ ok : C.Good x τ,
      let m := (markedRay U x ok).lift 1
      w.M.F.push (deck (A * D)) (markedAt wet θ 0) =
        (F.frame n m).toRingHom.comp level.read.toRingHom ∧
      ∀ f, eval σ (Q.tint ℓ.S (pair 1 θ) ∘ cuspSlot) ((TateSeeds.fibre w.U).run (ticket.1 f)) =
        (F.T n).push (ArithmeticSystem.toDigitRing n (A⁻¹))
          (F.frame n m).toRingHom (level.read f) := by
  intro deck
  obtain ⟨D, first, last, read⟩ := ticket_shift (b := b) (w := w) F level st ticket
  refine ⟨D, first, last, ?_⟩
  intro σ U x base cusp holes
  obtain ⟨nom, onRay⟩ := at_samples (L := b) (w := w) U x F level st base cusp holes
  obtain ⟨E, -, -, matchNom⟩ := ticket_shift (b := b) (w := w) F level st nom
  let A := E * D⁻¹
  have change : A * D = E := inv_mul_cancel_right E D
  refine ⟨A, ?_⟩
  intro ℓ Q order depth wet k R cl θ τ
  obtain ⟨ok, hit⟩ := onRay ℓ Q order depth wet cl θ
  refine ⟨ok, ?_⟩
  intro m
  have frame : w.M.F.push (deck (A * D)) (markedAt wet θ 0) =
      (F.frame n m).toRingHom.comp level.read.toRingHom := by
    rw [change]
    exact RingHom.ext fun f => (matchNom wet θ f).trans (hit f)
  refine ⟨frame, fun f => (read wet θ f).symm.trans ?_⟩
  suffices w.M.F.push (deck D) (markedAt wet θ 0) =
      ((F.T n).push (ArithmeticSystem.toDigitRing n (A⁻¹)) (F.frame n m).toRingHom).comp
        level.read.toRingHom from RingHom.congr_fun this f
  rw [← level.push]
  change _ = w.M.F.push (deck (A⁻¹)) ((F.frame n m).toRingHom.comp level.read.toRingHom)
  rw [← frame, ← Torsor.push_mul, ← map_mul, inv_mul_cancel_left]

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {loc : T → H.A →+* ℂ}
    {p : HallFrames.Placement C P loc} {B : MarkedBlock P b.n} {E : ArchChart B}
    {size : b.R.len ≤ n} {Z : Type} {c : ShearRoutes B.gen Z}
    {o : ExcursionOrder (fun i => (c.line i).n) w.r.n}
    {ℓ : PrescribedBranch ℂ} {N d : ℕ} {col : b.n → b.n → Word b.R}

private theorem endpoint (U : C.TangentialMarking) (x : H.Mark)
    {τ : ℂ} (ok : C.Good x τ) (p : HallFrames.Placement C P loc)
    {t : T} (s : HyperbolicMarking P t) (place : loc t = (H.loc x).toRingHom)
    (point : (s.p s.start).val = MarkedSystems.Puiseux.q τ) :
    C.W.loc ((markedRay U x ok).lift 1) = C.W.loc (p.mark s.atMark) := by
  rw [(markedRay_end U x ok).1]
  apply C.pt_ext
  · rw [U.base _ _ ok]
    refine Sol.ext fun r => ?_
    change H.loc x r = C.W.loc (p.mark s.atMark) (algebraMap H.A C.B r)
    rw [p.base, HyperbolicMarking.atMark, s.loft.base]
    exact (RingHom.congr_fun place r).symm
  · rw [U.w _ _ ok, p.val, HyperbolicMarking.atMark, s.loft.coord, point]

/-- The comparison premise of `on_ticket` is discharged on the actual
marked rays. The lift is chosen at the full level before the circle
argument. The two endpoint equations involve only the measured base
and the logarithm of the cusp coordinate. -/
theorem Prescribed.on_scalar
    (pick : Prescribed (b := b) (w := w) F level size p E c o Q ℓ.S N d col)
    (U : C.TangentialMarking) (x : H.Mark)
    (st : w.Stops) (order : Q.e = w.M.e) (depth : Q.e = ℓ.d)
    (base : (H.loc x).toRingHom.comp level.base.toRingHom = σ.comp w.M.q)
    (cusp : level.base w.S.c = 0)
    (holes : level.base '' (w.S.C.holes : Set w.S.A) = (C.holes : Set H.A)) :
    ∃ (ticket : w.M.MixedMarking w.U) (D : GL b.n ℤ_[2]),
      let g := onLevel (b := b) (w := w) F level D
      w.M.F.push g (w.γ 0).1 = ticket.1 ∧
      w.M.F.push g (w.γ (Fin.last w.r.n)).1 = ticket.1 ∧
    ∀ (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint ℓ.S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
      {k R : ℝ}, Cleared wet k R → ∀ (θ : Circle),
      let τ := M5.cuspLog ℓ (M5.rootAngle ℓ (pair 1 θ))
      ∃ ok : C.Good x τ,
      let ray := markedRay U x ok
      ray.ray.z 1 = τ ∧
      w.M.F.push g (markedAt wet θ 0) =
        (F.frame n (ray.lift 1)).toRingHom.comp level.read.toRingHom ∧
    ∀ {t : T} (s : HyperbolicMarking P t), loc t = (H.loc x).toRingHom →
      (s.p s.start).val = MarkedSystems.Puiseux.q τ →
      ∃ e : C.W.loc (ray.lift 1) = C.W.loc (p.mark s.atMark),
    ∀ (f : Z → ℂ) (y : P.Y), P.base y = t → c.Sings f y → P.z y = 1 →
      (∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
        σ (w.M.q (w.r.centre j)) = o.coord (P.z y) (P.aux (P.base y)) f j) →
      c.mat.det.natAbs ≤ N → Reduces b.n N d → ∀ {N' : ℕ}, E.Plays N' →
      let table := sheetTable (b := b) (w := w) F level size o.pos col
      let rows := Rows.ofTable (w := w) table o.inside
      let z := visitGrade (b := b) E s (I.trZ (ray.lift 1) (p.mark s.atMark) (C.W.dock e)) D
      z.Regular ∧ Nonempty (w.Rim Q ℓ.S σ rows.ρ rows.shear d) ∧
      ∀ {a : ThermalData k} {temp : Therm} (W : GridW a temp) {ε M : ℝ} {L h : ℕ},
      P.Punctured → PairingBounds b z.B W R ε h → w.S.C.holes.card ≤ h →
      1 ≤ w.C → (w.C : ℝ) ≤ R → 2*w.r.n+1 ≤ L →
      (∀ z' ∈ P.landing, P.base z' = t →
        ∀ i, FrameBound (E.B z') (E.F z') (B.gen.note (c.name i) z') M) →
      radius b.I temp.width M ≤ R →
      Nonempty (w.Shifted (b := b) (markedAt wet θ) rows.ρ rows.shear
        (HodgeState.labels z b.R).toEquiv W z.B z.F R ε L) := by
  obtain ⟨ticket, read⟩ := at_samples (w := w) (L := b) U x F level st base cusp holes
  obtain ⟨D, first, last, use⟩ := pick.on_ticket st order ticket
  refine ⟨ticket, D, ?_⟩
  intro g
  refine ⟨first, last, ?_⟩
  intro wet k R cl θ τ
  obtain ⟨ok, hit⟩ := read ℓ Q order depth wet cl θ
  refine ⟨ok, ?_⟩
  intro ray
  refine ⟨(markedRay_end U x ok).2, ?_, ?_⟩
  · refine RingHom.ext fun f => ?_
    have h := hit f
    rw [← first] at h
    exact h
  intro t s place point
  have e := endpoint U x ok p s place point
  refine ⟨e, ?_⟩
  intro f y ht sings start centres det red N' plays
  have zero : σ (w.M.q w.S.c) = 0 := by
    have h : H.loc x (level.base w.S.c) = σ (w.M.q w.S.c) := RingHom.congr_fun base w.S.c
    rw [cusp, map_zero] at h
    exact h.symm
  exact use wet cl θ (ray.lift 1) hit s e f y ht sings (by rw [start, zero, zero_add])
    centres det red plays

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
