import SectionConjecture.LogBound.TraceCharts.SheetContinuation
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Room

/-!
# Markings of the level from the sheets of a root room

Part (I4b) of #2120 (comments 8093571961 and 8093799415). OAI's root room
`r : Room c F e` is finite étale over `r.D = A[X]` localized at `shade`, and the level `F`
maps to its localization `r.M` at the peg (`X` at a cusp, `1` at an ordinary vertex)
by `r.take`. So a point `pt` of the room where the peg does not vanish gives a marking of the
level, `RoomMarks.mark r pt` (oai-miner's `Γ_j = κ.comp r.take`, with `κ` from `r.pass`).
* `mark_base`, `mark_line`: it lies over the base point and sends the line coordinate to
  `c + X ^ e`, both read off at `pt`.
* `exists_mark_mul`: for each `f` one numerator `x` and one exponent `n` serve all points,
  `mark r pt f * pt peg ^ n = pt x` (`r.clear`, the numerator identity with the peg).
* `markFamily`, `differentiableOn_markFamily`: along a holomorphic family of points of the
  room, for example a continued sheet (`DiskSheets.through`), the markings are holomorphic
  wherever the peg does not vanish. Elsewhere `markFamily` takes a fixed marking `q₀`, so that
  it is a family of ring maps, as `GateHolo.holo_gate` needs.
* `basePoint`, `baseFamily`, `analyticAt_baseFamily`: the points of `r.D` over a point `a` of
  `A` and a value `t` of the room variable, moving holomorphically with `(a, t)`. Above them
  the marking lies over `a`, sends the line coordinate to `a c + t ^ e`
  (`mark_base_of_above`, `mark_line_of_above`), and the peg is a unit when `t ≠ 0` at a cusp
  (`peg_ne_zero_of_above`).
* `sheetMarks`: the markings along the sheet of the room through a central point, over a
  polydisk on which the base point moves holomorphically (`DiskSheets.nonempty`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial Metric

namespace RoomMarks

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A}
  {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)

/-- The point of the punctured room `r.M` given by a point of the room where the peg does not
vanish (`r.pass` over `ℂ`). -/
def punct (pt : r.E →+* ℂ) (h : pt r.peg ≠ 0) : r.M →+* ℂ :=
  haveI := r.away
  IsLocalization.Away.lift r.peg (isUnit_iff_ne_zero.mpr h)

theorem punct_algebraMap (pt : r.E →+* ℂ) (h : pt r.peg ≠ 0) (x : r.E) :
    punct r pt h (algebraMap r.E r.M x) = pt x := by
  have := r.away
  exact IsLocalization.Away.lift_eq _ _ x

/-- The marking of the level at a point of the room where the peg does not vanish. -/
def mark (pt : r.E →+* ℂ) (h : pt r.peg ≠ 0) : F →+* ℂ :=
  (punct r pt h).comp r.take

/-- The marking lies over the base point read off at `pt`. -/
theorem mark_base (pt : r.E →+* ℂ) (h : pt r.peg ≠ 0) (a : A) :
    mark r pt h (algebraMap C.B F (algebraMap A C.B a)) = pt (r.rail (Polynomial.C a)) := by
  rw [mark, RingHom.comp_apply, r.base, punct_algebraMap]
  rfl

/-- The marking sends the line coordinate to `c + X ^ e`, read off at `pt`. -/
theorem mark_line (pt : r.E →+* ℂ) (h : pt r.peg ≠ 0) :
    mark r pt h (algebraMap C.B F C.w) = pt (r.rail (Polynomial.C c + X ^ e.val)) := by
  rw [mark, RingHom.comp_apply, r.line, punct_algebraMap]
  rfl

/-- **The numerator identity.** One numerator and one power of the peg serve all points. -/
theorem exists_mark_mul (f : F) :
    ∃ (x : r.E) (n : ℕ), ∀ (pt : r.E →+* ℂ) (h : pt r.peg ≠ 0),
      mark r pt h f * pt r.peg ^ n = pt x := by
  obtain ⟨x, n, hx⟩ := r.clear (r.take f)
  refine ⟨x, n, fun pt h => ?_⟩
  have := congrArg (punct r pt h) hx
  rwa [map_mul, map_pow, punct_algebraMap, punct_algebraMap] at this

/-- The marking as a quotient by a power of the peg. -/
theorem exists_mark_eq_div (f : F) :
    ∃ (x : r.E) (n : ℕ), ∀ (pt : r.E →+* ℂ) (h : pt r.peg ≠ 0),
      mark r pt h f = pt x / pt r.peg ^ n := by
  obtain ⟨x, n, hx⟩ := exists_mark_mul r f
  exact ⟨x, n, fun pt h => by rw [eq_div_iff (pow_ne_zero _ h), hx]⟩

/-- The markings along a family of points of the room, with the fixed marking `q₀` where the
peg vanishes. -/
def markFamily {T : Type} (H : T → r.E →+* ℂ) (q₀ : F →+* ℂ) : T → F →+* ℂ := by
  classical
  exact fun t => if h : H t r.peg ≠ 0 then mark r (H t) h else q₀

theorem markFamily_of_ne {T : Type} (H : T → r.E →+* ℂ) (q₀ : F →+* ℂ) {t : T}
    (h : H t r.peg ≠ 0) : markFamily r H q₀ t = mark r (H t) h := by
  unfold markFamily
  split_ifs
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The markings along a holomorphic family of points are holomorphic** wherever the peg
does not vanish. -/
theorem differentiableOn_markFamily (H : E → r.E →+* ℂ) (q₀ : F →+* ℂ) {U : Set E}
    (hH : ∀ x, DifferentiableOn ℂ (fun t => H t x) U) (hU : ∀ t ∈ U, H t r.peg ≠ 0) (f : F) :
    DifferentiableOn ℂ (fun t => markFamily r H q₀ t f) U := by
  obtain ⟨x, n, hx⟩ := exists_mark_eq_div r f
  refine ((hH x).mul (((hH r.peg).pow n).inv fun t ht => pow_ne_zero _ (hU t ht))).congr
    fun t ht => ?_
  rw [markFamily_of_ne r H q₀ (hU t ht), hx, div_eq_mul_inv]
  rfl

/-- The markings along a holomorphic family of points are holomorphic at every point where
the peg does not vanish. -/
theorem analyticAt_markFamily (H : E → r.E →+* ℂ) (q₀ : F →+* ℂ) {t₀ : E}
    (hH : ∀ x, AnalyticAt ℂ (fun t => H t x) t₀) (h₀ : H t₀ r.peg ≠ 0) (f : F) :
    AnalyticAt ℂ (fun t => markFamily r H q₀ t f) t₀ := by
  obtain ⟨x, n, hx⟩ := exists_mark_eq_div r f
  have hne : ∀ᶠ t in nhds t₀, H t r.peg ≠ 0 :=
    (hH r.peg).continuousAt.eventually_ne h₀
  refine ((hH x).div ((hH r.peg).pow n) (pow_ne_zero _ h₀)).congr ?_
  filter_upwards [hne] with t ht
  rw [markFamily_of_ne r H q₀ ht, hx]
  rfl

/-! ### Points of the base of the room -/

omit [Group G] in
/-- A polynomial evaluated along holomorphic families is holomorphic. -/
theorem analyticAt_eval₂ {a : E → A →+* ℂ} {t : E → ℂ} {t₀ : E}
    (ha : ∀ x, AnalyticAt ℂ (fun z => a z x) t₀) (ht : AnalyticAt ℂ t t₀) (P : A[X]) :
    AnalyticAt ℂ (fun z => P.eval₂ (a z) (t z)) t₀ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n b =>
    simp only [eval₂_monomial]
    exact (ha b).mul (ht.pow n)

/-- The point of the base `r.D` over a point `a` of `A` and a value `t` of the room variable,
where `shade` does not vanish. -/
def basePoint (a : A →+* ℂ) (t : ℂ) (h : (shade C c e).eval₂ a t ≠ 0) : r.D →+* ℂ :=
  IsLocalization.Away.lift (shade C c e) (g := Polynomial.eval₂RingHom a t)
    (isUnit_iff_ne_zero.mpr h)

theorem basePoint_algebraMap (a : A →+* ℂ) (t : ℂ) (h : (shade C c e).eval₂ a t ≠ 0)
    (P : A[X]) : basePoint r a t h (algebraMap A[X] r.D P) = P.eval₂ a t :=
  IsLocalization.Away.lift_eq _ _ P

variable {a : A →+* ℂ} {t : ℂ} {ht : (shade C c e).eval₂ a t ≠ 0} {pt : r.E →+* ℂ}

theorem rail_of_above (hpt : ∀ x, pt (algebraMap r.D r.E x) = basePoint r a t ht x)
    (P : A[X]) : pt (r.rail P) = P.eval₂ a t := by
  rw [Room.rail, RingHom.comp_apply, hpt, basePoint_algebraMap]

/-- Above `basePoint a t`, the peg is `t` at a cusp and `1` at an ordinary vertex. -/
theorem peg_ne_zero_of_above (hpt : ∀ x, pt (algebraMap r.D r.E x) = basePoint r a t ht x)
    (hu : c ∈ C.holes → t ≠ 0) : pt r.peg ≠ 0 := by
  classical
  rw [Room.peg, rail_of_above r hpt, notch]
  split_ifs with h
  · rw [eval₂_X]
    exact hu h
  · simp

/-- **Above `basePoint a t`, the marking lies over `a`.** -/
theorem mark_base_of_above (hpt : ∀ x, pt (algebraMap r.D r.E x) = basePoint r a t ht x)
    (h : pt r.peg ≠ 0) (x : A) :
    mark r pt h (algebraMap C.B F (algebraMap A C.B x)) = a x := by
  rw [mark_base, rail_of_above r hpt, eval₂_C]

/-- **Above `basePoint a t`, the marking sends the line coordinate to `a c + t ^ e`.** -/
theorem mark_line_of_above (hpt : ∀ x, pt (algebraMap r.D r.E x) = basePoint r a t ht x)
    (h : pt r.peg ≠ 0) : mark r pt h (algebraMap C.B F C.w) = a c + t ^ e.val := by
  rw [mark_line, rail_of_above r hpt, eval₂_add, eval₂_C, eval₂_X_pow]

/-- The base points of the room along a family, with `p₀` where `shade` vanishes. -/
def baseFamily {T : Type} (a : T → A →+* ℂ) (t : T → ℂ) (p₀ : r.D →+* ℂ) :
    T → r.D →+* ℂ := by
  classical
  exact fun z => if h : (shade C c e).eval₂ (a z) (t z) ≠ 0 then basePoint r (a z) (t z) h
    else p₀

theorem baseFamily_of_ne {T : Type} (a : T → A →+* ℂ) (t : T → ℂ) (p₀ : r.D →+* ℂ) {z : T}
    (h : (shade C c e).eval₂ (a z) (t z) ≠ 0) :
    baseFamily r a t p₀ z = basePoint r (a z) (t z) h := by
  unfold baseFamily
  split_ifs
  rfl

/-- **The base points move holomorphically** along holomorphic families, where `shade` does
not vanish. This is the hypothesis of `DiskSheets.nonempty`. -/
theorem analyticAt_baseFamily {a : E → A →+* ℂ} {t : E → ℂ} (p₀ : r.D →+* ℂ) {t₀ : E}
    (ha : ∀ x, AnalyticAt ℂ (fun z => a z x) t₀) (ht : AnalyticAt ℂ t t₀)
    (h₀ : (shade C c e).eval₂ (a t₀) (t t₀) ≠ 0) (d : r.D) :
    AnalyticAt ℂ (fun z => baseFamily r a t p₀ z d) t₀ := by
  obtain ⟨⟨P, ⟨_, ⟨k, rfl⟩⟩⟩, hd⟩ := IsLocalization.surj (Submonoid.powers (shade C c e)) d
  simp only [map_pow] at hd
  have hs := analyticAt_eval₂ ha ht (shade C c e)
  have hne : ∀ᶠ z in nhds t₀, (shade C c e).eval₂ (a z) (t z) ≠ 0 :=
    hs.continuousAt.eventually_ne h₀
  refine ((analyticAt_eval₂ ha ht P).div (hs.pow k) (pow_ne_zero _ h₀)).congr ?_
  filter_upwards [hne] with z hz
  have h := congrArg (basePoint r (a z) (t z) hz) hd
  rw [map_mul, map_pow, basePoint_algebraMap, basePoint_algebraMap] at h
  simp only [Pi.div_apply, Pi.pow_apply]
  rw [baseFamily_of_ne r a t p₀ hz, ← h, mul_div_assoc, div_self (pow_ne_zero _ hz), mul_one]

/-! ### Along the sheet through a central point -/

variable {σ : Type} [Fintype σ] {c₀ : σ → ℂ} {ρ : ℝ} {p : (σ → ℂ) → r.D →+* ℂ}

/-- The room has its sheets over every polydisk on which the base point moves
holomorphically. -/
theorem nonempty_sheets [IsDomain r.D] (hρ : 0 < ρ)
    (hp : ∀ x, AnalyticOnNhd ℂ (fun z => p z x) (ball c₀ ρ)) :
    Nonempty (DiskSheets r.E c₀ ρ p) :=
  DiskSheets.nonempty hρ hp

/-- **The continued markings.** Along the sheet of the room through the central point `δ₀`,
the markings of the level, with `q₀` where the peg vanishes. -/
def sheetMarks (S : DiskSheets r.E c₀ ρ p) (hρ : 0 < ρ) (δ₀ : r.E →+* ℂ)
    (hδ₀ : ∀ x, δ₀ (algebraMap r.D r.E x) = p c₀ x) (q₀ : F →+* ℂ) :
    (σ → ℂ) → F →+* ℂ :=
  markFamily r (S.b (S.through hρ δ₀ hδ₀)) q₀

/-- The continued markings are holomorphic on the polydisk wherever the peg does not
vanish. -/
theorem differentiableOn_sheetMarks (S : DiskSheets r.E c₀ ρ p) (hρ : 0 < ρ)
    (δ₀ : r.E →+* ℂ) (hδ₀ : ∀ x, δ₀ (algebraMap r.D r.E x) = p c₀ x) (q₀ : F →+* ℂ)
    {U : Set (σ → ℂ)} (hU : U ⊆ ball c₀ ρ)
    (hpeg : ∀ z ∈ U, S.b (S.through hρ δ₀ hδ₀) z r.peg ≠ 0) (f : F) :
    DifferentiableOn ℂ (fun z => sheetMarks r S hρ δ₀ hδ₀ q₀ z f) U :=
  differentiableOn_markFamily r _ q₀
    (fun x => ((S.analyticOnNhd_through hρ δ₀ hδ₀ x).differentiableOn).mono hU) hpeg f

/-- At a point where the peg does not vanish, the continued marking is the marking of the
continued sheet. -/
theorem sheetMarks_of_ne (S : DiskSheets r.E c₀ ρ p) (hρ : 0 < ρ) (δ₀ : r.E →+* ℂ)
    (hδ₀ : ∀ x, δ₀ (algebraMap r.D r.E x) = p c₀ x) (q₀ : F →+* ℂ) {z : σ → ℂ}
    (h : S.b (S.through hρ δ₀ hδ₀) z r.peg ≠ 0) :
    sheetMarks r S hρ δ₀ hδ₀ q₀ z = mark r (S.b (S.through hρ δ₀ hδ₀) z) h :=
  markFamily_of_ne r _ q₀ h

end RoomMarks

end

end SectionConjecture.LogBound.TraceCharts
