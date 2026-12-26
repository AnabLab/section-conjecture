import SectionConjecture.LogBound.TraceCharts.RoomMarks
import SectionConjecture.LogBound.TraceCharts.SheetAlgebras

/-!
# Sheets of a root room over moving base points

Part (I4b) of #2120 (plan in comment 8094345431, steps 2 and 3). Let `r : Room c F e` be a
root room over `A`, and let `base : A →+* E` keep the vertex apart from the other holes
(`SheetAlgebras.ClearOver`). The room's base points `RoomMarks.basePoint` over a point
`a` of `A` and a value `t` of the room variable give the polydisk sheets of the room, and
through them the continued markings (`RoomMarks.sheetMarks`).
* `basePoint_central`, `baseFamily_central`: over `(χ ∘ base, 0)` the base point is
  `χ ∘ central r h`, the central map of (I4a).
* `exists_roomSheets`: the room has its sheets over a small polydisk around every point
  where the base family moves holomorphically and `shade` does not vanish.
* `eqOn_central_slice`: along a slice of the polydisk on which the base point is central,
  every sheet of the room is a sheet of (I4a)'s sheet algebra `SheetAlgebras.Sheet r h` over
  `E`, restricted along `SheetAlgebras.res`, as soon as it is at one point of the slice.

The holomorphic base points `a` over the moving chart come from
`EtaleLift.exists_movingLift`; at `σ = 0` they are `χ ∘ base`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial Metric Filter Topology SheetAlgebras

namespace RoomSheets

variable {A G E : Type} [CommRing A] [Group G] [CommRing E] {C : PuncturedLineData A} {c : A}
  {F : Torsor C.B G} {e : ℕ+} (r : Room c F e) {base : A →+* E} (h : ClearOver C c base)

include h in
/-- Over a point `χ ∘ base` with room variable `0`, `shade` does not vanish. -/
theorem shade_ne_zero (χ : E →+* ℂ) : (shade C c e).eval₂ (χ.comp base) 0 ≠ 0 := by
  have hu := ((isUnit_shade_iff e).mpr h).map χ
  rw [coe_eval₂RingHom, hom_eval₂, map_zero] at hu
  exact hu.ne_zero

/-- **Over `(χ ∘ base, 0)` the base point of the room is central.** -/
theorem basePoint_central (χ : E →+* ℂ) :
    RoomMarks.basePoint r (χ.comp base) 0 (shade_ne_zero h χ) = χ.comp (central r h) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (shade C c e)) (RingHom.ext fun P => ?_)
  simp only [RingHom.comp_apply, RoomMarks.basePoint_algebraMap, central_algebraMap,
    hom_eval₂, map_zero]

/-- Along a family, the base point is central wherever the family is at `(χ ∘ base, 0)`. -/
theorem baseFamily_central {T : Type} (a : T → A →+* ℂ) (t : T → ℂ) (p₀ : r.D →+* ℂ)
    {w : T} (χ : E →+* ℂ) (ha : a w = χ.comp base) (ht : t w = 0) :
    RoomMarks.baseFamily r a t p₀ w = χ.comp (central r h) := by
  have hne : (shade C c e).eval₂ (a w) (t w) ≠ 0 := by
    rw [ha, ht]
    exact shade_ne_zero h χ
  rw [RoomMarks.baseFamily_of_ne r a t p₀ hne]
  have key : ∀ (a' : A →+* ℂ) (t' : ℂ) (h' : (shade C c e).eval₂ a' t' ≠ 0),
      a' = χ.comp base → t' = 0 → RoomMarks.basePoint r a' t' h' = χ.comp (central r h) := by
    rintro a' t' h' rfl rfl
    exact basePoint_central r h χ
  exact key _ _ hne ha ht

omit h

variable [IsDomain r.D] {σ : Type} [Fintype σ]

/-- **The room has its sheets near every point** where the base family moves holomorphically
and `shade` does not vanish. -/
theorem exists_roomSheets {a : (σ → ℂ) → A →+* ℂ} {t : (σ → ℂ) → ℂ} {w₀ : σ → ℂ}
    (ha : ∀ᶠ w in 𝓝 w₀, ∀ x, AnalyticAt ℂ (fun w => a w x) w)
    (ht : ∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ t w)
    (h₀ : (shade C c e).eval₂ (a w₀) (t w₀) ≠ 0) (p₀ : r.D →+* ℂ) :
    ∃ ρ > 0, (∀ w ∈ ball w₀ ρ, (shade C c e).eval₂ (a w) (t w) ≠ 0) ∧
      Nonempty (DiskSheets r.E w₀ ρ (RoomMarks.baseFamily r a t p₀)) := by
  have hs : ∀ᶠ w in 𝓝 w₀, (shade C c e).eval₂ (a w) (t w) ≠ 0 :=
    (RoomMarks.analyticAt_eval₂ ha.self_of_nhds ht.self_of_nhds _).continuousAt.eventually_ne
      h₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (ha.and (ht.and hs))
  refine ⟨ρ, hρ, fun w hw => (hball w hw).2.2, RoomMarks.nonempty_sheets r hρ fun d w hw => ?_⟩
  obtain ⟨haw, htw, hsw⟩ := hball w hw
  exact RoomMarks.analyticAt_baseFamily r p₀ haw htw hsw d

include h

/-- **On the central slice the room's sheets are those of (I4a).** Let `SE` list the sheets
of the sheet algebra `Sheet r h` over a holomorphic family `xE` of points of `E`, and let a
slice `emb` of the polydisk of the room's sheets `SR` have central base points
`xE z ∘ central r h`. A sheet of the room which is a restricted sheet of `SE` at the centre
of the slice is that restricted sheet all along the slice. -/
theorem eqOn_central_slice {κ : Type} [Fintype κ] {z₀ : κ → ℂ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    {xE : (κ → ℂ) → E →+* ℂ} (hxE : ∀ d, AnalyticOnNhd ℂ (fun z => xE z d) (ball z₀ ρ₁))
    (SE : DiskSheets (Sheet r h) z₀ ρ₁ xE) {w₀ : σ → ℂ} {ρ : ℝ} {p : (σ → ℂ) → r.D →+* ℂ}
    (SR : DiskSheets r.E w₀ ρ p) {emb : (κ → ℂ) → σ → ℂ} (hemb : ContinuousOn emb (ball z₀ ρ₁))
    (hmaps : Set.MapsTo emb (ball z₀ ρ₁) (ball w₀ ρ))
    (hp : ∀ z ∈ ball z₀ ρ₁, p (emb z) = (xE z).comp (central r h))
    (i : Fin (Module.finrank r.D r.E)) (j : Fin (Module.finrank E (Sheet r h)))
    (hij : SR.b i (emb z₀) = (SE.b j z₀).comp (res r h)) :
    Set.EqOn (fun z => SR.b i (emb z)) (fun z => (SE.b j z).comp (res r h)) (ball z₀ ρ₁) := by
  obtain ⟨S'⟩ := RoomMarks.nonempty_sheets r (p := fun z => (xE z).comp (central r h)) hρ₁
    fun d => hxE (central r h d)
  have hv₁ : ∀ a, ContinuousOn (fun z => SR.b i (emb z) a) (ball z₀ ρ₁) := fun a =>
    (SR.holo i a).continuousOn.comp hemb hmaps
  have hv₂ : ∀ a, ContinuousOn (fun z => (SE.b j z).comp (res r h) a) (ball z₀ ρ₁) := fun a =>
    (SE.holo j (res r h a)).continuousOn
  have hp₁ : ∀ z ∈ ball z₀ ρ₁, ∀ x,
      SR.b i (emb z) (algebraMap r.D r.E x) = (xE z).comp (central r h) x := fun z hz x => by
    rw [SR.above i (hmaps hz) x, hp z hz]
  have hp₂ : ∀ z ∈ ball z₀ ρ₁, ∀ x,
      (SE.b j z).comp (res r h) (algebraMap r.D r.E x) = (xE z).comp (central r h) x :=
    fun z hz x => by
      rw [RingHom.comp_apply, res_algebraMap, SE.above j hz, RingHom.comp_apply]
  obtain ⟨k, hk⟩ := S'.centre hρ₁ (hp₁ z₀ (mem_ball_self hρ₁))
  have e₁ := S'.eqOn_of_centre hρ₁ _ hv₁ hp₁ hk.symm
  have e₂ := S'.eqOn_of_centre hρ₁ _ hv₂ hp₂ (hij.symm.trans hk.symm)
  exact fun z hz => (e₁ hz).trans (e₂ hz).symm

end RoomSheets

end

end SectionConjecture.LogBound.TraceCharts
