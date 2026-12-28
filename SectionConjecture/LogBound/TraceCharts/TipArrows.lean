import SectionConjecture.LogBound.TraceCharts.TipFrames
import SectionConjecture.LogBound.TraceCharts.IntertwinedArrows
import SectionConjecture.LogBound.SeedEstimates.DeskRoutePasses

/-!
# Central arrows between two ordinary vertices

(P1) of the H certificate (#2120). On the actual desk of two vertices that are both ordinary
(their centres are off the holes), section-worker-3's tip comparisons (`TipFrames`) are the two
frame comparisons of `PairComparison`. A matrix over `ℤ_[2]` that intertwines the integral
transports of the two systems along the routes of every desk loop then gives a central arrow
(`PairComparison.arrowOfIntegral`).

* `SeedLines.PairComparison.ofTips`: the two tip comparisons at a complex point `u` of the desk
  base, over marks `s₁`, `s₂` of the two cages.
* `SeedLines.PairComparison.arrowOfTips`: the central arrow of an integral intertwiner, read
  modulo `2 ^ K`. The intertwining is the input: for a cleared arrow of the plan it is
  `Arrow.cleared_route` (#5199) once the routes of the desk loops in the two cages are
  identified.
* `SeedLines.actualDesk_tipBase_base`, `SeedLines.actualDesk_tipBase₂_base`: on the base of
  each seed, the cage algebra reads the central base of the seed in the desk.
* `SeedLines.deskInl_comp_eq`: two maps into the central bases agree in the desk base once they
  agree in the spread.
* `SeedLines.PairComparison.arrowOfHall`: **two systems on one hall.** The systems of the two
  vertices are pulled back from integral systems `X₁`, `X₂` on one hall along passes `f₁`, `f₂`
  whose projections agree on the desk base (the common projection). Then a matrix intertwining
  the integral transports of `X₁` and `X₂` along every route of that hall gives a central arrow:
  the desk loops of both vertices are sent to the same desk loop of the hall, read at the two
  lifted marks, and the dock between these marks enters the matrix.
* `SeedLines.PairComparison.arrowOfHall_matrix_registered`: read against the frames at one
  common mark of the hall (the registered frames), the arrow is the integral intertwiner itself.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]
variable {v₁ v₂ : Σ t, J t}
  (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
  (hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes)
  {u : (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀ →+* ℂ}
  {s₁ : (a.line v₁.1).cage.W.Mark} {s₂ : (a.line v₂.1).cage.W.Mark}
  (hs₁ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
    ((a.line v₁.1).cage.W.loc s₁).toRingHom)
  (hs₂ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂) =
    ((a.line v₂.1).cage.W.loc s₂).toRingHom)

/-- **The tip comparisons of two ordinary vertices** on their actual desk, at the complex
point `u` of the desk base over the marks `s₁` and `s₂`. -/
def PairComparison.ofTips :
    a.PairComparison F levels e₀ he₀ v₁ v₂ (EtalePathAction.seat u) where
  cmp₁ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison hc hs₁).cmp
  cmp₂ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison₂ hc₂ hs₂).cmp
  ρ₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipMonodromy hc hs₁
  ρ₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipMonodromy₂ hc₂ hs₂
  equivariant₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison_deck hc hs₁
  equivariant₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison₂_deck hc₂ hs₂
  transport₁ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison hc hs₁).transport
  transport₂ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison₂ hc₂ hs₂).transport

/-- **The central arrow of an integral intertwiner between two ordinary vertices.** `C` maps
the integral frame of `v₁` to that of `v₂` and intertwines their integral transports along the
routes in the two cages of every loop of the desk. Read at precision `K`. -/
def PairComparison.arrowOfTips {K : ℕ} (le₁ : K ≤ levels v₁.1) (le₂ : K ≤ levels v₂.1)
    (M : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hM : ∀ γ, M * ((F v₁.1).integral.trZ s₁ s₁ (SeedEstimates.RootedSweep.deskRoute
        ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) hs₁ hs₁ γ)).val =
      ((F v₂.1).integral.trZ s₂ s₂ (SeedEstimates.RootedSweep.deskRoute
        ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂) hs₂ hs₂ γ)).val * M) :
    a.CentralArrow F levels e₀ he₀ v₁ v₂ :=
  (PairComparison.ofTips hc hc₂ hs₁ hs₂).arrowOfIntegral le₁ le₂ _ _ (fun _ => rfl)
    (fun _ => rfl) M hM

/-! ### Two systems on one hall -/

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- On the base of the first seed, the cage algebra reads the central base of the seed in the
desk. -/
theorem actualDesk_tipBase_base :
    ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp (a.line v₁.1).cage.baseHom.ψ =
      (algebraMap _ (a.Desk v₁ v₂)).comp (a.deskInl v₁.1 v₂.1) :=
  RingHom.ext fun x =>
    (congrArg (SheetAlgebras.central (AtOrder.room a F levels e₀ he₀ v₁) (a.desk_clear₁ v₁ v₂))
      (PuncturedLineData.ptHom_base _ _ _ _ x)).trans
      ((SheetAlgebras.central_algebraMap _ _ _).trans (Polynomial.eval₂_C _ _))

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- On the base of the second seed, the cage algebra reads the central base of the seed in the
desk. -/
theorem actualDesk_tipBase₂_base :
    ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp (a.line v₂.1).cage.baseHom.ψ =
      (algebraMap _ (a.Desk v₁ v₂)).comp (a.deskInr v₁.1 v₂.1) :=
  RingHom.ext fun x =>
    (congrArg (SheetAlgebras.central (AtOrder.room a F levels e₀ he₀ v₂) (a.desk_clear₂ v₁ v₂))
      (PuncturedLineData.ptHom_base _ _ _ _ x)).trans
      ((SheetAlgebras.central_algebraMap _ _ _).trans (Polynomial.eval₂_C _ _))

omit [IsAlgClosed k] [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)] in
/-- Two maps into the central bases of two seeds agree in the desk base once they agree in the
spread. -/
theorem deskInl_comp_eq {X : Type} [CommRing X] {t₁ t₂ : S} (φ₁ : X →+* (a.line t₁).M.D.R)
    (φ₂ : X →+* (a.line t₂).M.D.R)
    (h : (a.line t₁).M.D.toSpread.comp φ₁ = (a.line t₂).M.D.toSpread.comp φ₂) :
    (a.deskInl t₁ t₂).comp φ₁ = (a.deskInr t₁ t₂).comp φ₂ :=
  RingHom.ext fun x => Subtype.ext (RingHom.congr_fun h x)

open SeedEstimates.RootedSweep in
omit [Fintype S] [∀ i, Fintype (J i)] in
include hs₁ hs₂ in
/-- Below a common projection, the lifted marks of the two vertices have the same location. -/
theorem common_loc {D₀ : Hall} (f₁ : Pass (a.line v₁.1).cage.W D₀)
    (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ) :
    D₀.loc (f₁.lift s₁) = D₀.loc (f₂.lift s₂) :=
  loc_eq_of_desk (desk_lift f₁ _ hs₁)
    ((congrArg (fun κ => u.comp κ) common).trans (desk_lift f₂ _ hs₂))

open SeedEstimates.RootedSweep in
include hs₁ hs₂ in
/-- **The central arrow of two systems on one hall.** The systems of the two vertices are the
pullbacks of integral systems `X₁`, `X₂` on the hall `D₀` along passes `f₁`, `f₂` with a common
projection on the desk base. A matrix `C` intertwining the integral transports of `X₁` and `X₂`
along every route of `D₀` (for a cleared arrow of the plan: `Arrow.cleared_route`) gives the
central arrow of `trZ₂ (dock) * C`, the dock running between the two lifted marks. -/
def PairComparison.arrowOfHall {D₀ : Hall} {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I}
    {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I} (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K : ℕ} (le₁ : K ≤ levels v₁.1) (le₂ : K ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C) :
    a.CentralArrow F levels e₀ he₀ v₁ v₂ :=
  PairComparison.arrowOfTips hc hc₂ hs₁ hs₂ le₁ le₂
    ((h₂.trZ (f₁.lift s₁) (f₂.lift s₂)
      (D₀.dock (common_loc hc hc₂ hs₁ hs₂ f₁ f₂ common))).val * C)
    (fun γ => by
      have d₁ := desk_lift f₁ _ hs₁
      have d₂ : u.comp (((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ) =
          (D₀.loc (f₂.lift s₂)).toRingHom :=
        (congrArg (fun κ => u.comp κ) common).trans (desk_lift f₂ _ hs₂)
      have r₁ : (F v₁.1).integral.trZ s₁ s₁ (deskRoute
          ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) hs₁ hs₁ γ) =
          h₁.trZ (f₁.lift s₁) (f₁.lift s₁) (deskRoute _ d₁ d₁ γ) := by
        rw [trZ_of_eq _ (h₁.pull f₁) hX₁, trZ_pull h₁ f₁, sendLift_deskRoute]
      have r₂ : (F v₂.1).integral.trZ s₂ s₂ (deskRoute
          ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂) hs₂ hs₂ γ) =
          h₂.trZ (f₂.lift s₂) (f₂.lift s₂) ((D₀.dock (loc_eq_of_desk d₁ d₂).symm).trans
            ((deskRoute _ d₁ d₁ γ).trans (D₀.dock (loc_eq_of_desk d₁ d₂)))) := by
        rw [trZ_of_eq _ (h₂.pull f₂) hX₂, trZ_pull h₂ f₂, sendLift_deskRoute,
          deskRoute_congr common.symm _ _ d₂ d₂, deskRoute_dock _ d₁ d₂]
      rw [r₁, r₂]
      exact intertwines_dock h₁ h₂ C hC _ _)

open SeedEstimates.RootedSweep in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **The arrow at the registered frames.** Read both vertices against the frames of their
systems at one mark `m₀` of the Hall: at a point whose two comparisons are the dock transports from
`m₀` to the lifted marks, the central arrow of two systems on one hall reads exactly the integral
intertwiner `C`, reduced modulo `2 ^ K`. -/
theorem PairComparison.arrowOfHall_matrix_registered {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K : ℕ} (le₁ : K ≤ levels v₁.1) (le₂ : K ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C)
    {m₀ : D₀.Mark} (e₁ : D₀.loc m₀ = D₀.loc (f₁.lift s₁))
    (e₂ : D₀.loc m₀ = D₀.loc (f₂.lift s₂))
    (x : Sol (EtalePathAction.seat u).rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg)
    (hx₁ : reduce le₁ ((PairComparison.ofTips hc hc₂ hs₁ hs₂).cmp₁ x) =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K) (h₁.trZ m₀ (f₁.lift s₁) (D₀.dock e₁)))
    (hx₂ : reduce le₂ ((PairComparison.ofTips hc hc₂ hs₁ hs₂).cmp₂ x) =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K)
        (h₂.trZ m₀ (f₂.lift s₂) (D₀.dock e₂))) :
    (PairComparison.arrowOfHall hc hc₂ hs₁ hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC).matrix
      x = C.map (PadicInt.toZModPow K) := by
  have key := congrArg (fun M => M.map (PadicInt.toZModPow K))
    (dock_normalize h₁ h₂ C hC e₁ e₂ (common_loc hc hc₂ hs₁ hs₂ f₁ f₂ common))
  simp only [Matrix.map_mul] at key
  show (reduce le₂ ((PairComparison.ofTips hc hc₂ hs₁ hs₂).cmp₂ x)⁻¹).val *
      ((h₂.trZ (f₁.lift s₁) (f₂.lift s₂)
        (D₀.dock (common_loc hc hc₂ hs₁ hs₂ f₁ f₂ common))).val * C).map
          (PadicInt.toZModPow K) *
      (reduce le₁ ((PairComparison.ofTips hc hc₂ hs₁ hs₂).cmp₁ x)).val = _
  rw [map_inv, hx₁, hx₂, ← map_inv, Matrix.map_mul]
  exact key

end SeedLines
end SectionConjecture.LogBound.TraceCharts
