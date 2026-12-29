import SectionConjecture.LogBound.TorusSelection.PlacedArrows
import SectionConjecture.LogBound.SeedEstimates.NodeVertices
import SectionConjecture.LogBound.SeedEstimates.TicketGraph
import SectionConjecture.LogBound.SeedEstimates.ColdDesk

/-!
# The arrows of the H diagram of a live plan, and their ticket diagram

(P1) of the H certificate (#2120), the decoding into the ticket diagram of #5182. Every vertex
of the plan, and the output, is a middle factor of the joint graph on one placement, with the
frames of its integral vertex (`Plan.nodeVertex`, `DisplayColumns.outputVertex`). Every edge of
the plan (`Plan.Edge`: the cleared arrows and the block injections and projections of the sums)
and the last arrow into the output is a central arrow on the placement (`Sources.placedArrow`),
with intertwiner `Plan.edge_route`, resp. `Arrow.cleared_route` of the cold arrow.

* `planTicketAt V σ g o u`: the ticket diagram of #5182 at a joint ticket `u`, with the changes
  `g` at the vertices (reduced to `L₀.len`), the openings `o` at the leaves, and the raw matrices
  of the arrows on `u`. A map leaving a sum reads the arrow after the block projections
  (`Plan.colBlk`), a comap into a sum before the block injections (`Plan.rowBlk`).
* (S1) `planTicketAt_inside`, `planTicketAt_last`: if `g` carries the raw matrix of every arrow
  on `u` to that on `u₀`, then the clauses `inside` and `last` of `ticketGraph_eq` hold for the
  tickets at `u` and `u₀`. The changes at `u₀` are arbitrary.
* (S2) `planTicketAt_reference`: at a ticket registered at one mark of the Hall
  (`PlanRegistered`, an explicit premise, from `DeskSeat.Registered`), the clauses `inside` and
  `last` of `referenceGraph_eq` hold (`DeskSeat.matrix_registered`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

/-- The frame change of a central arrow with the inverse taken after the reduction. -/
theorem frameChange_eq_mul_inv {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
    [DecidableEq I₂] {K' n₁ n₂ : ℕ} (le₁ : K' ≤ n₁) (le₂ : K' ≤ n₂) (g₁ : GL I₁ (ZMod (2 ^ n₁)))
    (g₂ : GL I₂ (ZMod (2 ^ n₂))) (M : Matrix I₂ I₁ (ZMod (2 ^ K'))) :
    frameChange le₁ le₂ g₁ g₂ M = (reduce le₂ g₂).val * M * ((reduce le₁ g₁)⁻¹).val := by
  rw [frameChange, map_inv]

/-- An integral matrix in `ℤ_[2]`, reduced modulo `2 ^ K`, is its reduction from `ℤ`. -/
theorem map_toZModPow_intCast {I₁ I₂ : Type} (M : Matrix I₁ I₂ ℤ) (K' : ℕ) :
    (M.map (Int.castRingHom ℤ_[2])).map (PadicInt.toZModPow K') =
      M.map (Int.castRingHom (ZMod (2 ^ K'))) := by
  ext i j
  simp

private theorem frame_cancel {I₁ I₂ R : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
    [DecidableEq I₂] [CommRing R] (A₁ D₁ T₁ : GL I₁ R) (A₂ D₂ T₂ : GL I₂ R)
    (N M : Matrix I₂ I₁ R) (h₁ : A₁ = D₁ * T₁) (h₂ : A₂ = D₂ * T₂)
    (key : (D₂⁻¹).val * N * D₁.val = M) :
    T₂.val * ((A₂⁻¹).val * N * A₁.val) * (T₁⁻¹).val = M := by
  subst h₁ h₂
  rw [← key]
  simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  rw [Units.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc (T₂ : Matrix I₂ I₂ R), Units.mul_inv,
    Matrix.one_mul]

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

/-- **Seats of vertices.** For a family of seeds, one vertex of the line of each, off the holes,
read at the precision `K'`. -/
structure VertexSeats {ν : Type} (slot : ν → S) (K' : ℕ) where
  /-- The vertex of the line of each seed. -/
  vtx : ∀ n, J (slot n)
  /-- It is off the holes. -/
  hc : ∀ n, (a.line (slot n)).M.centre (vtx n) ∉ (a.line (slot n)).M.line.holes
  /-- The precision is at most the level of each seed. -/
  le : ∀ n, K' ≤ levels (slot n)

variable {a levels} in
/-- The vertex of the joint graph at a member of the family. -/
abbrev VertexSeats.vertex {ν : Type} {slot : ν → S} {K' : ℕ} (W : a.VertexSeats levels slot K')
    (n : ν) : Σ t, J t :=
  ⟨slot n, W.vtx n⟩

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

/-- **The seat of an arrow.** A complex point of the actual desk of two vertices off the holes,
over a mark of each line. -/
structure DeskSeat {v₁ v₂ : Σ t, J t}
    (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
    (hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes) where
  /-- The point of the desk base. -/
  u : (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀ →+* ℂ
  /-- The mark of the first line. -/
  s₁ : (a.line v₁.1).cage.W.Mark
  /-- The mark of the second line. -/
  s₂ : (a.line v₂.1).cage.W.Mark
  /-- The point lies over the first mark. -/
  hs₁ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
    ((a.line v₁.1).cage.W.loc s₁).toRingHom
  /-- The point lies over the second mark. -/
  hs₂ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂) =
    ((a.line v₂.1).cage.W.loc s₂).toRingHom

variable {a F levels e₀ he₀} in
/-- The point of the desk at a joint ticket, transported to the seat, as in
`ReadIncidence.read`. -/
def DeskSeat.pointAt {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) (t : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    Sol (EtalePathAction.seat σ.u).rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg :=
  (Classical.choice (EtSite.path_nonempty (EtalePathAction.seat σ.u)
    (ofRing ((t.comp (a.actualDesk F levels e₀ he₀ v₁ v₂).map).comp
      (algebraMap (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀
        (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg))))).trSol.symm
    (RoomPoints.point (t.comp (a.actualDesk F levels e₀ he₀ v₁ v₂).map))

variable {a F levels e₀ he₀} in
/-- **Registered at a mark of a hall.** The two systems of the vertices are the pullbacks of
integral systems `h₁`, `h₂` on a hall `D₀` along passes `f₁`, `f₂`. At the joint ticket `t`,
the two comparisons at the point of the seat, moved by some loop `γ` of the seat (the point
itself depends on a choice of path), are the dock transports from the mark `m₀` of `D₀` to the
two lifted marks. -/
def DeskSeat.Registered {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1) (m₀ : D₀.Mark)
    (t : AtOrder.joint a F levels e₀ he₀ →+* qbar) : Prop :=
  ∃ (γ : EtPath (EtalePathAction.seat σ.u) (EtalePathAction.seat σ.u))
    (e₁ : D₀.loc m₀ = D₀.loc (f₁.lift σ.s₁)) (e₂ : D₀.loc m₀ = D₀.loc (f₂.lift σ.s₂)),
    reduce le₁ ((PairComparison.ofTips hc hc₂ σ.hs₁ σ.hs₂).cmp₁ (γ.trSol (σ.pointAt t))) =
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K') (h₁.trZ m₀ _ (D₀.dock e₁)) ∧
      reduce le₂ ((PairComparison.ofTips hc hc₂ σ.hs₁ σ.hs₂).cmp₂ (γ.trSol (σ.pointAt t))) =
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K') (h₂.trZ m₀ _ (D₀.dock e₂))

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **At a registered ticket the arrow reads its intertwiner.** The central arrow of two systems
on one hall (`PairComparison.arrowOfHall`), at the point of a seat registered at one mark, is the
integral intertwiner `C` reduced modulo `2 ^ K'`. -/
theorem DeskSeat.matrix_registered {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C) {m₀ : D₀.Mark}
    {t : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    (hreg : σ.Registered h₁ h₂ f₁ f₂ le₁ le₂ m₀ t) :
    (PairComparison.arrowOfHall hc hc₂ σ.hs₁ σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C
      hC).matrix (σ.pointAt t) = C.map (PadicInt.toZModPow K') := by
  obtain ⟨γ, e₁, e₂, hx₁, hx₂⟩ := hreg
  exact ((PairComparison.arrowOfHall hc hc₂ σ.hs₁ σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C
    hC).horizontal γ (σ.pointAt t)).symm.trans
    (PairComparison.arrowOfHall_matrix_registered hc hc₂ σ.hs₁ σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂
      common le₁ le₂ C hC e₁ e₂ _ hx₁ hx₂)

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The same, for the reading of the arrow on the ticket `t` (`ReadIncidence.read`). -/
theorem DeskSeat.read_registered {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C) {m₀ : D₀.Mark}
    {t : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    (hreg : σ.Registered h₁ h₂ f₁ f₂ le₁ le₂ m₀ t) :
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ (PairComparison.arrowOfHall hc hc₂ σ.hs₁
      σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC)).read t = C.map (PadicInt.toZModPow K') :=
  σ.matrix_registered h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC hreg

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The changes of frame act on the reading of a central arrow: `g` and then `h` is `h * g`. -/
theorem ofCentralArrow_act_mul {v₁ v₂ : Σ t, J t} (A : a.CentralArrow F levels e₀ he₀ v₁ v₂)
    (g h : a.VertexChanges F levels)
    (M : (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).Value) :
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).act (h * g) M =
      (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).act h
        ((ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).act g M) :=
  frameChange_mul A.le₁ A.le₂ _ _ _ _ M

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
theorem ofCentralArrow_act_one {v₁ v₂ : Σ t, J t} (A : a.CentralArrow F levels e₀ he₀ v₁ v₂)
    (M : (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).Value) :
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).act 1 M = M :=
  frameChange_one A.le₁ A.le₂ M

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
theorem ofCentralArrow_act_inv_mul {v₁ v₂ : Σ t, J t}
    (A : a.CentralArrow F levels e₀ he₀ v₁ v₂) (g : a.VertexChanges F levels)
    (M : (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).Value) :
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).act g⁻¹
      ((ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).act g M) = M := by
  rw [← ofCentralArrow_act_mul, inv_mul_cancel, ofCentralArrow_act_one]

variable {a F levels e₀ he₀} in
/-- **Framed at a mark of a hall.** As `DeskSeat.Registered`, up to changes `T₁`, `T₂` at the two
vertices: at the joint ticket `t`, the two comparisons at the point of the seat, moved by some
loop `γ` of the seat, are the dock transports from the mark `m` followed by `T₁` and `T₂`.
Registered is the case `T₁ = T₂ = 1`. -/
def DeskSeat.Framed {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1) (m : D₀.Mark)
    (T₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))) (T₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
    (t : AtOrder.joint a F levels e₀ he₀ →+* qbar) : Prop :=
  ∃ (γ : EtPath (EtalePathAction.seat σ.u) (EtalePathAction.seat σ.u))
    (e₁ : D₀.loc m = D₀.loc (f₁.lift σ.s₁)) (e₂ : D₀.loc m = D₀.loc (f₂.lift σ.s₂)),
    reduce le₁ ((PairComparison.ofTips hc hc₂ σ.hs₁ σ.hs₂).cmp₁ (γ.trSol (σ.pointAt t))) =
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K') (h₁.trZ m _ (D₀.dock e₁)) *
          reduce le₁ T₁ ∧
      reduce le₂ ((PairComparison.ofTips hc hc₂ σ.hs₁ σ.hs₂).cmp₂ (γ.trSol (σ.pointAt t))) =
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K') (h₂.trZ m _ (D₀.dock e₂)) *
          reduce le₂ T₂

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **The changed arrow at a framed point.** At a point of the seat whose two comparisons are the
dock transports from a mark `m` followed by `T₁` and `T₂`, the central arrow of two systems on one
hall, changed by `T₁`, `T₂`, is the integral intertwiner `C` reduced modulo `2 ^ K'`. -/
theorem DeskSeat.matrix_framed_at {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C) {m : D₀.Mark}
    {T₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))} {T₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))}
    (e₁ : D₀.loc m = D₀.loc (f₁.lift σ.s₁)) (e₂ : D₀.loc m = D₀.loc (f₂.lift σ.s₂))
    (x : Sol (EtalePathAction.seat σ.u).rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg)
    (hx₁ : reduce le₁ ((PairComparison.ofTips hc hc₂ σ.hs₁ σ.hs₂).cmp₁ x) =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K') (h₁.trZ m _ (D₀.dock e₁)) *
        reduce le₁ T₁)
    (hx₂ : reduce le₂ ((PairComparison.ofTips hc hc₂ σ.hs₁ σ.hs₂).cmp₂ x) =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K') (h₂.trZ m _ (D₀.dock e₂)) *
        reduce le₂ T₂) :
    frameChange le₁ le₂ T₁ T₂ ((PairComparison.arrowOfHall hc hc₂ σ.hs₁ σ.hs₂ h₁ h₂ f₁ f₂ hX₁
      hX₂ common le₁ le₂ C hC).matrix x) = C.map (PadicInt.toZModPow K') := by
  have key := congrArg (fun M => M.map (PadicInt.toZModPow K'))
    (SeedEstimates.RootedSweep.dock_normalize h₁ h₂ C hC e₁ e₂
      (common_loc hc hc₂ σ.hs₁ σ.hs₂ f₁ f₂ common))
  simp only [Matrix.map_mul] at key
  show (reduce le₂ T₂).val * ((reduce le₂
      ((PairComparison.ofTips hc hc₂ σ.hs₁ σ.hs₂).cmp₂ x)⁻¹).val *
      ((h₂.trZ (f₁.lift σ.s₁) (f₂.lift σ.s₂)
        (D₀.dock (common_loc hc hc₂ σ.hs₁ σ.hs₂ f₁ f₂ common))).val * C).map
          (PadicInt.toZModPow K') *
      (reduce le₁ ((PairComparison.ofTips hc hc₂ σ.hs₁ σ.hs₂).cmp₁ x)).val) *
      (reduce le₁ T₁⁻¹).val = _
  simp only [map_inv]
  exact frame_cancel _ _ _ _ _ _ _ _ hx₁ hx₂ (by rw [← map_inv, Matrix.map_mul]; exact key)

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **At a framed ticket the changed arrow reads its intertwiner.** The reading on the ticket `t`
of the central arrow of two systems on one hall, at a seat framed at a mark by `T₁`, `T₂`, changed
by `T₁`, `T₂`, is the integral intertwiner `C` reduced modulo `2 ^ K'`. -/
theorem DeskSeat.read_framed {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C) {m : D₀.Mark}
    {T₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))} {T₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))}
    {t : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    (hT : σ.Framed h₁ h₂ f₁ f₂ le₁ le₂ m T₁ T₂ t) :
    frameChange le₁ le₂ T₁ T₂ ((ReadIncidence.ofCentralArrow a F levels e₀ he₀
      (PairComparison.arrowOfHall hc hc₂ σ.hs₁ σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C
        hC)).read t) = C.map (PadicInt.toZModPow K') := by
  obtain ⟨γ, e₁, e₂, hx₁, hx₂⟩ := hT
  exact (congrArg (frameChange le₁ le₂ T₁ T₂) ((PairComparison.arrowOfHall hc hc₂ σ.hs₁ σ.hs₂
    h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC).horizontal γ (σ.pointAt t))).symm.trans
    (σ.matrix_framed_at h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC e₁ e₂ _ hx₁ hx₂)

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **Framed and registered tickets.** If the seat is framed at the ticket `t` by the changes `g`
at its two vertices and registered at the ticket `t₀`, then `g` carries the reading of the central
arrow of two systems on one hall on `t` to its reading on `t₀`. -/
theorem DeskSeat.act_framed {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C)
    (g : a.VertexChanges F levels) {m m₀ : D₀.Mark}
    {t t₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    (hT : σ.Framed h₁ h₂ f₁ f₂ le₁ le₂ m (g v₁.1 v₁.2) (g v₂.1 v₂.2) t)
    (hreg : σ.Registered h₁ h₂ f₁ f₂ le₁ le₂ m₀ t₀) :
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ (PairComparison.arrowOfHall hc hc₂ σ.hs₁
      σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC)).act g
      ((ReadIncidence.ofCentralArrow a F levels e₀ he₀ (PairComparison.arrowOfHall hc hc₂ σ.hs₁
        σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC)).read t) =
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ (PairComparison.arrowOfHall hc hc₂ σ.hs₁
      σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC)).read t₀ :=
  (σ.read_framed h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC hT).trans
    (σ.read_registered h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC hreg).symm

variable {a F levels e₀ he₀} in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The same for any central arrow equal to the arrow of two systems on one hall. -/
theorem DeskSeat.act_framed_of_eq {v₁ v₂ : Σ t, J t}
    {hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes}
    {hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes}
    (σ : a.DeskSeat F levels e₀ he₀ hc hc₂) {D₀ : Hall}
    {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C)
    (A : a.CentralArrow F levels e₀ he₀ v₁ v₂)
    (hA : A = PairComparison.arrowOfHall hc hc₂ σ.hs₁ σ.hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂
      C hC)
    (g : a.VertexChanges F levels) {m m₀ : D₀.Mark}
    {t t₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    (hT : σ.Framed h₁ h₂ f₁ f₂ le₁ le₂ m (g v₁.1 v₁.2) (g v₂.1 v₂.2) t)
    (hreg : σ.Registered h₁ h₂ f₁ f₂ le₁ le₂ m₀ t₀) :
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).act g
      ((ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).read t) =
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ A).read t₀ := by
  subst hA
  exact σ.act_framed h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC g hT hreg

end SeedLines
end
end SectionConjecture.LogBound.TraceCharts

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open LevelTorsors
open scoped Grid

attribute [local instance] Clarity.holds

namespace Horizontal.Sources

private abbrev slotQ {ι μ : Type} [Finite ι] [Finite μ] (S : SeedInput B ε) (H : Horizontal B)
    (x : ι ⊕ μ) : (S.withDesks H (ι ⊕ μ)).Seed :=
  Sum.inl x

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {d₀ D : Subtype P} {Ng : Generators d₀} {Ts : Tests Ng}
  {s : LivePlan (admissible d₀ Ts.selection) D} {h d R₀ : ℕ}
  {Fl : ModuleFlag K₀ (PeriodFlags.Ix h d R₀)} {Yp : Panel 2 D.1 (PeriodFlags.Ix h d R₀)}
  {pl : CentralPlan (admissible d₀ Ts.selection) D Yp Fl s} (a : DisplayColumns pl)

/-- The inputs of the live plan on its desk. -/
theorem planInputs : ∀ t ∈ s.plan.inputs, Motion.OnDesk t.shot 1 :=
  fun t ht => onDesk_of_admissible (s.allowed t ht)

/-- The frames of the middle systems of the H diagram: one integral vertex at each vertex of the
plan, then the output. -/
def planFrames : s.plan.Node ⊕ Unit → SeedFrames D.1 :=
  Sum.elim (fun n => (s.plan.nodeVertex planInputs n).frames) (fun _ => a.outputVertex.frames)

variable {ι : Type} [Finite ι] (A : Sources (admissible d₀ Ts.selection) D ι) {H : Horizontal B}
  (E : H.Placement D.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)
  {r : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).joint.OnCover l.sectionAtZero
    (fun g : e.Y => g.val) H.emb}
  (R : (A.systemsWith E (planFrames a) Y).Realization r)

private abbrev verticesQ (I : SeedInput B ε) (i : I.Seed) :=
  Routes.Vertex (I.E i) (I.A i) (I.depth i)

/-- The source of an arrow of the H diagram: an edge of the plan, or the last arrow. -/
def arrSrc : s.plan.Edge ⊕ Unit → s.plan.Node ⊕ Unit :=
  Sum.elim (fun e => .inl (s.plan.edgeSrc e)) (fun _ => .inl (.inl ()))

/-- The target of an arrow of the H diagram: an edge of the plan, or the last arrow. -/
def arrTgt : s.plan.Edge ⊕ Unit → s.plan.Node ⊕ Unit :=
  Sum.elim (fun e => .inl (s.plan.edgeTgt e)) (fun _ => .inr ())

variable [Fintype (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed]
  [DecidableEq (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed]
  [∀ i, Fintype (verticesQ (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))) i)]
  [∀ i, DecidableEq (verticesQ (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))) i)]
  [Nontrivial (r.P.Cover B.ring)]
  {levels : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed → ℕ} {e₀ : ℕ+}
  {he₀ : ∀ i, Nat.card (GL (R.frames i).I (ZMod (2 ^ levels i))) ∣ e₀.val}

/-- The seed of the joint graph at a vertex of the plan, or at the output. -/
abbrev planSlot (n : s.plan.Node ⊕ Unit) : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed :=
  slotQ S H (.inr n)

variable {a A E Y R} {L₀ : Region}
  (V : R.lines.VertexSeats levels (planSlot (s := s) (S := S) (H := H) (ι := ι)) L₀.len)
  (σ : ∀ α : s.plan.Edge ⊕ Unit, R.lines.DeskSeat R.frames levels e₀ he₀
    (v₁ := V.vertex (arrSrc α)) (v₂ := V.vertex (arrTgt α)) (V.hc (arrSrc α)) (V.hc (arrTgt α)))

/-- **The arrows of the H diagram**: the central arrow of each edge of the plan (the cleared
arrows and the block injections and projections of the sums, `Plan.edge_route`), and the last
arrow into the output (`Arrow.cleared_route` of the cold arrow), all on the one placement. -/
def planArrow : ∀ α : s.plan.Edge ⊕ Unit,
    R.lines.CentralArrow R.frames levels e₀ he₀ (V.vertex (arrSrc α)) (V.vertex (arrTgt α))
  | .inl e => A.placedArrow E (planFrames a) Y R (.inr (.inl (s.plan.edgeSrc e)))
      (.inr (.inl (s.plan.edgeTgt e))) (V.hc _) (V.hc _) ((σ (.inl e)).hs₁) ((σ (.inl e)).hs₂)
      (V.le _) (V.le _) ((s.plan.edgeInt e).map (Int.castRingHom ℤ_[2]))
      (s.plan.edge_route planInputs e)
  | .inr () => A.placedArrow E (planFrames a) Y R (.inr (.inl (.inl ()))) (.inr (.inr ()))
      (V.hc _) (V.hc _) ((σ (.inr ())).hs₁) ((σ (.inr ())).hs₂) (V.le _) (V.le _)
      (a.coldEdge.cleared.val.map (Int.castRingHom ℤ_[2]))
      (fun u v r => Arrow.cleared_route a.cold.agrees s.sourceVertex a.outputVertex u v r)

/-- The incidences of the arrows of the H diagram. -/
def planInc (α : s.plan.Edge ⊕ Unit) : R.lines.ReadIncidence R.frames levels e₀ he₀ :=
  SeedLines.ReadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (planArrow V σ α)

/-- The raw matrix of each edge of the plan on a joint ticket. -/
def planEdgeReads (u : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) :
    s.plan.EdgeMatrices L₀ :=
  fun e => (planInc V σ (.inl e)).read u

/-- The raw matrix of the last arrow on a joint ticket. -/
def planColdRead (u : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) :
    Matrix a.W.α s.root.n.α (Word L₀) :=
  (planInc V σ (.inr ())).read u

/-- The change of a joint frame change at each vertex of the plan, at the precision `L₀.len`. -/
def planNodeChanges (g : R.lines.VertexChanges R.frames levels) : s.plan.NodeChanges L₀ :=
  fun n => reduce (V.le (.inl n)) (g _ (V.vtx (.inl n)))

/-- The change of a joint frame change at the output. -/
def planOutChange (g : R.lines.VertexChanges R.frames levels) : GL a.W.α (Word L₀) :=
  reduce (V.le (.inr ())) (g _ (V.vtx (.inr ())))

/-- **The ticket diagram at a joint ticket.** The changes `g` at the vertices and the output, the
openings `o` at the leaves, the raw matrices of the arrows on the ticket `u`. -/
def planTicketAt (g : R.lines.VertexChanges R.frames levels)
    (o : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n))
    (u : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) : a.TicketDiagram L₀ where
  frames := s.plan.framesOf L₀ (s.plan.changesOf L₀ (planNodeChanges V g) o)
    (s.plan.readingsOf L₀ (planEdgeReads V σ u))
  output := planOutChange V g
  last := planColdRead V σ u * s.plan.colBlk L₀ (s.plan.readingsOf L₀ (planEdgeReads V σ u))

/-- **Normalization at a ticket.** The changes `g` carry the raw matrix of every arrow of the plan
on the ticket `u` to that on `u₀`. -/
def PlanNormal (g : R.lines.VertexChanges R.frames levels)
    (u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) : Prop :=
  ∀ α, (planInc V σ α).act g ((planInc V σ α).read u) = (planInc V σ α).read u₀

/-- The edges of the ticket diagram at `u` in the changed frames are the raw edges at `u₀`. -/
def PlanInside (g g₀ : R.lines.VertexChanges R.frames levels)
    (o o₀ : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n))
    (u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) : Prop :=
  s.plan.readEdges L₀ true (planTicketAt V σ g o u).frames =
    s.plan.readEdges L₀ false (planTicketAt V σ g₀ o₀ u₀).frames

/-- The last arrow at `u` in the changed frames is the raw last arrow at `u₀`. -/
def PlanLast (g g₀ : R.lines.VertexChanges R.frames levels)
    (o o₀ : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n))
    (u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) : Prop :=
  inFrames (planTicketAt V σ g o u).output (planTicketAt V σ g o u).last
      (s.plan.topChange L₀ (planTicketAt V σ g o u).frames) =
    (planTicketAt V σ g₀ o₀ u₀).last

/-- The raw edges of the ticket diagram at `u₀` are the integral words of the plan and its last
arrow is the cleared cold arrow. -/
def PlanReference (g₀ : R.lines.VertexChanges R.frames levels)
    (o₀ : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n))
    (u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) : Prop :=
  s.plan.readEdges L₀ false (planTicketAt V σ g₀ o₀ u₀).frames = s.plan.integralWords L₀ ∧
    (planTicketAt V σ g₀ o₀ u₀).last = DigitWindows.dropZ L₀ a.coldEdge.cleared.val

/-! The results below are `def`s rather than `theorem`s: writing the `.olean` in Lean 4.34.1
scans the type of every public theorem (`symbolFrequency`, `sineQuaNon`), and over this long
context that took more than half an hour; definitions are not scanned. -/

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **(S1), the edges.** If the changes `g` normalize the ticket `u` to `u₀` (`PlanNormal`), the
edges of the ticket diagram at `u` in the changed frames are the raw edges at `u₀`. Only the
arrows of the plan are used. -/
def planTicketAt_inside (g g₀ : R.lines.VertexChanges R.frames levels)
    (o o₀ : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n))
    (u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar)
    (hδ : PlanNormal V σ g u u₀) : PlanInside V σ g g₀ o o₀ u u₀ :=
  s.plan.readEdges_framesOf L₀ _ _ _ _ (s.plan.normal_of L₀ _ o _ _ fun e =>
    (TraceCharts.frameChange_eq_mul_inv _ _ _ _ _).symm.trans (hδ (.inl e)))

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **(S1), the last arrow.** Under the same changes, the last arrow at `u` in the changed frames
is the raw last arrow at `u₀`. -/
def planTicketAt_last (g g₀ : R.lines.VertexChanges R.frames levels)
    (o o₀ : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n))
    (u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar)
    (hδ : PlanNormal V σ g u u₀) : PlanLast V σ g g₀ o o₀ u u₀ := by
  refine s.plan.last_inFrames L₀ _ _ _ _ _ _ ?_ (s.plan.normal_of L₀ _ o _ _ fun e =>
    (TraceCharts.frameChange_eq_mul_inv _ _ _ _ _).symm.trans (hδ (.inl e)))
  rw [s.plan.own_changesOf]
  exact (TraceCharts.frameChange_eq_mul_inv _ _ _ _ _).symm.trans (hδ (.inr ()))

/-- **Registered at one mark.** At the ticket `u₀`, the seat of every arrow is registered at one
mark `m₀` of the Hall (`DeskSeat.Registered`), for the integral systems of its two vertices on
the Hall and their passes. This identifies the frames of all the vertices with the integral bases
at `m₀`; it is kept as an explicit premise (worker-1, #539600). -/
def PlanRegistered (m₀ : D.1.Mark)
    (u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) : Prop :=
  ∀ α, (σ α).Registered (A.framesWith (planFrames a) (.inr (arrSrc α))).integral
    (A.framesWith (planFrames a) (.inr (arrTgt α))).integral
    (A.deskPass E (planFrames a) Y R (.inr (arrSrc α)))
    (A.deskPass E (planFrames a) Y R (.inr (arrTgt α))) (V.le _) (V.le _) m₀ u₀

set_option linter.unusedSectionVars false in
/-- At a registered ticket, every edge of the plan reads its integral matrix. -/
private theorem planEdgeReads_registered {m₀ : D.1.Mark}
    {u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (hreg : PlanRegistered V σ m₀ u₀) (e : s.plan.Edge) :
    planEdgeReads V σ u₀ e = DigitWindows.dropZ L₀ (s.plan.edgeInt e) := by
  have H := hreg (.inl e)
  have key := (σ (.inl e)).read_registered
    (A.framesWith (planFrames a) (.inr (.inl (s.plan.edgeSrc e)))).integral
    (A.framesWith (planFrames a) (.inr (.inl (s.plan.edgeTgt e)))).integral
    (A.deskPass E (planFrames a) Y R (.inr (.inl (s.plan.edgeSrc e))))
    (A.deskPass E (planFrames a) Y R (.inr (.inl (s.plan.edgeTgt e))))
    (A.frames_system_deskPass E (planFrames a) Y R (.inr (.inl (s.plan.edgeSrc e))))
    (A.frames_system_deskPass E (planFrames a) Y R (.inr (.inl (s.plan.edgeTgt e))))
    (A.deskPass_common E (planFrames a) Y R (.inr (.inl (s.plan.edgeSrc e)))
      (.inr (.inl (s.plan.edgeTgt e))) (V.hc _) (V.hc _)) (V.le _) (V.le _)
    ((s.plan.edgeInt e).map (Int.castRingHom ℤ_[2])) (s.plan.edge_route planInputs e) H
  exact key.trans (TraceCharts.map_toZModPow_intCast _ _)

set_option linter.unusedSectionVars false in
/-- At a registered ticket, the last arrow reads the cleared cold arrow. -/
private theorem planColdRead_registered {m₀ : D.1.Mark}
    {u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (hreg : PlanRegistered V σ m₀ u₀) :
    planColdRead V σ u₀ = DigitWindows.dropZ L₀ a.coldEdge.cleared.val := by
  have H := hreg (.inr ())
  have key := (σ (.inr ())).read_registered
    (A.framesWith (planFrames a) (.inr (.inl (.inl ())))).integral
    (A.framesWith (planFrames a) (.inr (.inr ()))).integral
    (A.deskPass E (planFrames a) Y R (.inr (.inl (.inl ()))))
    (A.deskPass E (planFrames a) Y R (.inr (.inr ())))
    (A.frames_system_deskPass E (planFrames a) Y R (.inr (.inl (.inl ()))))
    (A.frames_system_deskPass E (planFrames a) Y R (.inr (.inr ())))
    (A.deskPass_common E (planFrames a) Y R (.inr (.inl (.inl ()))) (.inr (.inr ()))
      (V.hc _) (V.hc _)) (V.le _) (V.le _)
    (a.coldEdge.cleared.val.map (Int.castRingHom ℤ_[2]))
    (fun u v r => Arrow.cleared_route a.cold.agrees s.sourceVertex a.outputVertex u v r) H
  exact key.trans (TraceCharts.map_toZModPow_intCast _ _)

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **(S2) from the readings.** If on the ticket `u₀` every edge of the plan reads its integral
matrix and the last arrow reads the cleared cold arrow, the raw edges of the ticket diagram are
the integral words of the plan and the last arrow is the cleared cold arrow, for any changes `g₀`
and openings `o₀`. -/
def planTicketAt_reference_of_reads (g₀ : R.lines.VertexChanges R.frames levels)
    (o₀ : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n))
    {u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (hedge : ∀ e, planEdgeReads V σ u₀ e = DigitWindows.dropZ L₀ (s.plan.edgeInt e))
    (hcold : planColdRead V σ u₀ = DigitWindows.dropZ L₀ a.coldEdge.cleared.val) :
    PlanReference V σ g₀ o₀ u₀ := by
  have hx : s.plan.readingsOf L₀ (planEdgeReads V σ u₀) = s.plan.integralReadings L₀ :=
    (congrArg (s.plan.readingsOf L₀) (funext hedge)).trans (s.plan.readingsOf_edgeInt L₀)
  refine And.intro ?_ ?_
  · change s.plan.readEdges L₀ false (s.plan.framesOf L₀ _ (s.plan.readingsOf L₀
      (planEdgeReads V σ u₀))) = _
    rw [hx]
    exact s.plan.readEdges_integral L₀ _
  · change planColdRead V σ u₀ * s.plan.colBlk L₀ (s.plan.readingsOf L₀
      (planEdgeReads V σ u₀)) = _
    rw [hx, s.plan.colBlk_integral, Matrix.mul_one]
    exact hcold

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **(S2), the root clause.** At a ticket registered at one mark, the raw edges of the ticket
diagram are the integral words of the plan and the last arrow is the cleared cold arrow, for any
changes `g₀` and openings `o₀`. -/
def planTicketAt_reference (g₀ : R.lines.VertexChanges R.frames levels)
    (o₀ : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n)) {m₀ : D.1.Mark}
    {u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (hreg : PlanRegistered V σ m₀ u₀) : PlanReference V σ g₀ o₀ u₀ :=
  planTicketAt_reference_of_reads V σ g₀ o₀ (planEdgeReads_registered V σ hreg)
    (planColdRead_registered V σ hreg)

/-! ### Framed tickets

At a ticket whose comparisons are the dock transports from one mark followed by changes `T`
(`PlanFramed`), the changes `T` normalize it to a registered ticket. With the inverse and the
composition of normalizations this gives the change of a ticket in the Betti frames. -/

/-- **Framed at one mark.** At the ticket `u`, the seat of every arrow is framed at the mark `m`
of the Hall by the changes `T` at its two vertices (`DeskSeat.Framed`): the raw frames of `u` are
the frames of the integral bases at `m` followed by `T`, one change per vertex for all arrows.
`PlanRegistered` is the case `T = 1`. -/
def PlanFramed (m : D.1.Mark) (T : R.lines.VertexChanges R.frames levels)
    (u : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) : Prop :=
  ∀ α, (σ α).Framed (A.framesWith (planFrames a) (.inr (arrSrc α))).integral
    (A.framesWith (planFrames a) (.inr (arrTgt α))).integral
    (A.deskPass E (planFrames a) Y R (.inr (arrSrc α)))
    (A.deskPass E (planFrames a) Y R (.inr (arrTgt α))) (V.le _) (V.le _) m
    (T (V.vertex (arrSrc α)).1 (V.vertex (arrSrc α)).2)
    (T (V.vertex (arrTgt α)).1 (V.vertex (arrTgt α)).2) u

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
private theorem planEdge_normal_of_framed {m₀ m : D.1.Mark}
    {T : R.lines.VertexChanges R.frames levels}
    {u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (hreg : PlanRegistered V σ m₀ u₀) (hT : PlanFramed V σ m T u) (e : s.plan.Edge) :
    (planInc V σ (.inl e)).act T ((planInc V σ (.inl e)).read u) =
      (planInc V σ (.inl e)).read u₀ := by
  have H := hT (.inl e)
  have H₀ := hreg (.inl e)
  exact (σ (.inl e)).act_framed_of_eq
    (A.framesWith (planFrames a) (.inr (.inl (s.plan.edgeSrc e)))).integral
    (A.framesWith (planFrames a) (.inr (.inl (s.plan.edgeTgt e)))).integral
    (A.deskPass E (planFrames a) Y R (.inr (.inl (s.plan.edgeSrc e))))
    (A.deskPass E (planFrames a) Y R (.inr (.inl (s.plan.edgeTgt e))))
    (A.frames_system_deskPass E (planFrames a) Y R (.inr (.inl (s.plan.edgeSrc e))))
    (A.frames_system_deskPass E (planFrames a) Y R (.inr (.inl (s.plan.edgeTgt e))))
    (A.deskPass_common E (planFrames a) Y R (.inr (.inl (s.plan.edgeSrc e)))
      (.inr (.inl (s.plan.edgeTgt e))) (V.hc _) (V.hc _)) (V.le _) (V.le _)
    ((s.plan.edgeInt e).map (Int.castRingHom ℤ_[2])) (s.plan.edge_route planInputs e)
    (planArrow V σ (.inl e)) rfl T H H₀

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
private theorem planCold_normal_of_framed {m₀ m : D.1.Mark}
    {T : R.lines.VertexChanges R.frames levels}
    {u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (hreg : PlanRegistered V σ m₀ u₀) (hT : PlanFramed V σ m T u) :
    (planInc V σ (.inr ())).act T ((planInc V σ (.inr ())).read u) =
      (planInc V σ (.inr ())).read u₀ := by
  have H := hT (.inr ())
  have H₀ := hreg (.inr ())
  exact (σ (.inr ())).act_framed_of_eq
    (A.framesWith (planFrames a) (.inr (.inl (.inl ())))).integral
    (A.framesWith (planFrames a) (.inr (.inr ()))).integral
    (A.deskPass E (planFrames a) Y R (.inr (.inl (.inl ()))))
    (A.deskPass E (planFrames a) Y R (.inr (.inr ())))
    (A.frames_system_deskPass E (planFrames a) Y R (.inr (.inl (.inl ()))))
    (A.frames_system_deskPass E (planFrames a) Y R (.inr (.inr ())))
    (A.deskPass_common E (planFrames a) Y R (.inr (.inl (.inl ()))) (.inr (.inr ()))
      (V.hc _) (V.hc _)) (V.le _) (V.le _)
    (a.coldEdge.cleared.val.map (Int.castRingHom ℤ_[2]))
    (fun u v r => Arrow.cleared_route a.cold.agrees s.sourceVertex a.outputVertex u v r)
    (planArrow V σ (.inr ())) rfl T H H₀

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **A framed ticket is normalized by its frames.** If `u₀` is registered at one mark and `u` is
framed at a mark by the changes `T`, then `T` normalizes `u` to `u₀`. -/
def planNormal_of_framed {m₀ m : D.1.Mark} {T : R.lines.VertexChanges R.frames levels}
    {u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (hreg : PlanRegistered V σ m₀ u₀) (hT : PlanFramed V σ m T u) : PlanNormal V σ T u u₀ := by
  rintro (e | ⟨⟩)
  · exact planEdge_normal_of_framed V σ hreg hT e
  · exact planCold_normal_of_framed V σ hreg hT

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **The inverse normalization.** If `g` normalizes `u` to `u₀`, then `g⁻¹` normalizes `u₀`
to `u`. -/
def planNormal_inv {g : R.lines.VertexChanges R.frames levels}
    {u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (hg : PlanNormal V σ g u u₀) : PlanNormal V σ g⁻¹ u₀ u := by
  intro α
  exact (congrArg ((planInc V σ α).act g⁻¹) (hg α)).symm.trans
    (TraceCharts.SeedLines.ofCentralArrow_act_inv_mul (planArrow V σ α) g _)

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **Composition of normalizations.** If `g₁` normalizes `u` to `v` and `g₂` normalizes `v`
to `w`, then `g₂ * g₁` normalizes `u` to `w`. -/
def planNormal_trans {g₁ g₂ : R.lines.VertexChanges R.frames levels}
    {u v w : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar}
    (h₁ : PlanNormal V σ g₁ u v) (h₂ : PlanNormal V σ g₂ v w) : PlanNormal V σ (g₂ * g₁) u w := by
  intro α
  exact (TraceCharts.SeedLines.ofCentralArrow_act_mul (planArrow V σ α) g₁ g₂ _).trans
    ((congrArg ((planInc V σ α).act g₂) (h₁ α)).trans (h₂ α))

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
