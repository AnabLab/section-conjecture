import SectionConjecture.LogBound.TraceCharts.TipFrames
import SectionConjecture.LogBound.TraceCharts.TipArrows

/-!
# The reduction of the H instruction

Trmark 189–220 and #3672 comment 8151502652 ("Finite lemma", "Exact producer obligation").
The actual H instruction (`ActualInstruction`) puts the finite diagram of every raw joint
ticket in one set of coordinates. This file derives it from the incidences of the diagram.

* `SeedLines.normalizes_ofIncidences`: the same instruction puts every ticket at the
  coordinates of a fixed reference ticket `u₀`.
* `SeedLines.actualInstruction_ofIncidences`: a finite family of incidences, read through the
  actual spread and equivariant under the changes of frame, has an actual instruction. The
  diagram is readable (`JointDiagram.ofIncidences_readable`) and lies in one orbit
  (`JointDiagram.oneOrbit_ofIncidences`, `JointSpread.fibreOrbit_of_decks` with the actual
  decks `AtSpread.decks`), so `JointDiagram.exists_normalizing` applies.
* `SeedLines.SpreadIncidence.ofCentralArrow`: a central arrow (`CentralArrow`, #5219/#5245) as
  an incidence through the actual spread, with its equivariance.
* `SeedLines.HDiagram`: the actual H diagram by kind: the central arrows of the plan, the
  hot-to-seed block (`DeskHot`, a named input) and the single-frame incidences (`TipFrames`).
  `HDiagram.normalizes` and `HDiagram.actualInstruction` give its actual instruction, and
  `HDiagram.normalizes_registered` puts every central arrow of every ticket at the matrices it
  reads on the reference ticket.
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
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

omit [Nontrivial (C.P.Cover B.ring)] in
/-- **The normalizing instruction for a given tuple.** A readable diagram in the orbit of
`Dstar` has an instruction putting every ticket at `Dstar` itself (the construction of
`JointDiagram.exists_normalizing`, keeping the tuple). -/
theorem JointDiagram.exists_normalizes (Dg : a.JointDiagram F levels e₀ he₀)
    (hr : Dg.Readable) {Dstar : ∀ α, Dg.Value α} (ho : Dg.OneOrbit Dstar) :
    ∃ δ : a.TicketInstruction F levels e₀ he₀, δ.Normalizes Dg Dstar := by
  classical
  choose e he using hr
  let _ : ∀ α, Fintype (Dg.Value α) := fun α => Fintype.ofFinite _
  let δ : a.TicketInstruction F levels e₀ he₀ :=
    { E := Σ α, Dg.Value α
      e := fun x => e x.1 x.2
      idem := fun x => (he x.1 x.2).1
      mem := fun x => (he x.1 x.2).2.1
      rule := fun c =>
        if h : ∃ u : AtOrder.joint a F levels e₀ he₀ →+* qbar,
            {x : Σ α, Dg.Value α | u (e x.1 x.2) = 1} = c
          then (ho h.choose).choose else 1 }
  refine ⟨δ, fun u α => ?_⟩
  have hc : ∃ v : AtOrder.joint a F levels e₀ he₀ →+* qbar,
      {x : Σ α, Dg.Value α | v (e x.1 x.2) = 1} = δ.code u := ⟨u, rfl⟩
  have hraw : δ.shift.raw u = (ho hc.choose).choose := dite_eq_left hc
  have hsame : Dg.coord u α = Dg.coord hc.choose α :=
    (((he α (Dg.coord u α)).2.2 hc.choose).mp
      ((Set.ext_iff.mp hc.choose_spec ⟨α, Dg.coord u α⟩).mpr
        (((he α (Dg.coord u α)).2.2 u).mpr rfl))).symm
  rw [hraw, hsame]
  exact (ho hc.choose).choose_spec α

/-- **The instruction normalizes to a reference ticket.** For a finite family of equivariant
incidences read through the actual spread and any raw joint ticket `u₀`, one finite instruction
puts the coordinates of every raw joint ticket at those of `u₀`: in the normalized frames every
incidence has the coordinate it has on the reference ticket. -/
theorem normalizes_ofIncidences {Λ : Type} [Fintype Λ]
    (inc : Λ → SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀))
    (heq : ∀ α, (inc α).Equivariant (AtSpread.decks a F levels e₀ he₀))
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    ∃ δ : a.TicketInstruction F levels e₀ he₀,
      δ.Normalizes (JointDiagram.ofIncidences a F levels e₀ he₀ fun α => (inc α).inc)
        fun α => (inc α).inc.read u₀ :=
  JointDiagram.exists_normalizes _ (JointDiagram.ofIncidences_readable _)
    (JointDiagram.oneOrbit_ofIncidences inc
      (JointSpread.fibreOrbit_of_decks (AtSpread.decks a F levels e₀ he₀) inc heq) u₀)

/-- **The actual instruction from equivariant incidences** (the finite lemma of #3672
8151502652). A finite family of incidences read through the actual spread, each equivariant
under the changes of frame on the actual frames, has an actual instruction, given one raw joint
ticket `u₀`: its coordinates are the fixed tuple `D_*`. -/
theorem actualInstruction_ofIncidences {Λ : Type} [Fintype Λ]
    (inc : Λ → SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀))
    (heq : ∀ α, (inc α).Equivariant (AtSpread.decks a F levels e₀ he₀))
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    a.ActualInstruction F levels e₀ he₀
      (JointDiagram.ofIncidences a F levels e₀ he₀ fun α => (inc α).inc) :=
  JointDiagram.exists_normalizing _ (JointDiagram.ofIncidences_readable _)
    (JointDiagram.oneOrbit_ofIncidences inc
      (JointSpread.fibreOrbit_of_decks (AtSpread.decks a F levels e₀ he₀) inc heq) u₀)

namespace SpreadIncidence

variable (a F levels e₀ he₀) in
/-- **The incidence of a central arrow, read through the actual spread.** Its coordinate is the
matrix of the arrow at the point of the actual desk of its two vertices. A change of the frames
at the two endpoints acts by `frameChange` (`M ↦ g₂ * M * g₁⁻¹` at the precision of the arrow),
as for `ReadIncidence.ofCentralArrow`. -/
def ofCentralArrow {v₁ v₂ : Σ t, J t} (A : a.CentralArrow F levels e₀ he₀ v₁ v₂) :
    SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) :=
  ofActualPair v₁ v₂ .systemMap A.base A.matrix A.horizontal
    fun g₁ g₂ M => frameChange A.le₁ A.le₂ g₁ g₂ M

/-- **The incidence of a central arrow is equivariant**, by `CentralArrow.equivariant`. -/
theorem ofCentralArrow_equivariant {v₁ v₂ : Σ t, J t}
    (A : a.CentralArrow F levels e₀ he₀ v₁ v₂) :
    (ofCentralArrow a F levels e₀ he₀ A).Equivariant (AtSpread.decks a F levels e₀ he₀) :=
  ofActualPair_equivariant v₁ v₂ .systemMap A.base A.matrix A.horizontal _ A.equivariant

/-- The incidence of a central arrow is that of `ReadIncidence.ofCentralArrow`, read through the
actual spread. -/
theorem ofCentralArrow_inc {v₁ v₂ : Σ t, J t} (A : a.CentralArrow F levels e₀ he₀ v₁ v₂) :
    (ofCentralArrow a F levels e₀ he₀ A).inc = ReadIncidence.ofCentralArrow a F levels e₀ he₀ A :=
  rfl

/-- The coordinate of a central arrow on a raw joint ticket is the matrix of the arrow at a
point of the desk over its base point. -/
theorem ofCentralArrow_read {v₁ v₂ : Σ t, J t} (A : a.CentralArrow F levels e₀ he₀ v₁ v₂)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    ∃ x, (ofCentralArrow a F levels e₀ he₀ A).inc.read u = A.matrix x :=
  ⟨_, rfl⟩

end SpreadIncidence

section TipCusp

variable {v₁ v₂ : Σ t, J t}
  (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
  {u : (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀ →+* ℂ} {s₁ : (a.line v₁.1).cage.W.Mark}
  (hs₁ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
    ((a.line v₁.1).cage.W.loc s₁).toRingHom)
  (e : Sol (u.comp (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E)

/-- **The comparisons of an ordinary vertex and a cusp vertex** on their actual desk, at the
complex point `u` of the desk base: the tip comparison at the ordinary source `v₁` over the mark
`s₁`, and the comparison against the fixed room point `e` at the target `v₂`, a cusp included
(`cuspComparison₂`). This is the pair of the hot-to-seed arrow: the hot system at `v₁`, the
limiting seed frame at `v₂`. -/
def PairComparison.ofTipCusp :
    a.PairComparison F levels e₀ he₀ v₁ v₂ (EtalePathAction.seat u) where
  cmp₁ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison hc hs₁).cmp
  cmp₂ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).cuspComparison₂ e).cmp
  ρ₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipMonodromy hc hs₁
  ρ₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).cuspMonodromy₂ e
  equivariant₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison_deck hc hs₁
  equivariant₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).cuspComparison₂_deck e
  transport₁ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison hc hs₁).transport
  transport₂ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).cuspComparison₂ e).transport

/-- **The central arrow from an ordinary vertex to a cusp vertex.** A matrix `M₀` intertwining
the tip monodromy at `v₁` with the monodromy of the room point `e` at `v₂` on every loop of the
desk (for the hot-to-seed arrow: `desk_hot_transport`, #5313), read at the precision `K`. -/
def PairComparison.arrowOfTipCusp {K : ℕ} (le₁ : K ≤ levels v₁.1) (le₂ : K ≤ levels v₂.1)
    (M₀ : Matrix (F v₂.1).I (F v₁.1).I (ZMod (2 ^ K)))
    (hM₀ : ∀ γ, M₀ * (reduce le₁
        ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipMonodromy hc hs₁ γ)).val =
      (reduce le₂ ((a.actualDesk F levels e₀ he₀ v₁ v₂).cuspMonodromy₂ e γ)).val * M₀) :
    a.CentralArrow F levels e₀ he₀ v₁ v₂ :=
  (PairComparison.ofTipCusp hc hs₁ e).arrow le₁ le₂ M₀ hM₀

end TipCusp

variable (a F levels e₀ he₀) in
/-- **The actual H diagram, by kind** (trmark 189–220; #3672 8151502652, "Finite lemma"):

* `arrow`: the central arrows of the plan, each from the system of one vertex to the system of
  another (`CentralArrow`; for two ordinary vertices on one hall `PairComparison.arrowOfHall`,
  #5245, with the intertwiner of `Arrow.cleared_route`, #5199);
* `hot`: the incidences of the hot-to-seed block (`DeskHot`, section-manager-codex), a named
  input until it is published;
* `single`: the single-frame incidences, as auxiliary columns at ordinary vertices
  (`SpreadIncidence.ofTipColumn`, whose fixed column `hw` is its input) and cusp roots
  (`SpreadIncidence.ofCuspRoot`), with their equivariance (`TipFrames`).

The central arrows are equivariant by construction. The other kinds come with their
equivariance. -/
structure HDiagram where
  /-- The central arrows of the plan. -/
  Arr : Type
  [finArr : Fintype Arr]
  /-- The source vertex of an arrow. -/
  src : Arr → Σ t, J t
  /-- The target vertex of an arrow. -/
  tgt : Arr → Σ t, J t
  /-- The central arrow from the system at the source to the system at the target. -/
  arrow : ∀ f, a.CentralArrow F levels e₀ he₀ (src f) (tgt f)
  /-- The incidences of the hot-to-seed block. -/
  Hot : Type
  [finHot : Fintype Hot]
  hot : Hot → SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀)
  hot_equivariant : ∀ h, (hot h).Equivariant (AtSpread.decks a F levels e₀ he₀)
  /-- The single-frame incidences: auxiliary columns and cusp roots. -/
  Single : Type
  [finSingle : Fintype Single]
  single : Single → SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀)
  single_equivariant : ∀ c, (single c).Equivariant (AtSpread.decks a F levels e₀ he₀)

attribute [instance] HDiagram.finArr HDiagram.finHot HDiagram.finSingle

namespace HDiagram

variable (Dh : a.HDiagram F levels e₀ he₀)

/-- The incidences of the H diagram: the central arrows, the hot block, the single frames. -/
abbrev Index : Type := Dh.Arr ⊕ Dh.Hot ⊕ Dh.Single

/-- The incidence of each index, read through the actual spread. -/
def inc : Dh.Index → SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀)
  | .inl f => SpreadIncidence.ofCentralArrow a F levels e₀ he₀ (Dh.arrow f)
  | .inr (.inl h) => Dh.hot h
  | .inr (.inr c) => Dh.single c

/-- Every incidence of the H diagram is equivariant. -/
theorem inc_equivariant : ∀ α, (Dh.inc α).Equivariant (AtSpread.decks a F levels e₀ he₀)
  | .inl f => SpreadIncidence.ofCentralArrow_equivariant (Dh.arrow f)
  | .inr (.inl h) => Dh.hot_equivariant h
  | .inr (.inr c) => Dh.single_equivariant c

/-- **The finite diagram of the H instruction.** -/
def diagram : a.JointDiagram F levels e₀ he₀ :=
  JointDiagram.ofIncidences a F levels e₀ he₀ fun α => (Dh.inc α).inc

/-- **The actual H instruction, normalized at a reference ticket.** For every raw joint ticket
`u₀`, one finite instruction puts the diagram of every raw joint ticket at the coordinates of
`u₀`: every central arrow at its matrix on the point of `u₀`, every other incidence at its
coordinate on `u₀`. -/
theorem normalizes (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    ∃ δ : a.TicketInstruction F levels e₀ he₀,
      δ.Normalizes Dh.diagram fun α => (Dh.inc α).inc.read u₀ :=
  normalizes_ofIncidences Dh.inc Dh.inc_equivariant u₀

/-- **The actual H instruction** (`ActualInstruction`) of the H diagram. -/
theorem actualInstruction (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    a.ActualInstruction F levels e₀ he₀ Dh.diagram :=
  actualInstruction_ofIncidences Dh.inc Dh.inc_equivariant u₀

/-- **The instruction at registered readings.** If the central arrows of a raw joint ticket `u₀`
read prescribed matrices `M f` (for the arrows of the plan: the cleared intertwiners modulo
`2 ^ K`, `PairComparison.arrowOfHall_matrix_registered`), one finite instruction puts every
central arrow of every raw joint ticket at `M f`, and every other incidence at its coordinate on
`u₀`. -/
theorem normalizes_registered (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (M : ∀ f, Matrix (F (Dh.tgt f).1).I (F (Dh.src f).1).I (ZMod (2 ^ (Dh.arrow f).K)))
    (hM : ∀ f, (Dh.inc (.inl f)).inc.read u₀ = M f) :
    ∃ δ : a.TicketInstruction F levels e₀ he₀,
      δ.Normalizes Dh.diagram (fun α => (Dh.inc α).inc.read u₀) ∧
      ∀ (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) f,
        Dh.diagram.act (δ.shift.raw u) (.inl f) (Dh.diagram.coord u (.inl f)) = M f := by
  obtain ⟨δ, hδ⟩ := Dh.normalizes u₀
  exact ⟨δ, hδ, fun u f => (hδ u (.inl f)).trans (hM f)⟩

end HDiagram

end SeedLines

end SectionConjecture.LogBound.TraceCharts
