import SectionConjecture.LogBound.TraceCharts.TipFrames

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

end SeedLines

end SectionConjecture.LogBound.TraceCharts
