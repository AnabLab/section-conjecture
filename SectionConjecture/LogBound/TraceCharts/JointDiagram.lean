import SectionConjecture.LogBound.TraceCharts.TicketInstruction

/-!
# The finite diagram of the H instruction on the joint cover

Trmark 189–220, 298–332, 397–425 and #3672 comment 8151502652 ("Finite lemma", "Exact
producer obligation"). Fix the key and the levels before sampling. The finite diagram of a
raw joint ticket `u` is a finite list of incidences, each with a coordinate in the frames of
`u`. Its kinds are listed in `DiagramKind`. The nominal output identifications, the last change
to nominated coordinates, externally prescribed test subgroups and the analytic path matrices are
not in it (#3672 8157434443, point 4).

A simultaneous change of the chosen frames at the named vertices acts on the coordinates. It
is a single change for each shared object. The actual instruction is a `TicketInstruction`
whose changes put the coordinates of every ticket in one fixed tuple `D_*`
(`TicketInstruction.Normalizes`).

The producer obligations on the actual data are:
* the diagram: every incidence of `DiagramKind` as an arrow of `JointDiagram`;
* readability at the paid levels (`JointDiagram.Readable`): every coordinate is read by a
  readable idempotent of `AtOrder.joint`;
* one orbit (`JointDiagram.OneOrbit`): the coordinates of every ticket are carried to `D_*`
  by some change. This follows by continuation along étale paths on the connected spread.

Given these, the instruction exists (`JointDiagram.exists_normalizing`). Its use, the same
issued program on the same day for all five readings, is the content of `HPick`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors

/-- The kinds of incidence in the finite diagram of a raw joint ticket (trmark 189–220,
#3672 8151502652). -/
inductive DiagramKind
  /-- A map of the central systems over `σ = 0`, read in the frames of both endpoints at their
  own factors, including the tangential realization maps, subobjects and both arrows into an
  intermediate quotient. -/
  | systemMap
  /-- A lattice used for residues at the required precision, with its saturation before
  reduction and the cleared maps on both real copies. -/
  | residueLattice
  /-- An intermediate quotient of the residue. The final restriction and quotient giving the
  measured output are deferred and are not in the diagram. -/
  | outputQuotient
  /-- A subgroup intrinsic to the residue. Externally prescribed test subgroups in a nominated
  fibre are not in the diagram. -/
  | testSubgroup
  /-- The reduction of a frame to a lower level. -/
  | reduction
  /-- An identification between repeated presentations of one object, with one frame for all
  its uses. -/
  | copy
  /-- An arithmetic vector at an auxiliary vertex. -/
  | auxiliaryVector
  /-- The tangential identification at the rooted cusp, on one coherent root. -/
  | cuspRoot
  /-- The source feed and constant coordinate matrix of a step of the common plan. -/
  | sourceFeed
  deriving DecidableEq

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- **The finite diagram on the joint cover.** Finitely many incidences, each with
finitely many possible coordinates. Every raw joint ticket gives a coordinate of each, in the
frames of the ticket at the vertices where the incidence is written. A simultaneous change
of frames acts on the coordinates. Only the changes at those vertices matter. -/
structure JointDiagram where
  /-- The incidences. -/
  Arrow : Type
  [fin : Fintype Arrow]
  /-- The kind of each incidence. -/
  kind : Arrow → DiagramKind
  /-- The vertices in whose frames the incidence is written. -/
  vertices : Arrow → Set (Σ t, J t)
  /-- The possible coordinates of an incidence. -/
  Value : Arrow → Type
  [finValue : ∀ α, Finite (Value α)]
  /-- The coordinates of each incidence on a raw joint ticket. -/
  coord : (AtOrder.joint a F levels e₀ he₀ →+* qbar) → ∀ α, Value α
  /-- A simultaneous change of the chosen frames acting on the coordinates. -/
  act : a.VertexChanges F levels → ∀ α, Value α → Value α
  /-- The change acts on an incidence only through its vertices. -/
  act_local : ∀ g g' α, (∀ v ∈ vertices α, g v.1 v.2 = g' v.1 v.2) → act g α = act g' α

attribute [instance] JointDiagram.fin JointDiagram.finValue

variable {a F levels e₀ he₀}

/-- **Readable at the paid levels.** Each value of each coordinate is cut out by a readable
idempotent of the joint algebra (#3672 8151502652, "Exact producer obligation"). -/
def JointDiagram.Readable (Dg : a.JointDiagram F levels e₀ he₀) : Prop :=
  ∀ α (d : Dg.Value α), ∃ e : AtOrder.joint a F levels e₀ he₀,
    IsIdempotentElem e ∧ e ∈ a.readable F levels e₀ he₀ ∧
      ∀ u : AtOrder.joint a F levels e₀ he₀ →+* qbar, u e = 1 ↔ Dg.coord u α = d

/-- **One orbit.** Some change carries the coordinates of each ticket to the tuple `Dstar`.
On the connected spread this is continuation along an étale path. -/
def JointDiagram.OneOrbit (Dg : a.JointDiagram F levels e₀ he₀) (Dstar : ∀ α, Dg.Value α) :
    Prop :=
  ∀ u : AtOrder.joint a F levels e₀ he₀ →+* qbar,
    ∃ g : a.VertexChanges F levels, ∀ α, Dg.act g α (Dg.coord u α) = Dstar α

/-- **The instruction normalizes the diagram.** On every raw joint ticket its changes put the
coordinates in the fixed tuple `Dstar`: `s(D(u)) · D(u) = D_*`. -/
def TicketInstruction.Normalizes (δ : a.TicketInstruction F levels e₀ he₀)
    (Dg : a.JointDiagram F levels e₀ he₀) (Dstar : ∀ α, Dg.Value α) : Prop :=
  ∀ (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) α,
    Dg.act (δ.shift.raw u) α (Dg.coord u α) = Dstar α

variable (a F levels e₀ he₀)

/-- **The actual H instruction** on the joint data: one finite instruction, read by
idempotents in the subring that `SameReadings` keeps, which puts the finite diagram of every
raw joint ticket in one set of coordinates. -/
def ActualInstruction (Dg : a.JointDiagram F levels e₀ he₀) : Prop :=
  ∃ (δ : a.TicketInstruction F levels e₀ he₀) (Dstar : ∀ α, Dg.Value α), δ.Normalizes Dg Dstar

variable {a F levels e₀ he₀}

/-- **The finite lemma.** A readable diagram in one orbit has an actual instruction. The rule
reads the coordinates off the idempotents, so it depends only on the readings. It applies one
change, chosen once for each possible code. -/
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

/-- A readable diagram in one orbit has an actual instruction. -/
theorem JointDiagram.exists_normalizing (Dg : a.JointDiagram F levels e₀ he₀)
    (hr : Dg.Readable) {Dstar : ∀ α, Dg.Value α} (ho : Dg.OneOrbit Dstar) :
    a.ActualInstruction F levels e₀ he₀ Dg :=
  let ⟨δ, hδ⟩ := Dg.exists_normalizes hr ho
  ⟨δ, Dstar, hδ⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
