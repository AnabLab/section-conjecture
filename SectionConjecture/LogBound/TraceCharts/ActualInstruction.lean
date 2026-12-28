import SectionConjecture.LogBound.TraceCharts.OneOrbit

/-!
# The actual H instruction

Trmark 189–222, 298–332 and 397–425; #3672 (comments 8151502652 and 8157434443). The H
instruction reads a finite diagram on the raw joint ticket and applies one change of frames at
every vertex, chosen from the reading alone, after which every coordinate of the diagram takes
one fixed value.

The diagram consists of incidences read through the spread (`SpreadIncidence`). Each is
readable (`JointDiagram.ofIncidences_readable`). If in every fibre of the spread one change of
frames relates the coordinates of any two points (`JointSpread.FibreOrbit`), the diagram is in one
orbit (`JointDiagram.oneOrbit_ofIncidences`). Then the instruction exists
(`JointDiagram.actualInstruction`): for a reference ticket `u₀`, after the change `δ.shift.raw u`
every coordinate of every raw joint ticket `u` equals its value at `u₀`
(`TicketInstruction.normalizes_ofIncidences_iff`). The raw joint ticket itself is kept: at every
seat the route is the push by that change of the original projected vertex
(`TicketInstruction.sampledRoute_shift`).

Which incidences (worker-1 #521166 and #523505, oai-miner #518356 and #521899): no consumer of
H reads a map between systems. The normalized start of each seed is its own zero vertex after
the change, so the step of its ticket is `1` (`CuspPattern`, the identity case, no incidence).
What remains are the incidences in the frame of one vertex: the auxiliary shears at the tips
(`auxiliaryVector`), the common cusp root (`cuspRoot`) and the intrinsic test subgroups
(`testSubgroup`). They are constructed with `SpreadIncidence.ofRoom` and their `FibreOrbit` is
proved separately.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors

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

/-- **The raw projection is kept** (section-manager-codex #525634, worker-2 #525611). The
instruction only supplies the change `δ.shift.raw u` at each raw joint ticket `u`. At every seat
the route of seed `i` is the push by that change, in the chosen level torsor of the seed, of the
original vertex projected from `u` itself; with the change `1` it is the raw vertex. -/
theorem TicketInstruction.sampledRoute_shift (δ : a.TicketInstruction F levels e₀ he₀)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) (i : S) {l b₀ : ℕ} {Y₀ : Type}
    (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i) (pr : Fin (l + 1) → J i)
    (shear : Fin (l + 1) → Equiv.Perm Y₀) (j : Fin (l + 1)) :
    (a.sampledRoute F levels e₀ he₀ u i h₀ hi pr (δ.shift.raw u i) shear j).1 =
      (SeedLine.seedLevel (a.line i) (F i) (levels i)).push (δ.shift.raw u i (pr j))
        ((a.line i).seedSampledVertex (he₀ i) (pr j) h₀ hi (AtOrder.base a F levels e₀ he₀ u)
          (AtOrder.point a F levels e₀ he₀ u ⟨i, pr j⟩)).1 :=
  rfl

/-- **What the instruction gives, literally.** For the diagram of a family of incidences read
through the spread, normalizing to the values at `u₀` means: for every raw joint ticket `u` and
every incidence `α`, the change `δ.shift.raw u` carries the coordinate of `α` at `u` to its
coordinate at `u₀`. -/
theorem TicketInstruction.normalizes_ofIncidences_iff {Js : a.JointSpread F levels e₀ he₀}
    {Λ : Type} [Fintype Λ] (inc : Λ → SpreadIncidence Js)
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) (δ : a.TicketInstruction F levels e₀ he₀) :
    δ.Normalizes (JointDiagram.ofIncidences a F levels e₀ he₀ fun α => (inc α).inc)
        (fun α => (inc α).inc.read u₀) ↔
      ∀ (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) α,
        (inc α).inc.act (δ.shift.raw u) ((inc α).inc.read u) = (inc α).inc.read u₀ :=
  Iff.rfl

/-- **The actual H instruction.** For a finite family of incidences read through the spread,
with one orbit of the frame changes in every fibre of the spread, there is one instruction,
reading only the readable idempotents of the raw joint ticket, after which every coordinate of
every raw joint ticket equals its value at the reference ticket `u₀`. -/
theorem JointDiagram.actualInstruction {Js : a.JointSpread F levels e₀ he₀} {Λ : Type}
    [Fintype Λ] (inc : Λ → SpreadIncidence Js) (ho : Js.FibreOrbit inc)
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    ∃ δ : a.TicketInstruction F levels e₀ he₀,
      δ.Normalizes (JointDiagram.ofIncidences a F levels e₀ he₀ fun α => (inc α).inc)
        (fun α => (inc α).inc.read u₀) :=
  (JointDiagram.ofIncidences a F levels e₀ he₀ fun α => (inc α).inc).exists_normalizes
    (JointDiagram.ofIncidences_readable _) (JointDiagram.oneOrbit_ofIncidences inc ho u₀)

/-- **The prepared page.** After the change `δ`, the cross-system incidences of the prepared
residue tree (the central arrows between systems, the induced lattices and the output quotient)
read the values `page` of the fixed page at every raw joint ticket. The other kinds need no such
condition: repeated copies and level reductions use the same original frame, and the full start is
read by the identity. -/
def TicketInstruction.PreparedPage (δ : a.TicketInstruction F levels e₀ he₀)
    {Js : a.JointSpread F levels e₀ he₀} {Λ' : Type} (arrows : Λ' → SpreadIncidence Js)
    (page : ∀ α, (arrows α).inc.Value) : Prop :=
  ∀ (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) α,
    (arrows α).inc.act (δ.shift.raw u) ((arrows α).inc.read u) = page α

/-- If `δ` normalizes the arrows to their values at the reference ticket `u₀`, the prepared page
holds exactly when the arrows read the fixed page at `u₀`. -/
theorem TicketInstruction.preparedPage_iff {Js : a.JointSpread F levels e₀ he₀}
    {Λ' : Type} (arrows : Λ' → SpreadIncidence Js) (page : ∀ α, (arrows α).inc.Value)
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) (δ : a.TicketInstruction F levels e₀ he₀)
    (hδ : ∀ (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) α,
      (arrows α).inc.act (δ.shift.raw u) ((arrows α).inc.read u) = (arrows α).inc.read u₀) :
    δ.PreparedPage arrows page ↔ ∀ α, (arrows α).inc.read u₀ = page α := by
  constructor
  · intro h α
    exact (hδ u₀ α).symm.trans (h u₀ α)
  · intro h u α
    exact (hδ u α).trans (h α)

/-- **The actual H instruction with the prepared page.** For the retained incidences `inc` and
the arrows of the prepared residue tree together, with one orbit of the frame changes in every
fibre of the spread, one instruction normalizes every retained coordinate to its value at `u₀`,
and gives the prepared page as soon as the arrows read the fixed page at `u₀`. -/
theorem JointDiagram.actualInstruction_prepared {Js : a.JointSpread F levels e₀ he₀}
    {Λ Λ' : Type} [Fintype Λ] [Fintype Λ'] (inc : Λ → SpreadIncidence Js)
    (arrows : Λ' → SpreadIncidence Js) (ho : Js.FibreOrbit (Sum.elim inc arrows))
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) (page : ∀ α, (arrows α).inc.Value)
    (at₀ : ∀ α, (arrows α).inc.read u₀ = page α) :
    ∃ δ : a.TicketInstruction F levels e₀ he₀,
      δ.Normalizes (JointDiagram.ofIncidences a F levels e₀ he₀ fun α => (inc α).inc)
        (fun α => (inc α).inc.read u₀) ∧ δ.PreparedPage arrows page := by
  obtain ⟨δ, hδ⟩ := JointDiagram.actualInstruction (Sum.elim inc arrows) ho u₀
  rw [TicketInstruction.normalizes_ofIncidences_iff] at hδ
  refine ⟨δ, fun u α => hδ u (Sum.inl α), ?_⟩
  exact (TicketInstruction.preparedPage_iff arrows page u₀ δ
    (fun u α => hδ u (Sum.inr α))).mpr at₀

end SeedLines
end SectionConjecture.LogBound.TraceCharts
