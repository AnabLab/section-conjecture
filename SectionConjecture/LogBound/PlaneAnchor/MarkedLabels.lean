import SectionConjecture.LogBound.PlaneAnchor.ComponentDimension
import SectionConjecture.LogBound.PlaneAnchor.IncidenceLabels
import SectionConjecture.LogBound.PlaneAnchor.LabelNormalization
import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegularProof
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# The normalization bound with the actual node labels

For trperiod, Lemma `lem:gen`, the omitted edge is P. The true branch
lies on the original curve at every node, and the false branch at P
lies on the joining line. Keep the affine coordinates of every node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module Smoothing
open OAI.NumberTheory.Transcendence Betti Analytic Geo PeriodBounds MarkedSystems GeometricFamilies

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x
local notation "k" => SFT.Hom.an (r.I.c ≫ r.I.π) pt

/-- Keep the tree edge separate in the index type of the collars. -/
def treeIndex (A : Type) : Option A ≃ A ⊕ Unit where
  toFun := fun i => match i with
    | some a => .inl a
    | none => .inr ()
  invFun := Sum.elim some (fun _ => none)
  left_inv := by rintro (_|a) <;> rfl
  right_inv := by rintro (a|⟨⟩) <;> rfl

/-- The curve and the line stay in the order of the two labelled branches. -/
structure CutLabels where
  nodes : Option G ≃ r.I.E.pt pt
  branch : ∀ i z, (r.I.branch z).an pt (nodes i) =
    Sum.elim (r.I.c.an pt) (r.I.l.an pt)
      (planeBranch (fun b i => r.eo i ≫ r.I.r b) (fun i => r.ea i ≫ r.I.b)
        (fun i => r.ea i ≫ r.I.k) r.I.Q r.I.P r.I.jQ r.I.jP z
        (treeIndex G i) (SFT.basePt pt))
  reps : ∀ i, PSpace.Rep
    ((PlaneEquation.model W.a).incl ((W.m.hom.an _) (r.z.pt (r.I.i.an pt (nodes i)))))
    ![x (r.p.ψ (W.ν (treeIndex G i) 0)), 1, x (r.p.ψ (W.ν (treeIndex G i) 2))]

/-- Bring the incidence labels to the affine chart in the prescribed order. -/
theorem cut_labels : Nonempty (CutLabels r x) := by
  obtain ⟨e, branches, reps⟩ := incidence_labels r x
  refine ⟨(treeIndex G).trans e, fun i => branches _, fun i => ?_⟩
  have eq : ((x.toRingHom.comp r.p.ψ) ∘ W.ν (treeIndex G i)) =
      ![x (r.p.ψ (W.ν (treeIndex G i) 0)), 1, x (r.p.ψ (W.ν (treeIndex G i) 2))] := by
    funext j
    fin_cases j
    · rfl
    · exact (r.nodal x.toRingHom).affine _
    · rfl
  rw [← eq]
  exact reps _


/-- Bound the central cohomology by the component rows and the graph rows,
with one copy of the original line even away from the distinguished mark. -/
theorem CutLabels.bound [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    [BettiMarkingLaws] [TracePurity] [Cell.HBFinite]
    (F : CutLabels r x) {B : Type} [Fintype B]
    (rank : finrank ℚ ((Cell.single r.I.C).HB pt ℚ 1) = Fintype.card B) :
    let node : C(Option G, r.I.Z.pt pt) :=
      ⟨fun i => r.I.i.an pt (F.nodes i), continuous_of_discreteTopology⟩
    Nonempty (Normalization node k) ∧ FiniteDimensional ℚ (cohom ℚ (r.I.Z.pt pt) 1) ∧
      finrank ℚ (cohom ℚ (r.I.Z.pt pt) 1) ≤ Fintype.card G + Fintype.card B := by
  intro node
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have := AnRegular.assemblyStep
  have : Smooth r.I.J.π := r.l.smooth_π
  have : IsProjective r.I.J.π := IsProjective.of_isPullback r.l.pb inferInstance
  have : IsProper r.I.C.π := IsProjective.isProper _
  have : IsProper r.I.J.π := IsProjective.isProper _
  have := r.I.C.π.compactSpace_an pt
  have := r.I.J.π.compactSpace_an pt
  obtain ⟨pc, dc⟩ := r.component_dimension x
  obtain ⟨pj, dj, sub⟩ := r.joining_dimension x
  have curve (i) : (r.I.branch true).an pt (F.nodes i) ∈ Set.range (r.I.c.an pt) := by
    rw [F.branch]
    rcases i with _ | ((i|i)|i) <;> exact ⟨_, rfl⟩
  have tree : (r.I.branch false).an pt (F.nodes none) ∈ Set.range (r.I.l.an pt) := by
    rw [F.branch]
    exact ⟨_, rfl⟩
  obtain ⟨n, meets, root, fibres, ⟨line⟩⟩ :=
    r.I.label_normalization_at pt (r.I.C.bettiRegular pt) (r.I.J.bettiRegular pt)
      (r.I.Z.bettiRegular pt) dc dj F.nodes node (fun _ => rfl) curve tree
  exact ⟨⟨n⟩, n.bound_at_mark r.I.C r.I.J x meets root fibres line sub rank.le⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
