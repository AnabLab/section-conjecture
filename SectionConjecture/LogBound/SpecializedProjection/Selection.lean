import SectionConjecture.LogBound.SpecializedProjection.Admissible

/-!
# One closed sample with the actual local evaluations

Proposition 12.1 (`prop:two`). The fixed field enlargement and the
fixed multiple enter the same binary index. The sample retains the
degrees, cost and closeness of the arithmetic construction.
-/

open Topology
open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}

open Projection.Geometry

open SmallDivision AV.Local

/-- A selected closed sample with its local lifts, at the prescribed
dyadic levels. The binary index includes the cost of the fixed field. -/
structure Selected (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p]) (D : s.Ring c)
    (B : Disk l.T ℂ_[p]) (W : Set (D.S → ℂ_[p])) (d i : ℕ) where
  admissible : r.Admissible D B W i
  Q : D.Centre b (r.round.index i)
  generic : (Q.ambient : D.S → ℂ_[p]) ∈ W
  T : Tower
  [positive : NeZero T.n]
  longLevel : T.T = 2 ^ r.level i
  shortLevel : T.N = 2 ^ r.level i
  index : T.M = 2 ^ (f.s (r.round.index i) + d)
  ρ : ℝ
  available : r.Available i ρ
  Z : r.Mark E i s.M T
  C : Z.Closed ρ 1
  lifted : Mark.Lifted D C

attribute [instance] Selected.positive

/-- The same sequence admits these choices at every large index.
The disk and the neighborhood precede the generic and closed points. -/
theorem Affine.select [FiniteDimensional f.π.F E] (ha : r.Affine)
    (H : D.Tests) (hH : H.over E) {d : ℕ} (hd : Module.finrank f.π.F E * s.M ≤ 2 ^ d)
    (B : Disk l.T ℂ_[p])
    (hB : Near B.s (l.T.atZero ℂ_[p]) (D.localPoint.comp D.projected) B.r)
    {W : Set (D.S → ℂ_[p])} (hW : W ∈ 𝓝 (D.localPoint : D.S → ℂ_[p])) :
    ∀ᶠ i in atTop, Nonempty (r.Selected E D B W d i) := by
  have hg := r.round.asc.tendsto_atTop.eventually (D.centres b hW)
  filter_upwards [ha.marks E s.pos hd, r.admissible D B hB hW, hg] with i hm h ht
  obtain ⟨hi, hm⟩ := hm
  let T := (r.increase d).tower i hi
  have : NeZero T.n := ⟨T.full.ne'⟩
  obtain ⟨ρ, hρ, ⟨Z⟩⟩ := hm
  obtain ⟨Q, hQ⟩ := ht
  obtain ⟨C, _, ⟨v⟩⟩ := Mark.closed_lift (Z := Z) H hH Q hρ one_ne_zero Set.finite_empty
  exact ⟨⟨h, Q, hQ, T, rfl, rfl, rfl, ρ, hρ, Z, C, v⟩⟩


end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
