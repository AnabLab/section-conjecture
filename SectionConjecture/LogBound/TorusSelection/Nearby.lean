import SectionConjecture.LogBound.TorusSelection.Models

/-!
# Local requirements for the same graph

Sections 12–13. First impose regularity on the disk, then
choose one local field for the whole sequence of divided points.
-/

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts

open AV.Local Vertical.Coefficients RowAssembly

open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division
variable {σ : Type} [Finite σ] {u : σ → l.T.R}
  {Z : Finset l.T.R} {T : Division.Tower l.sectionAtZero u}
  {A : MarkedJets.Preparation T (fun z : Z => z.val)}
  {τ : Type} [Finite τ] {V : TorusCharts.Values l.T τ}
  {F : V.Presentation u}

variable (ha : r.Affine) (g : MarkedSelection.Ground f.π.F p)
  (pair : ThermalSamples.Pair p g.roof)
  (bands : Realization.Bands) (ε : ℝ) (d R₀ t₀ : ℕ) (δ : ℝ)
  (he : A.rate.exponent + A.exponent ≤ C₁) (F : V.Presentation u)

/-- The remaining requirements at the local place. The disk
supports the torus graph and all its entries are in the one
local field on every division level. Further finite conditions
on that field and the multiple are allowed in the stated order. -/
def Nearby : Prop :=
  let _ := g.number
  let _ := g.arch
  ∃ (X : Finset l.T.R) (η : ℝ), 0 < η ∧
    ∀ B : Disk l.T ℂ_[p], X ⊆ B.s → B.r < η → ∀ hv : V.Fits B,
    ∀ W : Patch T (PadicAlgCl p), ∀ hw : Nested W B,
    ∀ᶠ J : Finset (PadicAlgCl p) in atTop, FiniteDimensional ℚ_[p] (field ℚ_[p] J) →
      ∃ N : ℕ, 0 < N ∧ ∃ H ∈ 𝓝 l.zero,
        ∀ s : l.Multiple, N ∣ s.M → s.tuple ∈ H →
        ∀ b₀ : LocalData W (fun z : Z => z.val) J s,
          (∀ n j, TorusCharts.input hv hw b₀ n j ∈ field ℚ_[p] J) →
          OnExtensions ha g.place pair bands ε d R₀ t₀ δ he F hv s

/-- Add the two graph requirements and the original jet patch
to the finite constraints on the disk. Enlarge the local field
before the multiple and the global field after it. -/
theorem requirements (h : Nearby ha g pair bands ε d R₀ t₀ δ he F) :
    Requirements T ha g bands ε d R₀ t₀ δ := by
  classical
  let _ := g.number
  let _ := g.arch
  obtain ⟨X, η, hη, use⟩ := h
  refine ⟨Z, insert V.den (X ∪ A.patch.ball.s),
    min η (min (V.limit ℂ_[p]) A.patch.ball.r),
    lt_min hη (lt_min (V.positive _) A.patch.ball.pos), ?_⟩
  intro B hX hr
  have hx : X ⊆ B.s := fun _ h => hX (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hs : A.patch.ball.s ⊆ B.s := fun _ h =>
    hX (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hr
  obtain ⟨hv, hb⟩ := lt_min_iff.mp h₂
  have hV : V.Fits B := ⟨hX (Finset.mem_insert_self _ _), hv⟩
  intro W hw
  filter_upwards [use B hx h₁ hV W hw,
    TorusCharts.local_field hV hw F (fun z : Z => z.val)] with J hj hu hf
  obtain ⟨N, hn, H, hh, hm⟩ := hj hf
  refine ⟨N, hn, H, hh, fun s hd ht b₀ => ?_⟩
  exact models ha g.place pair bands ε d R₀ t₀ δ he F hs hb.le
    (hm s hd ht b₀ (hu s b₀))

end
end SectionConjecture.LogBound.TorusSelection
