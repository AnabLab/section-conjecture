import SectionConjecture.LogBound.TateSeeds.Fresh
import SectionConjecture.LogBound.TateSeeds.TateMesh

/-!
# Installing scalar paths on every label set of the plan

Proof-SeedSquare §4 and trchoice §23.1. The route and the depth
are fixed before the choice of actions on the sampled label sets.
The finite family of routes uses one set of offsets, chosen before
the phase, the sampled frequencies and the coefficient field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds VolumeComparison Puiseux
open Transport Adapter MarkedCharts MovingGates
open HodgeBounds.FourierGates BoundaryCosts.Physical

namespace CuspRoute

variable {X : Type} (v : CuspRoute X) {w : Ink v.U.Var}

/-- Reuse the same geometric route and markings on the new label set. -/
def labels {Y : Type} (ρ : v.M.G →* Equiv.Perm Y)
    (s : Fin (v.r.n + 1) → Equiv.Perm Y) : CuspRoute Y where
  S := v.S
  U := v.U
  M := v.M
  ρ := ρ
  r := v.r.withShear s
  fit := ⟨v.fit.clear, v.fit.pitch, v.fit.zero, v.fit.one⟩
  γ := v.γ
  C := v.C

/-- Bound the offsets before choosing the board or the phases.
Larger offsets are allowed to accommodate the remaining wires. -/
theorem install (laws : v.M.frame.Laws) (lit : Lit w v.r v.γ) :
    ∃ o : Extras, ∀ (P : Pool),
      P.e = v.M.e → 10 * (v.C + 1) ≤ P.tax → (∀ a, w.s a ≤ P.w.z a) →
      ∀ (E : Extras), o ≤ E → ∀ (d : ℕ), 1 + v.r.n + 1 + 8 ≤ d →
      ∀ (L : TensorBand) (ρ : ∀ l i, v.M.G →* Equiv.Perm (L.area l i))
        (s : ∀ l i, Fin (v.r.n + 1) → Equiv.Perm (L.area l i)),
      ∃ r : CuspPath.Family P E d L,
        (∀ l i, (r l i).toCuspRoute = v.labels (ρ l i) (s l i)) ∧
        ∀ σ S, P.Aired σ S → MarkedPath.Converges (CuspPath.paths r) σ S := by
  obtain ⟨o, h⟩ := v.fresh laws lit
  refine ⟨o, ?_⟩
  intro P he tax rate E ho d hd L ρ s
  let r : CuspPath.Family P E d L := fun l i =>
    { toCuspRoute := v.labels (ρ l i) (s l i)
      depth := hd
      forth := fun D j => (h P he tax rate (ρ l i) D j.castSucc j.succ).mono ho
      back := fun D j => (h P he tax rate (ρ l i) D j.succ j.castSucc).mono ho }
  refine ⟨r, fun _ _ => rfl, ?_⟩
  intro σ S air θ l i j y
  exact ((v.priced lit he rate j).interior (air.lake θ).wet y).1

end CuspRoute

/-- A convergent marked path automatically converges in the cusp
variable, so that the one-variable signal can use evaluated vertices. -/
theorem CuspPath.converges {P : Pool} {o : Extras} {d : ℕ} {L : TensorBand}
    {r : CuspPath.Family P o d L} {σ : qbar →+* ℂ} {S : Bool → ℝ}
    (h : MarkedPath.Converges (CuspPath.paths r) σ S)
    (θ : Spin) (l : ℕ → ℕ) (i : ℕ) (j : Fin ((r l i).r.n + 1)) (f : (r l i).M.F.A) :
    Absolute σ (P.tint S θ ∘ cuspSlot) ((r l i).fibre j f) :=
  (absolute_rename ..).mp (h θ l i j f)


/-- A single finite supply works on all wires of a scalar plan.
The bounds are chosen even before the pool. In particular the
offsets do not depend on which label action is sampled at each page. -/
theorem install_cusps {Z : Type} [Finite Z] (v : Z → CuspRoute Unit)
    (laws : ∀ z, (v z).M.frame.Laws) {w : ∀ z, Ink (v z).U.Var}
    (lit : ∀ z, Lit (w z) (v z).r (v z).γ) :
    ∃ o : Extras, ∀ (P : Pool),
      (∀ z, P.e = (v z).M.e) → (∀ z, 10 * ((v z).C + 1) ≤ P.tax) →
      (∀ z a, (w z).s a ≤ P.w.z a) →
      ∀ (E : Extras), o ≤ E → ∀ (d : ℕ), (∀ z, 1 + (v z).r.n + 1 + 8 ≤ d) →
      ∀ (L : Z → TensorBand) (ρ : ∀ z l i, (v z).M.G →* Equiv.Perm ((L z).area l i))
        (s : ∀ z l i, Fin ((v z).r.n + 1) → Equiv.Perm ((L z).area l i)),
      ∃ r : ∀ z, CuspPath.Family P E d (L z),
        (∀ z l i, (r z l i).toCuspRoute = (v z).labels (ρ z l i) (s z l i)) ∧
        ∀ σ S, P.Aired σ S → ∀ z, MarkedPath.Converges (CuspPath.paths (r z)) σ S := by
  choose offsets h using fun z => (v z).install (laws z) (lit z)
  have : IsDirectedOrder Extras := ⟨by
    intro i j
    obtain ⟨a,h,h'⟩ := exists_ge_ge i.1 j.1
    obtain ⟨b,r,r'⟩ := exists_ge_ge i.2.1 j.2.1
    obtain ⟨c,t,t'⟩ := exists_ge_ge i.2.2 j.2.2
    exact ⟨(a,b,c),⟨h,r,t⟩,h',r',t'⟩⟩
  obtain ⟨o, ho⟩ := (Set.finite_range offsets).bddAbove
  refine ⟨o, ?_⟩
  intro P he tax rate E hE d hd L ρ s
  choose r hr conv using fun z => h z P (he z) (tax z) (rate z)
    E ((ho (Set.mem_range_self z)).trans hE) d (hd z) (L z) (ρ z) (s z)
  exact ⟨r, hr, fun σ S air z => conv z σ S air⟩

end
end SectionConjecture.LogBound.SeedEstimates
