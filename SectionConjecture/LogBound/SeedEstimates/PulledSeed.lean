import SectionConjecture.LogBound.SeedEstimates.NamedSeed
import SectionConjecture.LogBound.GeneratingLine.TupleModel

/-!
# Compare the generator on the joint translated line

Trmark 155–220. The pass to the original ordered line must keep
both its base and its parameter. The same tuple formula then
realizes the two systems of paths on the new hall. One named
frame serves every tag and every level of this code.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open GeneratingLine MarkedCharts HallFrames Polynomial

local instance pulledSeedDigit : Digit := ⟨2, Nat.prime_two⟩

variable {J J' : Hall} {C : Cage J} {C' : Cage J'} {O : VariationTuple}
    {F : Type} [Field F] [Algebra F ℂ] {c : TupleIndex O → F}
    {Q : Formula c (tupleJet O F)} {b : TupleIndex O → J.A}
    {f : ∀ j, Pass C.W (O.U j)} (L : TupleLine C Q b f)
    (g : Hom J' J) (cage : C' = C.pull g) (r : Pass C'.W C.W)
    (base : C.baseHom.comp r.toHom = g.comp C'.baseHom)
    (par : r.ψ C.w = C'.w)

include L cage base par in
/-- The same equation and the same coordinates, read along the marked pass. -/
theorem TupleLine.on_pass :
    TupleLine C' Q (g.ψ ∘ b) (fun j => (f j).comp r) where
  centre := L.centre
  aux := by
    rw [cage]
    change g.ψ C.aux = 1
    rw [L.aux, map_one]
  coords s j := by
    have hh : C.baseHom.pt (r.pt s) = g.pt (C'.baseHom.pt s) :=
      congrArg (fun h => Hom.pt h s) base
    have hw : r.pt s C.w = s C'.w := by rw [Hom.pt_apply, par]
    change (O.B j).open.coord ((f j).pt (r.pt s)) = _
    rw [L.coords, hh, hw]
    rfl
  den s := by
    have hw : r.pt s C.w = s C'.w := by rw [Hom.pt_apply, par]
    rw [← hw]
    exact L.den (r.pt s)

variable {I : Type} [Fintype I] [DecidableEq I] {V : TensorPresentation O I}
    {d N : ℕ} (p : ColumnLoops V d) (q : ColumnLoops V.dual d)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J'.Pt}
    (a : Placement C' P (fun t => (π t).toRingHom))

include L cage base par in
/-- With the original two systems of loops and the original compact
test at the anchor, use exactly the full torsors of the joint ledger. -/
theorem TupleLine.named_on_pass [Nonempty I] {δ : ℝ} {K : Set (TupleIndex O → ℂ)}
    (clear : ∀ j, ClearLoops (O.B j) (fun i => Sum.elim p.path q.path i j) δ)
    (shadow : Shadows Q K (tupleLoops L.centre (Sum.elim p.path q.path)) δ)
    (x : J'.Pt) (hx : (g.pt x ∘ b) ∈ K)
    (inside : ∀ w : ℂ, w ≠ 0 → aeval w Q.D ≠ 0 →
      (∀ j, Q.atPoint (g.pt x ∘ b) w ∘ Sigma.mk j ∈ (O.B j).open.good) →
      ∀ i ∈ C.holes, w ≠ g.pt x i)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : d ≤ N) (bright : V.CenteredVariation d)
    (cusp : C'.cusp) (large : C'.large) :
    ∃ G : NamedFrame V (fun j => (f j).comp r) a N p.M.det.natAbs
        (N.factorial * (N + 1) ^ N),
      ∀ (cov : IsCoveringMap π) {Tag : Type} (W : Tag → Set T),
        (⟨(G.cover cov W).C.W, (G.cover cov W).toSeedFrames⟩ : Σ J, SeedFrames J) =
          ⟨C'.W, (SeedFrames.ofIntegral (composite_integral V f)).pull r⟩ := by
  have moved := L.on_pass g cage r base par
  obtain ⟨hl, hr⟩ := moved.both_loops a p q clear shadow x hx (by
    intro w h₁ h₂ h₃ i hi
    rw [cage] at hi
    obtain ⟨j, hj, rfl⟩ := (C.mem_map_iff (f := g.ψ)).mp hi
    exact inside w h₁ h₂ h₃ j hj)
  exact moved.named_over a p q f r rfl hl hr anti cost bright cusp large

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
