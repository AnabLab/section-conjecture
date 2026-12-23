import OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm.LiftedSum
import OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm.Attainment
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.Selection
import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.ChangeOfSites

/-!
# Laurent expansions for the common generic phase

Section 23.4, proof of [S] Proposition `prop:comparison-volume`,
lines 6640–6797. Work with the entire row including the column scalars.
-/

namespace SectionConjecture.LogBound.Matched

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice PeriodBounds Tensor
open VolumeComparison VolumeComparison.GaussNorm VolumeComparison.PriceSelection
open VolumeComparison.Puiseux PadicSchanuel.LocalWeights
open Filter Topology MeasureTheory

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup]
  {I J : Type} [Fintype J] {u : Ultrafilter I} {seq : I → J → ℂ_[p]}
  {D : LocalUltralimit p u} {phase : J → SpreadDescent}

variable {M : PortLayout} {Y : Finset ℝ} {Q C K : Type} [Field K]
  [Fintype Q] [Fintype C] [Nonempty C] (T : Test M Y Q C J K)

/-- The first assertion of the generic phase theorem of [S], lines
6640–6660. The slot numbering need only be injective. -/
theorem ringlet (g : Fountain p) (slot : J → ℕ) (hs : Function.Injective slot) :
    Ringlet (fun b j => g.seq (slot j) (g.slot (slot j) b)) g.deluge
      ((WithAbs.equiv _).symm ∘ g.phase ∘ slot) where
  unit _ _ := g.unit _ _
  mark := priceSelection_holds g slot hs
  rel j := by simp only [Function.comp_apply, RingEquiv.apply_symm_apply]; exact g.carries _

omit [Fintype Q] [HasFullValueGroup] in
/-- The scalar belonging to a synchronized column can be read
at any flag level, including on columns where the entry is zero. -/
theorem entry (y : Y) {f : ValuationType} (z : Port J K f) (w : C → ℂ)
    (a : (Q × M.port) × (bands M Y C).port) :
    vec (T.run z w) a =
      w (a.2.1 y) * z.evalM (stitch M Y T.block) a.1 a.2 := by
  obtain ⟨i,c,j⟩ := a
  unfold vec Test.run
  by_cases hc : ∃ v, c = fun _ => v
  · obtain ⟨v,rfl⟩ := hc
    simp [stitch_sync _ _ _ T.nonempty, Port.evalM_apply]
  push Not at hc
  simp [stitch_off _ _ _ i (c,j) hc, Port.evalM_apply]

/-- Winding by a natural number acts on all Laurent indices,
also for variables held fixed (zero winding). -/
def indices (wind : J → ℕ) (n : J → ℤ) (j : J) : ℤ := (wind j : ℤ) * n j

omit [HasFullValueGroup] in
/-- Expand after absorbing the column weights and radii into the
coefficients. The same identity holds with totalized sums. -/
theorem torus (wind : J → ℕ) (σ : K →+* ℂ_[p]) (w : ℂ_[p])
    (x z : J → ℂ_[p]) (F : Puiseux J K) :
    w * eval σ (fun j => x j * z j ^ wind j) F =
      ∑' n, w * term σ x F n * mon z (indices wind n) := by
  simp [eval, term, mon, mul_zpow, Finset.prod_mul_distrib,
    indices, zpow_mul, mul_assoc, tsum_mul_left]

/-- Expansion at the same tuple in the lifted field. -/
theorem lifted (D : LocalUltralimit p u) (phase : J → SpreadDescent)
    (wind : J → ℕ) (σ : K →+* ℂ_[p]) (w : ℂ_[p]) (x : J → ℂ_[p]) (F : Puiseux J K) :
    D.ι w * (WithAbs.equiv _) (eval ((glaze D.lift).comp σ) (scaled wind x D phase) F) =
      (WithAbs.equiv _) (∑' n, glaze D.lift (w * term σ x F n) * mon phase (indices wind n)) := by
  simp [eval, term, mon, scaled, indices, mul_zpow, Finset.prod_mul_distrib,
    zpow_mul, mul_assoc, tsum_mul_left]
  exact Or.inl rfl

/-- One sequence controls all price functions on a stitched matrix.
Both the coordinate identities and the suprema use the original
ultrafilter, before any choice of row or weights. -/
theorem attained (h : Ringlet seq D phase) [Nonempty Q]
    (wind : J → ℕ) (y : Y) (σ : K →+* ℂ_[p]) (w : C → ℂ_[p]) (x : J → ℂ_[p]) :
    let g z := panel T y σ w (fun j => x j * z j ^ wind j)
    let r := vec (T.run (.frozen .full D.lift σ (scaled wind x D phase)) (D.ι ∘ w))
    (∀ a, D.R (r a) (fun i => g (seq i) a)) ∧
    ∀ (L : Layout Plane _) {t : ℝ} (P : NonarchimedeanPrice ℂ_[p] t),
      Hit u {z | ∀ j, ‖z j‖ = 1} seq (fun z => P.ρ L (g z)) ((D.lift.up P).ρ L r) := by
  intro g r
  let c := fun (n : J → ℤ) (a : (Q × M.port) × (bands M Y C).port) =>
    w (a.2.1 y) * term σ x (vec (stitch M Y T.block) a) n
  have lo : g = GaussNorm.run c (indices wind) := by
    funext z a
    exact torus wind σ _ x z _
  have hi : r = GaussNorm.lift c (indices wind) D phase := by
    funext a
    unfold r
    rw [entry T y]
    exact lifted D phase wind σ _ x _
  rw [lo, hi]
  exact ⟨(flow h c (indices wind)).1, fun L _ P => (flow h c (indices wind)).2 P L⟩


end
end SectionConjecture.LogBound.Matched
