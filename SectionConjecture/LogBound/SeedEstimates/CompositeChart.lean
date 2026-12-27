import SectionConjecture.LogBound.SeedEstimates.PairedPlays
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Products
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# A single chart on the entire tensor presentation

Trmark 155–174. Pull the tuple back along one marked family of lines,
retaining every occurrence of every projection. The invariant sections
are read in the integral lattice of the composite presentation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix Filter
open SectionConjecture.LogBound.LegendreBlock
open scoped Topology

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]
    (V : TensorPresentation O I) {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    (B : MarkedBlock P I) (y : P.Y → O.Mark)

/-- The whole variation uses one pairing and one filtration at each mark. -/
def compositeChart : ArchChart B where
  B _ := V.B
  F x := V.F (y x)

/-- A weight-zero invariant column remains in filtration step zero under
the integral change from the centre to any mark over it. -/
theorem invariant_shift_mem {v : I → ℤ} (hv : V.InvariantVector v)
    {z : O.Mark} (e : O.Same O.cp z) :
    (fun j => ((V.shift e).val.mulVec v j : ℂ)) ∈ V.F z 0 := by
  have hs : (fun i => (v i : ℂ)) ∈ V.F O.cp 0 := by
    obtain ⟨q, g, u, fr, hu, zero, _⟩ := hv.clef
    rw [hu, ← fr.push]
    exact ⟨u, fun i hi => zero i hi.ne, rfl⟩
  rw [V.flag e]
  exact ⟨_, hs, (funext ((Int.castRingHom ℂ).map_mulVec (V.shift e).val v)).symm⟩

/-- The same shift from the centre supplies the generator and dual
generator tests. In the dual, step zero annihilates step one. -/
theorem compositeChart_tones (δ : ∀ x ∈ P.landing, O.Same O.cp (y x))
    (v : B.gen.Name → I → ℤ) (w : B.dual.Name → I → ℤ)
    (hv : ∀ i, V.InvariantVector (v i)) (hw : ∀ i, V.dual.InvariantVector (w i))
    (gen : ∀ i x (hx : x ∈ P.landing), B.gen.note i x = (V.shift (δ x hx)).val *ᵥ v i)
    (dual : ∀ i x (hx : x ∈ P.landing), B.dual.note i x = (V.dual.shift (δ x hx)).val *ᵥ w i)
    (x : P.Y) (hx : x ∈ P.landing) (hot : Bool) (i : (B.bell hot).Name) :
    Tone hot (V.F (y x)) (fun j => ((B.bell hot).note i x j : ℂ)) := by
  cases hot
  · change (fun j => (B.gen.note i x j : ℂ)) ∈ V.F (y x) 0
    rw [gen i x hx]
    exact invariant_shift_mem V (hv i) (δ x hx)
  · change ∀ z ∈ V.F (y x) 1, (fun j => (B.dual.note i x j : ℂ)) ⬝ᵥ z = 0
    rw [dual i x hx]
    exact mem_dotPerp.mp (invariant_shift_mem V.dual (hw i) (δ x hx))

/-- Horizontality is checked on each fibre, with no regularity required
in the transverse parameter beyond continuity. -/
theorem compositeChart_plays
    (e : ∀ x z, P.co x = P.co z → O.Same (y x) (y z))
    (move : ∀ x z h, B.change x z h = V.shift (e x z h))
    (hy : Continuous y)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F (y x)))
    (hol : ∀ (u : ℂ → P.Y) (z : ℂ), (∀ᶠ w in 𝓝 z, P.base (u w) = P.base (u z)) →
      AnalyticAt ℂ (P.z ∘ u) z → ∀ j a, AnalyticAt ℂ (fun w => O.loc (y (u w)) j a) z)
    (tones : ∀ x ∈ P.landing, ∀ hot (i : (B.bell hot).Name),
      Tone hot (V.F (y x)) (fun j => ((B.bell hot).note i x j : ℂ)))
    {N : ℕ} (hN : V.B.L ≤ N) : (compositeChart V B y).Plays N where
  antipodal := anti
  fits x := by
    have h := (anti x).1
    exact FlagInterpolation.Fits.mono ⟨h.anti, h.top, h.bot⟩ hN
  pair_local := IsLocallyConstant.const _
  pair_change x z h := by
    rw [MarkedBlock.turn, move]
    exact V.isom (e x z h)
  change x z h := by
    rw [MarkedBlock.turn, move]
    exact V.flag (e x z h)
  horizontal u z hc hb ha :=
    V.horizontal (y ∘ u) z (hy.continuousAt.comp hc) (hol u z hb ha)
  tones := tones

variable {H : Hall} (a : Marking P H) (pass : ∀ j, Pass H (O.U j))

/-- Marks from one line, with all projections in their original order. -/
def compositeMark (O : VariationTuple) (a : Marking P H) (pass : ∀ j, Pass H (O.U j))
    (x : P.Y) : O.Mark :=
  fun j => (pass j).lift (a.mark x)

/-- Equal locations in the line give equal locations for every occurrence. -/
theorem compositeMark_same (x z : P.Y) (h : P.co x = P.co z) :
    O.Same (compositeMark O a pass x) (compositeMark O a pass z) := by
  have eq : H.loc (a.mark x) = H.loc (a.mark z) := by
    rw [a.agrees, a.agrees, show P.loc x = P.loc z from Subtype.ext h]
  intro j
  exact congrArg (fun t : (O.U j).Pt => t.toRingHom) ((pass j).overlaps eq)

/-- Analyticity on the ordered line in the coordinates of one occurrence
implies analyticity for all regular functions of that occurrence. -/
theorem compositeMark_analytic
    (hf : ∀ j, GeneratingLine.Diagonal.OnFibres (B := O.B j) a (pass j))
    (u : ℂ → P.Y) (z : ℂ)
    (hb : ∀ᶠ w in 𝓝 z, P.base (u w) = P.base (u z)) (ha : AnalyticAt ℂ (P.z ∘ u) z)
    (j : O.J) (b : (O.U j).A) :
    AnalyticAt ℂ (fun w => O.loc (compositeMark O a pass (u w)) j b) z := by
  apply (O.B j).open.analyticAt
    (f := fun w => (O.U j).loc ((pass j).lift (a.mark (u w)))) _ b
  obtain ⟨r, hr⟩ := hf j (P.base (u z))
  intro i
  have h : AnalyticAt ℂ (fun w => r w i) ((P.z ∘ u) z) := (hr (P.loc (u z)) rfl).2 i
  refine (h.comp ha).congr ?_
  filter_upwards [hb] with w hw
  rw [(pass j).loc_lift, a.agrees, (hr _ hw).1]
  rfl

/-- One marked block of the composite rank suffices, even when several
occurrences of the tuple use the same pass. -/
theorem compositeMark_plays
    (move : ∀ x z h, B.change x z h = V.shift (compositeMark_same a pass x z h))
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F (compositeMark O a pass x)))
    (hf : ∀ j, GeneratingLine.Diagonal.OnFibres (B := O.B j) a (pass j))
    (tones : ∀ x ∈ P.landing, ∀ hot (i : (B.bell hot).Name),
      Tone hot (V.F (compositeMark O a pass x)) (fun j => ((B.bell hot).note i x j : ℂ)))
    {N : ℕ} (hN : V.B.L ≤ N) :
    (compositeChart V B (compositeMark O a pass)).Plays N :=
  compositeChart_plays V B _ (compositeMark_same a pass) move
    (continuous_pi fun j => (pass j).lift.continuous.comp a.mark.continuous)
    anti (compositeMark_analytic a pass hf) tones hN

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
