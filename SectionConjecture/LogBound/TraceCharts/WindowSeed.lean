import SectionConjecture.LogBound.TraceCharts.IssuedObservation
import SectionConjecture.LogBound.FullRows.UniformDepth

/-!
# The cusp budget of the issued seed

The route fixes the slope formula before the marked chart. The finite markings
and the multiplicity fix both offsets before the choice of shear, degree, or
coefficient field. The budget applies to the actual seed attached to a letter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Filter
open MarkedCharts MovingGates TateSeeds FullRows OperandSheets
open scoped Classical

local notation "SeedWage" => CompositeHeights.Wage

section

variable {S : Bottom}

/-- The two offsets and the depth needed on the cusp for a finite family of
markings. Specialize `v` to the seed of the issued letter. The last equality
retains its own labels, action, order of steps and shear at every vertex. -/
theorem seed_cusp_uniform [DecidableEq S.A] (U : Coords S) (r : Route S Unit) :
    ∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ M : MarkedChart S, r.Fit M →
      ∃ w : Ink Unit,
        (∀ v, w.s v = K * (start T M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + CompositeHeights.arcSlope r.arc v)) ∧
        (∀ v j, w.h v j = w.s v) ∧
        ∀ {ι : Type} [Finite ι] (γ : ι → r.Markings M U) (s₁ : ℕ),
          ∃ (hγ : ∀ t i y, (γ t i).1 y ∈ (fibre U).Rooted) (f₁ : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ {o d : ℕ} (Hs : HSlots o d) (jc : Unit ↪ Hs.L),
            jc () = Hs.jc → Hs.e Hs.jc = M.e →
            (∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ Hs.S Hs.jc) →
            (∀ t i y j, ((γ t i).1 y).coeff j ∈ Set.range Hs.ι) →
            ∃ wage : SeedWage Hs.K, ∀ {L : Type} [Fintype L] [DecidableEq L]
              (ρ : M.G → Equiv.Perm L) (shear : Fin (r.n + 1) → Equiv.Perm L) (degree : ℕ)
              (t : ι) (v : MovingLeaf.Seed M U),
              v = { LS := L, ρ := ρ, D := degree, m := s₁ * degree,
                    r := r.withShear shear, γ := γ t, rooted := hγ t } →
              let p₀ := paid wage (Hs.e ∘ jc) () (2 * (30 * r.n * ((s₁ + 1) * degree)) + f₁)
              Stored Hs.ι p₀ v.series ∧
              (∀ (τ : qbar →+* ℂ) j, p₀.h none (τ.comp Hs.ι) j ≤ Hs.S (jc j)) ∧
              ∀ τ : qbar →+* ℂ, wage.b none (τ.comp Hs.ι) ≤ B₀ := by
  obtain ⟨K, T, hK, charts⟩ := stored_seed_uniform_depth U r
  refine ⟨K, T, hK, fun M fit => ?_⟩
  obtain ⟨w, hs, hh, marks⟩ := charts M fit
  refine ⟨w, hs, hh, fun {ι} _ γ s₁ => ?_⟩
  obtain ⟨hγ, f, b, nn, sm, _, atSeed⟩ := marks γ s₁
  refine ⟨hγ, f.1, b none, nn none, fun {o d} Hs jc hj he hd hc => ?_⟩
  have ee : Hs.e ∘ jc = fun _ => M.e := by
    funext t
    cases t
    exact (congrArg Hs.e hj).trans he
  refine ⟨mint w Hs.ι b nn sm, fun {L} _ _ ρ shear degree t v hv => ?_⟩
  subst v
  intro p₀
  have ht := atSeed ρ (fun _ => shear) degree Hs.ι hc t
  refine ⟨?_, fun τ j => ?_, ht.2.2⟩
  · unfold p₀
    rw [ee]
    exact ht.1
  · cases j
    rw [hj]
    exact (ht.2.1 τ ()).trans (hd τ)

end

open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

namespace WindowLetter

variable {R paths frames levels} {b₀ N₀ d₀ : ℕ} {h₀ : 1 ≤ b₀} {Port : Type}
  (a₀ : R.WindowLetter paths frames levels h₀ N₀ d₀ Port)

local notation "lev" => BlockFrames.level (frames a₀.atom.i) b₀
local notation "S₀" => R.M.D.bottom R.M.line R.M.cusp lev
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp lev
local notation "M₀" => R.marked (frames a₀.atom.i) h₀ a₀.atom.hi a₀.atom.v

omit [DecidableEq Λ₀] in
/-- The cusp order test in `GridCover` is the root order of the chart
at the actual reference centre of this letter. -/
theorem cusp_order {o d : ℕ} (Hs : HSlots o d)
    (hκ : (Hs.e Hs.jc).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels a₀.atom.i)))) :
    Hs.e Hs.jc = (M₀).e :=
  Subtype.ext hκ

omit [DecidableEq Λ₀] in
set_option maxHeartbeats 400000 in
/-- Pointwise version for an attached seed. Only the shear is removed to invoke
the uniform estimate. The original shear and action are used at the original
markings in the conclusion. -/
theorem cusp_wage (fit : a₀.seed.r.Fit M₀) :
    ∃ (K₀ : ℝ) (T₀ : Finset (S₀).A) (w : Ink Unit), 1 ≤ K₀ ∧
      (∀ v, w.s v = K₀ * (start T₀ (M₀).q v +
        ∑ i, chord (S₀).C (a₀.seed.r.centre i) (M₀).q v +
        fee v ((Nat.card (M₀).G : qbar)⁻¹) + wild v.base (M₀).e +
        CompositeHeights.arcSlope a₀.seed.r.arc v)) ∧
      ∀ s₁ : ℕ, ∃ (f₁ : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
      ∀ {o d : ℕ} (Hs : HSlots o d) (jc : Unit ↪ Hs.L),
        jc () = Hs.jc →
        (Hs.e Hs.jc).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels a₀.atom.i))) →
        (∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ Hs.S Hs.jc) →
        (∀ i y j, ((a₀.seed.γ i).1 y).coeff j ∈ Set.range Hs.ι) →
        ∃ wage : SeedWage Hs.K, ∀ degree : ℕ,
          a₀.seed.D = degree → a₀.seed.m = s₁ * degree →
          let p₀ := paid wage (Hs.e ∘ jc) ()
            (2 * (30 * a₀.seed.r.n * ((s₁ + 1) * degree)) + f₁)
          Stored Hs.ι p₀ a₀.seed.series ∧
          (∀ (τ : qbar →+* ℂ) j, p₀.h none (τ.comp Hs.ι) j ≤ Hs.S (jc j)) ∧
          ∀ τ : qbar →+* ℂ, wage.b none (τ.comp Hs.ι) ≤ B₀ := by
  let r := a₀.seed.r.withShear (fun _ => Equiv.refl Unit)
  have fr : r.Fit M₀ := ⟨fit.clear, fit.pitch, fit.zero, fit.one⟩
  obtain ⟨K₀, T₀, hK, charts⟩ := seed_cusp_uniform U₀ r
  obtain ⟨w, hs, _, marks⟩ := charts M₀ fr
  refine ⟨K₀, T₀, w, hK, hs, fun s₁ => ?_⟩
  obtain ⟨_, f₁, B₀, nn, atCusp⟩ := marks (fun _ : Unit => a₀.seed.γ) s₁
  refine ⟨f₁, B₀, nn, fun {o d} Hs jc hj hκ hd hc => ?_⟩
  obtain ⟨wage, hw⟩ := atCusp Hs jc hj (a₀.cusp_order Hs hκ) hd (fun _ => hc)
  refine ⟨wage, fun degree hD hm => ?_⟩
  subst degree
  refine hw a₀.seed.ρ a₀.seed.r.shear a₀.seed.D () a₀.seed ?_
  rw [← hm]
  rfl

end WindowLetter
end BlockModel
end SectionConjecture.LogBound.TraceCharts
