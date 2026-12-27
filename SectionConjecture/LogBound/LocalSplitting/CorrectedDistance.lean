import SectionConjecture.LogBound.LocalSplitting.GeneratorDistance
import SectionConjecture.LogBound.LocalSplitting.GeneratorBound
import SectionConjecture.LogBound.LocalSplitting.CorrectedArc

/-!
# One depth for locating the corrected centre

Trperiod 982–1013. For the inverse chart choose a common depth before
the level. The same time and error bounds used to compare the two
series then place the corrected point near the origin in all the
ordinary generators.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds HodgeBounds MarkedCharts MovingGates Specialize
open Radial Ground
open Real (exp log)
open scoped Classical

section

variable {k R Z L : Type} [Field k] [CommRing R] [Algebra (MvPolynomial Z k) R]
  [Fintype Z] {qa : R →+* qbar}

/-- A uniform test at every place of a given Taylor lift. -/
def Locates (l : Lift k qa (some : Z → Option Z)) (a : L → R) (ε R₀ : ℝ) : Prop :=
  ∃ (r : ℝ) (D : Control l.map a), 0 ≤ r ∧ exp (-r) ≤ ε ∧
    ∀ o : Emb qbar, chartDepth Z (D.slope o) r ≤ R₀

/-- Even if the lifts and ground embeddings are chosen later, one
lower bound suffices for the prescribed separation radius. -/
theorem exists_locating_depth [Algebra.Etale (MvPolynomial Z k) R]
    [CharZero k] [Algebra.IsAlgebraic ℚ k] {T : Type} [Finite T] [Finite L]
    (q : T → R →+* k) (a : L → R) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁ : ℝ, ∀ R₀ ≥ R₁, ∀ (χ : k →+* qbar) (i : T)
      (l : Lift k (χ.comp (q i)) (some : Z → Option Z)), Locates l a ε R₀ := by
  obtain ⟨K, -, hK⟩ := Lift.generator_bound q (some : Z → Option Z) a
  let r := max 0 (-log ε)
  refine ⟨chartDepth Z K r, fun R₀ hR χ i l => ?_⟩
  obtain ⟨D, hD⟩ := hK χ i l
  refine ⟨r, D, le_max_left .., ?_, fun o => (chartDepth_mono Z (hD o) r).trans hR⟩
  exact (Real.exp_le_exp.mpr (neg_le.mp (le_max_right _ _))).trans_eq (Real.exp_log hε)

end

variable {k X I R A J F V H G : Type} [Field k] [CommRing R] [Field F]
    [Algebra (MvPolynomial (X ⊕ I) k) R] [Fintype X] [Fintype I] [Fintype A] [Fintype J]
    {qa qb : R →+* qbar} (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I)))
    (l' : Lift k qb (freeze : X ⊕ I → Option I))
    {E : IntermediateField ℚ qbar} {d : Axes J} (o : Emb qbar) {z : A → completedAt o.base}
    {ψ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes} {b : ℕ}
    (U : Rule ψ v p b) [Fintype H] {a : ℕ} {M L : ℝ}
    (w : V → ℕ) (c : ℕ) (P : Chart ψ V H a M L) (y : H → Small ψ v U.t b)

/-- Apply the extra control to the very same corrected tuple and
the comparison on the entire receiver ring. -/
theorem Corrected.near (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (err : X → A) (n : ℕ) (index : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (θ : completedAt o.base) (x : X → qbar)
    (E' : IntermediateField ℚ qbar) (hL : 0 ≤ L) (ho : o.base = some p)
    {R₀ k₀ ε η : ℝ} {u : G → R} (locate : Locates l u η R₀)
    (h : Corrected p c n R₀ k₀ ε (o.cHom.comp ψ)
      (U.arc w c P y ∘ index) t err eA θ (o.cHom ∘ x) z)
    (he : ∀ a, spec o.cHom z (l.read (Axes.arc U w c P y E eA e t err n index δ hE hd) a) =
      up o.cHom (l'.read (Axes.common E' e δ hd) a)) (j : G) :
    ‖o.cHom (qb (u j)) - o.cHom (qa (u j))‖ ≤ η := by
  obtain ⟨r, D, hr, hη, hD⟩ := locate
  let R' := chartDepth (X ⊕ I) (D.slope o) r
  obtain ⟨ρ, hp, hρ⟩ := NormedField.exists_norm_lt (completedAt o.base)
    (lt_min (Real.exp_pos (-R')) zero_lt_one)
  have hle := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hD o))) zero_le_two
  have hb (i : I) : ‖ρ‖ ^ (e (δ i) : ℕ) ≤ exp (-R') :=
    (pow_le_of_le_one (norm_nonneg ρ) (lt_min_iff.mp hρ).2.le (e (δ i)).ne_zero).trans
      (lt_min_iff.mp hρ).1.le
  have hw := arc_within U w c P y hE eA e t err n index δ hd hL ho (Sum.elim z fun _ => ρ)
    h.small (h.scale.trans hle) (fun i => (h.bound i).trans hle) hb
  exact (Control.near l l' _ _ D o z (fun _ => norm_pos_iff.mp hp) hr hw he j).trans hη

end SectionConjecture.LogBound.LocalSplitting.Receiver
