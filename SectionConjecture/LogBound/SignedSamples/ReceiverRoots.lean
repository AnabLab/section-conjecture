import SectionConjecture.LogBound.SignedSamples.PadPrices
import SectionConjecture.LogBound.SignedSamples.InsideLead

/-!
# The arc coordinates at the common receiver

Sections 23.4–5, trchoice 166–224, 274–282, addendum Prop. 44 and
Proof-InternalSpecialization §§6–8. Match the shared coordinates with
the actual rounded test. The time and correction roots are chosen once,
before the units. Wind only the shared coordinates. The winding and the
phase slot of each come from the same common axis.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison VolumeComparison.Puiseux
open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open PriceRows RowMean Scales Volume PriceBounds FullRows RowLaws

attribute [local instance] primes_fact Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {k a s G count : ℝ} {hk : 2 ≤ k} {b j h o : ℕ} {q : ℝ}
  {v : MarkedRows hk b j h q o} {B : Band} {p : Nat.Primes}

open CostedLists VolumeComparison.PriceSelection
open scoped Classical

namespace LeadGates

variable {Q : Finset ℚ} {C : ℝ} {τ : qbar →+* ℂ_[p.val]}
  (g : v.LeadGates B s G count p Q C τ)

/-- Axes varying with the receiver unit. This type can be empty. -/
abbrev Shared := {l : v.L // l ≠ g.time ∧ l ∉ g.errors}

variable {N m : ℕ} {common : Suite hk b j} {c : Parameters} [HasFullValueGroup]
  {pool : Fountain p.val} {u : c.Λ}

/-- A root of a prescribed order may be rotated by a root of unity of that
order. In particular the identity rotation keeps the actual common root. -/
theorem receiver_roots [NeZero N] (f : FrostTest c common pool u)
    (hw : c.weight u = k ^ a) (hW : f.W = roundDepth p.val common.S (c.weight u) k)
    (i : g.Shared → common.J) (he : ∀ l, common.e (i l) = v.e l)
    (hS : ∀ l, common.S (i l) = v.S l) (slot₀ : common.J → Fin N)
    (ζ : g.Shared → ℂ_[p.val]) (hζ : ∀ l, ζ l ^ (v.e l : ℕ) = 1)
    (hd : m ∣ (v.e g.time : ℕ)) {θ t : ℂ_[p.val]} (ht : t ^ m = θ)
    (corr : v.L → ℂ_[p.val]) :
    ∃ (x : v.L → ℂ_[p.val]) (wind : v.L → ℕ) (slot : v.L → Fin N),
      g.Roots a θ corr x ∧ ∀ z : UnitGrid.Torus p.val N,
        let y := fun l => x l * ReceiverRows.restrict slot z l ^ wind l
        g.Roots a θ corr y ∧
        (∀ n : ℕ, n ∣ m → y g.time ^ ((v.e g.time : ℕ) / n) = t ^ (m / n)) ∧
        (∀ l ∈ g.errors, y l = x l) ∧
        ∀ l : g.Shared, y l =
          ζ l * (f.x (i l) * ReceiverRows.restrict slot₀ z (i l) ^ (f.wind (i l) : ℕ)) := by
  let init (l : v.L) :=
    if h : l ≠ g.time ∧ l ∉ g.errors then ζ ⟨l, h⟩ * f.x (i ⟨l, h⟩) else 0
  have hi (l : g.Shared) : init l = ζ l * f.x (i l) := by simp [init, l.property]
  have hr (l : v.L) (hl : l ≠ g.time) (hl' : l ∉ g.errors) :
      ‖init l‖ = rad v.e (roundDepth p.val v.S (k ^ a) k) l := by
    let r : g.Shared := ⟨l, hl, hl'⟩
    have hnorm : ‖ζ r‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (v.e l).ne_zero).mp
      rw [← norm_pow, hζ r, norm_one, one_pow]
    rw [hi r, norm_mul, hnorm, one_mul, f.exactRad, hW, hw]
    simp only [rad, roundDepth, he r, hS r, r]
  obtain ⟨x, hx, hm, hs⟩ := g.with_markings hd ht corr init hr
  let wind (l : v.L) : ℕ :=
    if h : l ≠ g.time ∧ l ∉ g.errors then (f.wind (i ⟨l, h⟩) : ℕ) else 0
  let slot (l : v.L) : Fin N :=
    if h : l ≠ g.time ∧ l ∉ g.errors then slot₀ (i ⟨l, h⟩) else 0
  refine ⟨x, wind, slot, hx, fun z => ?_⟩
  have hyt : x g.time * ReceiverRows.restrict slot z g.time ^ wind g.time = x g.time := by
    simp [wind]
  have hye (l : v.L) (hl : l ∈ g.errors) :
      x l * ReceiverRows.restrict slot z l ^ wind l = x l := by simp [wind, hl]
  refine ⟨⟨by rw [hyt, hx.time], fun l hl => by rw [hye l hl, hx.error l hl],
    fun l h h' => (norm_swirl x wind slot z l).trans (hx.shared l h h')⟩,
    fun n hn => by simp only [hyt, hm n hn], hye, fun l => ?_⟩
  change x l * ReceiverRows.restrict slot z l ^ wind l = _
  rw [hs l l.property.1 l.property.2, hi l, mul_assoc]
  simp [ReceiverRows.restrict, wind, slot, l.property]

omit [HasFullValueGroup]
/-- Given the pointwise budget at the request embedding, the actual time
and corrections suffice for absolute convergence at every receiver unit.
All six families of convergence assumptions of `FullRows.compiled_positiveAt`
use these same coordinates, including the two last gates. -/
theorem absolute_at_roots {env : Envelope} {δ Z : ℝ}
    (hr : env.Ready B k δ) (ha : B.admits a s) (hz : Size k s env.F env.C env.degree count Z G)
    (hc : Cheap p Q C k b) {θ : ℂ_[p.val]} (hθ : θ ≠ 0)
    (hlo : v.S g.time / k ^ a ≤ -Real.log ‖θ‖)
    (hhi : -Real.log ‖θ‖ ≤ v.S g.time / k ^ a + G)
    {corr x : v.L → ℂ_[p.val]} (he : ∀ l ∈ g.errors, ‖corr l‖ ≤ Real.exp (-(v.S l / k ^ a)))
    (hx : g.Roots a θ corr x) (wind : v.L → ℕ) (slot : v.L → Fin N) (z : UnitGrid.Torus p.val N)
    (i : Fin h) :
    let r := (v.rows i).mark true q
    let y := fun l => x l * ReceiverRows.restrict slot z l ^ wind l
    let ok := fun A : (Block r.M v.L v.K)ˣ =>
      AbsoluteM (τ.comp v.ι) y A.val ∧ AbsoluteM (τ.comp v.ι) y A.inv
    (∀ l, ok (r.gate l)) ∧ ok r.L₁ ∧ ok r.L₂ := by
  have hp : 0 < k ^ a := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hk) _
  obtain ⟨d, hd, ht⟩ := time_excess hp hθ hlo hhi
  rw [div_mul_cancel₀ _ hp.ne'] at ht
  have hin := g.inside hr ha hz hc hd hx ht he
  have hgate := v.bounded true i
  let P := g.price hr ha hz hc d hd
  exact ⟨fun l => P.absolute_inside hin wind slot z (hgate.gate l),
    P.absolute_inside hin wind slot z hgate.L₁, P.absolute_inside hin wind slot z hgate.L₂⟩

/-- Deep errors in the designated entries pay for the correction disks of
depth at most `C₀ k`, uniformly in their root orders. For fixed `C₀` and
positive `ε`, the condition `C₀ ≤ k ^ ε` holds eventually. -/
theorem deep_corrections {C₀ ε : ℝ} (hC : C₀ ≤ k ^ ε) (ha : 0 ≤ a)
    (hS : ∀ l ∈ g.errors, v.S l ≤ C₀ * k)
    (actual trunc : v.L → ℂ_[p.val])
    (hd : ∀ l ∈ g.errors, ‖actual l - trunc l‖ ≤ Real.exp (-(k ^ (1 + ε)))) :
    ∀ l ∈ g.errors, ‖actual l - trunc l‖ ≤ Real.exp (-(v.S l / k ^ a)) := by
  have hk₁ : 1 ≤ k := by linarith
  have hk₀ := zero_lt_one.trans_le hk₁
  intro l hl
  apply (hd l hl).trans
  rw [Real.exp_le_exp, neg_le_neg_iff, Real.rpow_add hk₀, Real.rpow_one, mul_comm k]
  have hpos := (v.bounded true ⟨0, v.pos⟩).depth l
  exact (div_le_self hpos.le (Real.one_le_rpow hk₁ ha)).trans
    ((hS l hl).trans (mul_le_mul_of_nonneg_right hC hk₀.le))

end LeadGates
end
end SectionConjecture.LogBound.SignedSamples.MarkedRows
