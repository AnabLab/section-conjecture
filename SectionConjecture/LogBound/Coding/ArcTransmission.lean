import SectionConjecture.LogBound.Coding.ScalarArc
import SectionConjecture.LogBound.Coding.PrescribedTape

/-!
# Transmit the evaluations on the selected arc

Trperiod 878–935 and pocode 148–193. At each equation position use
the same polynomial in the shared table and in the numerator of
the second correction, via the fixed embedding of the ground field.
-/

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} (ι : F →+* K) (τ : F →+* qbar)
  (q : Pair V p θ R) (b : Polynomials V q.β R)
  (T W : FI) (d : ℕ) (hR : 1 < R) (sel v : Fin h → V.α) (anchor : Fin h)
  (a : ℕ) (B : Band) (m : ℕ)

open scoped Classical

/-- Jet condition on the actual equation at every place where division
by the displaced time parameter requires an analytic argument. -/
def Vanishes (θ : F) (R : ℕ) (x : V.α → PowerSeries F) (P : MvPolynomial V.α K) : Prop :=
  ∀ g : MvPolynomial V.α F, map ι g = P →
    ∀ o : Emb qbar, o.base ≠ none → o.abv (τ θ) < 1 →
      MovingGates.Radial.Jet.Vanishes (τ θ)
        (PowerSeries.map τ (eval₂ PowerSeries.C x g)) o (2 * R - 1)

/-- Shared and correction codes with the original arc and the actual
polynomial substitutions. All are on a single physical tape. -/
def Realized (c k : ℝ) (E : (FixedColumns.equations V T R).α → MvPolynomial V.α K)
    (x : V.α → PowerSeries F) : Prop :=
  let n := ⌊ramp B k⌋₊
  let D := multiplier p n ^ m
  0 < D ∧ p.val.Coprime D ∧ log D ≤ c * ramp B k ∧
  ∃ t : PhysicalTape V (parameters V T W hR sel anchor) (Request h d),
    t.coord = Equiv.refl (output V) ∧
    (∀ j, Shared ι q b B k R (payload T W d hR sel v anchor (scale a) E j) (t.shared j)) ∧
    (∀ j, Transmits B k c D q.a R R (-1) (b.expand (bracket V.α (arc a x j) n)) (t.first j)) ∧
    ∀ j, ∃ (g : MvPolynomial V.α F) (g' : PowerSeries F), map ι g = E j ∧
      eval₂ PowerSeries.C x g = (PowerSeries.X - PowerSeries.C θ) ^ (2 * R - 1) * g' ∧
      Transmits B k c D q.a R R (difference q.fixed) (b.expand (bracket V.α g' n))
        (t.second j)

variable {T W d hR sel v anchor a B m} {c k A L U : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F} {w : V.α → ℕ}

private theorem arch_mono {f : PowerSeries qbar} (hf : Arch A L f) (h : A ≤ U) :
    Arch U L f := by
  intro v hv i
  exact (hf v hv i).trans (exp_le_exp.mpr (add_le_add_left h _))

/-- Realize the table after the offset has absorbed the cost of the
fixed monomials and each of the cleared equations. -/
theorem realize (hk : 1 ≤ k ^ (B.τ₁ / 2))
    (h : Available ι τ q b T W d hR sel v anchor (scale a) B m U (L + 1) c k E)
    (hm : R ≤ m) (hw : ∀ i, w i ≤ 1)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hU : (a : ℝ) ^ R + R * (1 + A) ≤ U)
    (hx : ∀ i, Clears p (w i) (PowerSeries.C (a : qbar) * PowerSeries.map τ (x i)))
    (hy : ∀ i, Arch A L (PowerSeries.map τ (x i)))
    (he : ∀ j, ∃ g : MvPolynomial V.α F, map ι g = E j ∧
      Clears p m (PowerSeries.map τ (eval₂ PowerSeries.C x g)) ∧
      Arch (U * k ^ (B.τ₁ / 2)) (L + 1) (PowerSeries.map τ (eval₂ PowerSeries.C x g)))
    (hj : ∀ j, Vanishes ι τ θ R x (E j)) :
    Realized ι q b T W d hR sel v anchor a B m c k E x := by
  let _ := V.fin
  choose g hg hd hb using he
  have hU₀ : 0 ≤ U := le_trans (by positivity) hU
  have hu : U ≤ U * k ^ (B.τ₁ / 2) := le_mul_of_one_le_right hU₀ hk
  obtain ⟨hc, hp, hlog, ht⟩ := h
  obtain ⟨t, hcoord, hs, hf, hw'⟩ := ht (arc a x) (fun j => eval₂ PowerSeries.C x (g j))
    (fun j => ⟨(arc_clears τ hw hx j).mono hm,
      arch_mono (arc_arch τ a hA hL hy j) (hU.trans hu)⟩)
    (fun j => ⟨hd j, hb j, hj j _ (hg j)⟩)
  refine ⟨hc, hp, hlog, t, hcoord, hs, hf, fun j => ?_⟩
  obtain ⟨u, hu, ht⟩ := hw' j
  exact ⟨g j, u, hg j, hu, ht⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns
