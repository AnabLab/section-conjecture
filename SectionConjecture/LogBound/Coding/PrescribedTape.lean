import SectionConjecture.LogBound.JointPlan.Centres.FactorialLayout
import SectionConjecture.LogBound.Coding.BracketPair
import SectionConjecture.LogBound.Coding.SmallColumns
import SectionConjecture.LogBound.MarkedWindows.PhysicalTape

/-!
# Put both lists on one physical tape

The table in trrank 66–83, pocode 85–193. The equation and input families have
different indices. Transmit the two entire lists with a single
price and denominator. Neither family has to be nonempty.
-/

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R : ℕ} (ι : F →+* K) (τ : F →+* qbar)
  (q : Pair V p θ R) (b : Polynomials V q.β R)

omit [NumberField F] in
private theorem empty_clear (p : Nat.Primes) (m : ℕ) :
    Clears p m (PowerSeries.map τ 0) := by
  intro i
  simp [isIntegral_zero]

omit [NumberField F] in
private theorem empty_bound (x y : ℝ) : Arch x y (PowerSeries.map τ 0) := by
  intro v hv i
  simp
  exact (exp_pos _).le

omit [NumberField F] in
private theorem empty_jet (v : Emb qbar) (θ : F) (n : ℕ) :
    MovingGates.Radial.Jet.Vanishes (τ θ) (PowerSeries.map τ 0) v n := by
  intro j _
  simp [MovingGates.Radial.Jet.partialSum]

/-- All columns of the shared table, and the N and I changes on
their separate index types. The quotient remains over F and the
displayed identities identify the actual polynomials encoded. -/
theorem transmit_table (B : Band) (m : ℕ) (hθ : θ ≠ 0)
    (hp : ∀ v : Emb qbar, v.base ≠ none → v.abv (τ θ) < 1 → v.base = some p)
    (hR : 0 < R) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    {z : Parameters} {I : Type} (coord : output V ≃ z.q.α)
    (hsel : ∀ j, z.sel j ≠ coord (.inr 4)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ k : ℝ in atTop,
      let n := ⌊ramp B k⌋₊
      let D := multiplier p n ^ m
      let T := A * k ^ (B.τ₁ / 2)
      0 < D ∧ p.val.Coprime D ∧ log D ≤ c * ramp B k ∧
      ∀ (P : SharedColumn z I → MvPolynomial (Option V.α) K)
        (f : z.inputs.α → PowerSeries F) (g : z.equations.α → PowerSeries F),
        (∀ j, ∃ u, Shared ι q b B k R (P j) u) →
        (∀ j, Clears p m (PowerSeries.map τ (f j)) ∧ Arch T L (PowerSeries.map τ (f j))) →
        (∀ j, Clears p m (PowerSeries.map τ (g j)) ∧ Arch T L (PowerSeries.map τ (g j)) ∧
          ∀ v : Emb qbar, v.base ≠ none → v.abv (τ θ) < 1 →
            MovingGates.Radial.Jet.Vanishes (τ θ) (PowerSeries.map τ (g j)) v (2 * R - 1)) →
        ∃ t : PhysicalTape V z I, t.coord = coord ∧
          (∀ j, Shared ι q b B k R (P j) (t.shared j)) ∧
          (∀ j, Transmits B k c D q.a R R (-1) (b.expand (bracket V.α (f j) n)) (t.first j)) ∧
          ∀ j, ∃ h, g j = (PowerSeries.X - PowerSeries.C θ) ^ (2 * R - 1) * h ∧
            Transmits B k c D q.a R R (difference q.fixed) (b.expand (bracket V.α h n))
              (t.second j) := by
  obtain ⟨c, hc, h⟩ := transmit_pair τ q b B m hθ hR le_rfl hA hL
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with k hk
  intro n D T
  obtain ⟨hd, hcop, hlog, send⟩ := hk
  refine ⟨hd, hcop, hlog, ?_⟩
  intro P f g hP hf hg
  choose a ha using hP
  have first (j) : ∃ u, Transmits B k c D q.a R R (-1)
      (b.expand (bracket V.α (f j) n)) u := by
    obtain ⟨_, u, _, _, hu, _⟩ := send (f j) 0 (hf j).1 (hf j).2 (empty_clear τ p m)
      (empty_bound τ T L) (fun v hv hv' => ⟨hp v hv hv', empty_jet τ v θ _⟩)
    exact ⟨u, hu⟩
  choose u hu using first
  choose h _ w he _ hw using fun j => send 0 (g j) (empty_clear τ p m) (empty_bound τ T L)
    (hg j).1 (hg j).2.1 (fun v hv hv' => ⟨hp v hv hv', (hg j).2.2 v hv hv'⟩)
  let t : PhysicalTape V z I :=
    ⟨coord, hsel, a, u, w, fun j e he => ((ha j).2.1 e he).2.2.2.1,
      fun j e he => ((hu j).2.1 e he).2.2.1, fun j e he => ((hw j).2.1 e he).2.2.1⟩
  exact ⟨t, rfl, ha, hu, fun j => ⟨h j, he j, hw j⟩⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} (ι : F →+* K) (τ : F →+* qbar)
  (q : Pair V p θ R) (b : Polynomials V q.β R)
  (T W : FI) (d : ℕ) (hR : 1 < R) (sel v : Fin h → V.α) (anchor : Fin h)
  (a : ScalarInputs V.α R → ℕ) (B : Band) (m : ℕ)

open scoped Classical

/-- The full shared family in the order of the table. -/
def payload (E : (FixedColumns.equations V T R).α → MvPolynomial V.α K) :
    SharedColumn (parameters V T W hR sel anchor) (Request h d) →
      MvPolynomial (Option V.α) K :=
  Sum.elim (fun j => MvPolynomial.rename some (E j))
    (fun j => MvPolynomial.map (algebraMap ℤ K) (family (V := V) v a j))

/-- All three priced transmissions on the same register. The two
one-variable brackets refer to the designated series over F. -/
def Available (A L c k : ℝ) (E : (FixedColumns.equations V T R).α → MvPolynomial V.α K) : Prop :=
  let n := ⌊ramp B k⌋₊
  let D := multiplier p n ^ m
  let U := A * k ^ (B.τ₁ / 2)
  0 < D ∧ p.val.Coprime D ∧ log D ≤ c * ramp B k ∧
  ∀ (f : ScalarInputs V.α R → PowerSeries F)
    (g : (FixedColumns.equations V T R).α → PowerSeries F),
    (∀ j, Clears p m (PowerSeries.map τ (f j)) ∧ Arch U L (PowerSeries.map τ (f j))) →
    (∀ j, Clears p m (PowerSeries.map τ (g j)) ∧ Arch U L (PowerSeries.map τ (g j)) ∧
      ∀ o : Emb qbar, o.base ≠ none → o.abv (τ θ) < 1 →
        MovingGates.Radial.Jet.Vanishes (τ θ) (PowerSeries.map τ (g j)) o (2 * R - 1)) →
    ∃ t : PhysicalTape V (parameters V T W hR sel anchor) (Request h d),
      t.coord = Equiv.refl (output V) ∧
      (∀ j, Shared ι q b B k R (payload T W d hR sel v anchor a E j) (t.shared j)) ∧
      (∀ j, Transmits B k c D q.a R R (-1) (b.expand (bracket V.α (f j) n)) (t.first j)) ∧
      ∀ j, ∃ g', g j = (PowerSeries.X - PowerSeries.C θ) ^ (2 * R - 1) * g' ∧
        Transmits B k c D q.a R R (difference q.fixed) (b.expand (bracket V.α g' n))
          (t.second j)

/-- At every sufficiently large level, supplying the actual shared
equation codes suffices for the rest of the construction. -/
theorem available (hθ : θ ≠ 0)
    (hp : ∀ o : Emb qbar, o.base ≠ none → o.abv (τ θ) < 1 → o.base = some p)
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ k : ℝ in atTop,
      ∀ E : (FixedColumns.equations V T R).α → MvPolynomial V.α K,
        (∀ j, ∃ u, GroundRows.Encodes ι q b B k R (E j) u) →
        Available ι τ q b T W d hR sel v anchor a B m A L c k E := by
  let z := parameters V T W hR sel anchor
  have h₀ := Nat.zero_lt_of_lt hR
  obtain ⟨c, hc, h⟩ := transmit_table ι τ q b B m hθ hp h₀ hA hL
    (z := z) (I := Request h d) (Equiv.refl (output V)) (by intro j; exact Sum.inl_ne_inr)
  let _ : Fintype (ScalarInputs V.α R) := (FixedColumns.inputs V R).fin
  let w := family (V := V) (d := d) v a
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, transmit_fixed ι q b B h₀ le_rfl w] with k hk hw
  intro E hE
  refine ⟨hk.1, hk.2.1, hk.2.2.1, fun f g hf hg => hk.2.2.2
    (payload T W d hR sel v anchor a E) f g ?_ hf hg⟩
  rintro (j | j)
  · obtain ⟨u, hu⟩ := hE j
    exact ⟨u, equation ι q b hu⟩
  · exact hw j

end
end SectionConjecture.LogBound.Coding.SmallColumns
