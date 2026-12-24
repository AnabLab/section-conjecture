import SectionConjecture.LogBound.TorusCharts.Values

/-!
# The same graph over the scalar slots

Lemma 12.2 (`lem:equations`). The translated section uses the
group coordinates alone. Its entries are added in separate
variables, without identifying any two coordinates.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Division SmallDivision MvPolynomial RationalJets

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {σ τ ρ : Type} {n : ℕ} {u : σ → O.R}

namespace Values.Presentation

variable {V : Values O τ} (A : V.Presentation u)
  {L : Type} [CommRing L] [Algebra k L]

/-- Add the horizontal and vertical variables to the polynomial
ring. The new rational functions still use only the first block. -/
def slots (ρ : Type) (n : ℕ) : Data k (Slots σ ρ n) τ where
  num j := rename Sum.inl (A.formula.num j)
  den j := rename Sum.inl (A.formula.den j)

/-- Regularity depends only on the group coordinate. -/
theorem defined_slots (x : Tuple O ρ n L) (hx : IsUnit (x.q V.den)) :
    (A.slots ρ n).Defined (x.entries u) := by
  intro j
  simp only [slots, aeval_rename]
  exact A.defined x.q hx j

/-- The actual value, including its constant term at the
origin, is the solution of the enlarged graph. -/
theorem solves_slots (x : Tuple O ρ n L) (hx : IsUnit (x.q V.den)) :
    (A.slots ρ n).Solves (x.entries u) (V.atPoint x.q hx) := by
  intro j
  simp only [slots, aeval_rename]
  exact A.solves x.q hx j

include A in
/-- Values commute with every change of algebra. -/
theorem transport {M : Type} [CommRing M] [Algebra k M] (q : O.R →ₐ[k] L)
    (hq : IsUnit (q V.den)) (φ : L →ₐ[k] M) :
    φ ∘ V.atPoint q hq = V.atPoint (φ.comp q) (hq.map φ) :=
  (A.defined (φ.comp q) (hq.map φ)).unique ((A.solves q hq).map φ)
    (A.solves (φ.comp q) (hq.map φ))

end Values.Presentation

end
end SectionConjecture.LogBound.TorusCharts
