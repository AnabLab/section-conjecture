import SectionConjecture.LogBound.Division.Relift

/-!
# Field extension of the full divided tuple

Lemma 12.2. Identify all the entries of (12.5) at the root
specified by the marked embedding.
-/

namespace SectionConjecture.LogBound.MarkedJets

noncomputable section

open SAV AV Vertical Division

variable {k L M : Type} [Field k] [Field L] [Algebra k L] [Field M] [Algebra k M]
  {G : AbVar k} {O : OriginChart G} {ρ : Type} {n : ℕ}
  {V : Family G n} (s : V.Normalized O) {D : ℕ}
  (y : Tuple O ρ n L) (q : O.R →ₐ[k] L) (f : L →ₐ[k] M)

/-- The prescribed root maps to the root at the same level. -/
theorem image (hq : D • O.toChart.point q = O.toChart.point y.q) :
    D • O.toChart.point (f.comp q) = O.toChart.point (y.map f).q := by
  change _ = O.toChart.point (f.comp y.q)
  rw [← O.toChart.map_point, ← O.toChart.map_point, ← map_nsmul, hq]

/-- Compute the section discrepancy in the kernel. No
naturality assertion away from the vector kernel is needed. -/
theorem discrepancy (hq : D • O.toChart.point q = O.toChart.point y.q) :
    f ∘ y.discrepancy s D q = (y.map f).discrepancy s D (f.comp q) := by
  apply V.injective M
  rw [← V.vector, y.discrepancy_eq s q hq, map_sub, map_nsmul, V.comp, V.comp,
    Tuple.discrepancy_eq s _ _ (image y q f hq)]
  rfl

/-- For the full divided tuple, including both logarithmic
coordinates, extension of scalars commutes with (12.5). -/
theorem map_divide (hq : D • O.toChart.point q = O.toChart.point y.q) :
    (y.divide s D q).map f = (y.map f).divide s D (f.comp q) := by
  have he := discrepancy s y q f hq
  simp only [Tuple.divide, Tuple.map, Tuple.mk.injEq, true_and]
  constructor
  · funext i
    simp only [Function.comp_apply, map_div₀, map_natCast]
  · funext i
    simp only [Function.comp_apply, map_div₀, map_add, map_natCast]
    exact congrArg (fun z => (f (y.v i) + z) / D) (congrFun he i)

end
end SectionConjecture.LogBound.MarkedJets
