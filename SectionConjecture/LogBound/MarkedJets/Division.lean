import OAI.NumberTheory.ShaAV.Pow.Points
import SectionConjecture.LogBound.SmallDivision.Descent

/-!
# Descending the specified branch of division

Proposition 12.1 and Lemma 12.2 (`lem:equations`).
Descend the division point in the prescribed disk, with
all the denominator tests at the same time.
-/

namespace SectionConjecture.LogBound.MarkedJets

noncomputable section

open SAV AV SmallDivision AV.Local Vertical Division

variable {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G} {σ : Type} {n : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {T : Tower s u}

/-- Descend the *specified* division of the given point.
Surjectivity over k alone would give no control on which
solution is sent to the prescribed branch. -/
theorem preimage (e : k →ₐ[k] L) {D : ℕ} (hD : 0 < D)
    (P : G.Point k) (y : G.Point L) (h : D • y = G.map e P) :
    ∃ Q : G.Point k, D • Q = P ∧ G.map e Q = y := by
  obtain ⟨x, hx⟩ := PowAPI.surj G k hD P
  change D • x = P at hx
  have ht : D • (y - G.map e x) = 0 := by
    rw [smul_sub, h, ← map_nsmul, hx, sub_self]
  obtain ⟨z, hz, he⟩ := PowAPI.desc G hD e _ ht
  exact ⟨z + x, by rw [smul_add, hz, hx, zero_add], by rw [map_add, he, sub_add_cancel]⟩

/-- All the denominators are controlled by the outer patch.
The division point may be presented on any smaller disk. -/
theorem chart [IsUltrametricDist L] (A : Patch T L) {B : Disk O L}
    (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r)
    (y : B.Point) {D : ℕ} (hd : 0 < D) (P : G.Point k)
    (h : D • O.toChart.point y.val = G.map (Algebra.ofId k L) P) :
    ∃ q : O.R →ₐ[k] k, D • O.toChart.point q = P ∧
      (Algebra.ofId k L).comp q = y.val ∧ ∀ r, T.Allowed r q := by
  obtain ⟨Q, hQ, he⟩ := preimage _ hd P _ h
  let z : A.ball.Point := ⟨y.val, fun a ha => (y.property a (hs ha)).trans hr⟩
  obtain ⟨q, hq, hv, ht⟩ := A.lift (Algebra.ofId k L) Q z he
  exact ⟨q, by rwa [hq], hv, ht⟩

end
end SectionConjecture.LogBound.MarkedJets
