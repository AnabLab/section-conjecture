import SectionConjecture.LogBound.LocalSeries.PrimitiveDisk
import SectionConjecture.LogBound.LocalSeries.Quotient
import SectionConjecture.LogBound.LocalSeries.Remainder
import SectionConjecture.LogBound.LocalSeries.ScaleValue
import SectionConjecture.LogBound.LocalSeries.Substitution
import SectionConjecture.LogBound.RegularForms.Entries

/-!
# Convergence on the formal chart of the vector extension

Trperiod 779–855. Bounds on the scaled affine generators suffice
for all regular functions of the inverse. Apply this to the
derivatives of the normalized logarithm on the section.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open SAV AV Vertical Vertical.Family FormalExtension InverseChart MvPowerSeries

variable {k K R σ : Type} [Field k] [NormedField K] [IsUltrametricDist K]
  [CommRing R] [Algebra k R] {ψ : k →+* K} {q : R →ₐ[k] k} {u : σ → R}
  {b : Parameters q u} {f : R →ₐ[k] b.Series}

theorem chart (hu : Algebra.adjoin k (Set.range u) = ⊤)
    {a : k} (ha : a ≠ 0) (hi : ∀ i d, d ≠ 0 → ‖ψ (coeff d (scale b.J a (f (u i))))‖ ≤ 1)
    (r : R) : f r ∈ convergent ψ b.J := by
  have h : Algebra.adjoin k (Set.range u) ≤ (convergent ψ b.J).comap f := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact of_scaled ha (hi i)
  exact h (show r ∈ Algebra.adjoin k (Set.range u) by rw [hu]; trivial)

theorem regular (hf : b.IsInverse f) (h : ∀ r, f r ∈ convergent ψ b.J)
    {g : b.Series} (hg : g ∈ RegularForms.germs q f) : g ∈ convergent ψ b.J := by
  obtain ⟨r, hr⟩ := hg
  exact quotient (h r.den) (h r.num) (by rw [hf.origin]; exact r.nz) hr

variable {p : ℕ} [Fact p.Prime] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {w : σ → O.R} {c : Parameters O.origin w}
  {e : c.J ⊕ Fin n ≃ Fin r} {L : Type} [NormedField L] [Algebra k L] (A : Law s L)
  {g : O.R →ₐ[k] c.Series} (P : Primitive s e) {φ : k →+* ℂ_[p]}

include A in
theorem logarithm (hg : c.IsInverse g) (h : ∀ a, g a ∈ convergent φ c.J) (i : Fin r) :
    P.series i ∈ convergent φ c.J :=
  primitive fun j => regular hg h (RegularForms.primitive_mem A P hg i j)

end SectionConjecture.LogBound.LocalSeries
