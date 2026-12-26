import SectionConjecture.LogBound.PointEndpoint.Transfer

/-!
# The full endpoint comparison on the scalar tape

Trperiod 981–1009 and trmark 119–141.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointEndpoint

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open PointRoots MovingGates LocalSplitting
open scoped Classical

namespace Chart

variable {I J K T : Type} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {φ : K →+* qbar} {N : ℕ}
    {s : Subst I J qbar} (D : Chart T φ s N) {v : Emb qbar}
    {e : J → ℕ+} {g : J → ℝ} {z : J → completedAt v.base}

open ArcGates Specialize

variable {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y]
    [DecidableEq A] [DecidableEq B] [DecidableEq Y]
    {u : Subst I (A ⊕ B) qbar} {w : Subst Y B qbar}
    {X : Chart T φ u N} {R : Chart T φ w N}
    {d : B → ℕ+} {p : B → ℝ} {d' : A ⊕ B → ℕ+} {p' : A ⊕ B → ℝ}
    {a : A → completedAt v.base} {b : B → completedAt v.base}

open PointArc

/-- Compare the entire tuple. The ordinary entries use the errors
of the given polynomial truncations. The moving entries use the
specialization of the receiver on the very same slots. -/
theorem matched_points (hc : R.Prices v d p) (ha : X.Prices v d' p')
    (hb : ∀ i, ‖b i‖ < rad d p i)
    (hz : ∀ i, ‖Sum.elim a b i‖ < rad d' p' i)
    (he : ∀ t, spec v.cHom a (X.read t) = up v.cHom (R.read t))
    {F O Z : Type} [Field F] [Fintype Z] (ψ : F →+* K)
    (H : O ⊕ T → PowerSeries F) (ι : Z ↪ A ⊕ B) (t : Z) (j : O → Z) (n : ℕ)
    (P Q : O → K) (hP : ∀ i, P i ≠ 0) (hQ : ∀ i, Q i ≠ 0)
    (hc₀ : ∀ i, ordinary ψ H i 0 ≠ 0)
    (hp : ∀ i, Priced (ordinary ψ H i) ι t (j i) n v.base (v.cHom.comp φ) N p')
    {θ : completedAt v.base} (ht : Sum.elim a b (ι t) ^ (d' (ι t) : ℕ) = θ)
    (hQ₀ : ∀ i, Q i ^ N = ordinary ψ H i 0)
    (x : O → K) (hx : ∀ i, P i ^ N = x i)
    (herr : ∀ i, Sum.elim a b (ι (j i)) ^ (d' (ι (j i)) : ℕ) =
      (v.cHom.comp φ) (x i) - (PowerSeries.trunc (n + 1) (H (.inl i))).eval₂
        ((v.cHom.comp φ).comp ψ) θ) :
    (PointArc.join (PointArc.constant P hP hb N (v.cHom.comp φ)) (sample hc hb)).value =
      (PointArc.join (arc ι t j n (ordinary ψ H) Q hQ hc₀ hz hp) (sample ha hz)).value := by
  refine join_match ?_ (match_spec hc ha hb hz he)
  refine value_match ι t j n (ordinary ψ H) P Q hP hQ hc₀ hb hz hp ht herr hQ₀ x hx ?_
  intro i
  exact congrArg ((v.cHom.comp φ) (x i) - ·)
    (truncation (σ := v.cHom.comp φ) (θ := θ) n ψ (fun k : O => H (.inl k)) i).symm

end Chart

end
end SectionConjecture.LogBound.PointEndpoint
