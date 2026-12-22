import SectionConjecture.AbelianVarieties.Local.Cauchy
import SectionConjecture.AbelianVarieties.Local.Additive
import SectionConjecture.AbelianVarieties.MordellWeil

/-!
# The logarithm in a local field

On any origin chart of a proper abelian variety the factorial definition
gives a unique group logarithm. The proof separates recurrence and
completeness of the individual coordinate sequences, so both conditions
can later be checked in finite extensions inside an algebraic closure.
-/

open SAV Filter Topology

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G} {P : G.Point L} {p : ℕ}

namespace Local

/-- Each divided coordinate sequence stays in some complete subset.
The subset may depend on the regular function and point. -/
def CompleteValues (O : OriginChart G) (P : G.Point L) : Prop :=
  ∀ a : O.R, ∃ S : Set L, IsComplete S ∧
    ∀ (n : ℕ) (x : O.R →ₐ[k] L), O.toChart.point x = n.factorial • P →
      (x a - O.atZero L a) / (n.factorial : L) ∈ S

theorem completeValues [CompleteSpace L] (O : OriginChart G) (P : G.Point L) :
    CompleteValues O P := fun _ =>
  ⟨Set.univ, isComplete_univ, fun _ _ _ => Set.mem_univ _⟩

variable [IsUltrametricDist L] [CharZero L]

omit [IsUltrametricDist L] in
theorem scaledLaw (O : OriginChart G) (hp : p.Prime) (hv : ‖(p : L)‖ < 1)
    {s : Finset O.R} (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    Nonempty (ScaledLaw O L s) := by
  obtain ⟨F⟩ := law O L hs
  exact F.scale hp hv

theorem hasLog_of_returns (hp : p.Prime) (hv : ‖(p : L)‖ < 1)
    (hP : Returns O P) (hc : CompleteValues O P) :
    ∃ z, O.HasLog P z := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  obtain ⟨F⟩ := scaledLaw O hp hv hs
  obtain ⟨u⟩ := F.orbit_of_returns hP
  have he (a : O.R) : ∃ b : L,
      Tendsto (fun n => u.u n a) atTop (𝓝 (O.atZero L a)) ∧
      Tendsto (u.value a) atTop (𝓝 b) := by
    have hs' : Algebra.adjoin k (↑(insert a s) : Set O.R) = ⊤ :=
      eq_top_iff.mpr (hs ▸ Algebra.adjoin_mono (R := k)
        (show (s : Set O.R) ⊆ (↑(insert a s) : Set O.R) from
          fun _ h => Finset.mem_insert_of_mem h))
    obtain ⟨F'⟩ := scaledLaw O hp hv hs'
    obtain ⟨v⟩ := F'.orbit_of_returns hP
    have ha := Finset.mem_insert_self a s
    have heq : v.u =ᶠ[atTop] u.u := by
      filter_upwards [v.point, u.point] with n hvn hun
      exact O.toChart.point_injective (hvn.trans hun.symm)
    obtain ⟨S, hS, hm⟩ := hc a
    obtain ⟨b, _, hb⟩ := hS _ (v.cauchy F' ha)
      (le_principal_iff.mpr (show ∀ᶠ n in atTop, v.value a n ∈ S from
        v.point.mono fun n hn => hm n _ hn))
    refine ⟨b, (v.converges hp hv ha).congr' ?_,
      (show Tendsto (v.value a) atTop (𝓝 b) from hb).congr' ?_⟩
    · filter_upwards [heq] with n hn using congrArg (fun w => w a) hn
    · filter_upwards [heq] with n hn
      rw [Orbit.value, Orbit.value, hn]
  choose z hz using he
  exact ⟨z, u.u, u.point, hz⟩

end Local

namespace OriginChart

/-- Uniqueness and additivity turn existence at every point into
the logarithm used in the simultaneous test of §6. -/
theorem logarithm_of_exists (he : ∀ P : G.Point L, ∃ z, O.HasLog P z) :
    Nonempty (O.Logarithm L) := by
  choose f hf using he
  exact ⟨⟨⟨⟨f, (hf 0).unique O.hasLog_zero⟩,
    fun P Q => (hf _).unique ((hf P).add_point (hf Q))⟩, hf⟩⟩

variable [IsUltrametricDist L] [CharZero L] [ProperSpace L]

theorem exists_hasLog (O : OriginChart G) (hp : p.Prime) (hv : ‖(p : L)‖ < 1) (P : G.Point L) :
    ∃ z, O.HasLog P z :=
  Local.hasLog_of_returns hp hv (Local.returns O P) (Local.completeValues O P)

/-- Local logarithms at finite extensions of ℚₚ in the test of §6. -/
theorem exists_logarithm (O : OriginChart G) (hp : p.Prime) (hv : ‖(p : L)‖ < 1) :
    Nonempty (O.Logarithm L) :=
  logarithm_of_exists (O.exists_hasLog hp hv)

end OriginChart

end
end SectionConjecture.AV
