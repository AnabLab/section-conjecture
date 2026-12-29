import SectionConjecture.LogBound.TorusLevels.IssuedDay

/-!
# The issued reading order at a retained mark

Trchoice 348–425 and trmark 298–318. Pin the format, occurrences
and route at once. A proof of the marking count only casts the ordinal.
All angles, including the axes, and the embedding come from the day.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates

/-- The data of a reading order before the measured depths and phases. -/
abbrev ReadingOrder (k J α : ℝ) (N : ℕ) :=
  Σ F : OccurrenceFormat, Σ x : Fin N → F.Entry k J α, DayRoute F x

namespace ReadingOrder

variable {k J α : ℝ} {M N : ℕ}

/-- The same order at the count recorded by the schedule. -/
def atCount (r : ReadingOrder k J α M) (h : N = M) : ReadingOrder k J α N :=
  ⟨r.1, r.2.1 ∘ Fin.cast h, {
    K := r.2.2.K
    φ := r.2.2.φ
    p := r.2.2.p
    S := r.2.2.S
    depth := r.2.2.depth
    x₀ := r.2.2.x₀
    y₀ := r.2.2.y₀
    o := r.2.2.o
    slot := r.2.2.slot
    wind := r.2.2.wind
    shift := r.2.2.shift
    he := fun a => r.2.2.he (Fin.cast h a)
    hx := fun a => r.2.2.hx (Fin.cast h a)
    he' := fun a => r.2.2.he' (Fin.cast h a)
    hd' := fun a => r.2.2.hd' (Fin.cast h a)
    hy := fun a => r.2.2.hy (Fin.cast h a)
    covers := fun a => r.2.2.covers (Fin.cast h a) }⟩

/-- Transport the day's entire observation to the issued entry at
the original ordinal. Both programs are re-read at the same embedding. -/
theorem at_mark {issued : ReadingOrder k J α M} {day : ReadingOrder k J α N}
    {h : N = M} (same : day = issued.atCount h) (l : Fin N)
    {ℓ : PrescribedBranch ℂ} (ρ : ReadAt (day.2.1 l) ℓ day.2.2.S)
    (phases : ∀ j z, ρ.phase j z = ρ.ψ ((day.2.1 l).chart.wire j z)) :
    let x := issued.2.1 (Fin.cast h l)
    (day.2.1 l).data = x.data ∧
      ∃ σ : ReadAt x ℓ issued.2.2.S, HEq σ ρ ∧
        (∀ j z, σ.phase j z = σ.ψ (x.chart.wire j z)) ∧
        ∀ τ, ρ.programs τ = σ.programs τ ∧ HEq ρ.chart σ.chart := by
  subst day
  exact ⟨rfl, ρ, HEq.rfl, phases, fun _ => ⟨rfl, HEq.rfl⟩⟩

/-- At the geometric index only the spelling of the arithmetic
scale changes, by `RowAssembly.Lists.scale`. -/
def atScale {k' : ℝ} (r : ReadingOrder k J α M) (e : k = k') :
    ReadingOrder k' J α M := e ▸ r

/-- At a retained address the issued packet and the sample can
write both the scale and the count differently. Transport one reading,
keeping the route, including phases on the axes, for both programs. -/
theorem at_slot {k' : ℝ} {issued : ReadingOrder k J α M} {day : ReadingOrder k' J α N}
    {e : k = k'} {h : N = M} (same : day = (issued.atScale e).atCount h) (l : Fin N)
    {ℓ : PrescribedBranch ℂ} (ρ : ReadAt (day.2.1 l) ℓ day.2.2.S)
    (phases : ∀ j z, ρ.phase j z = ρ.ψ ((day.2.1 l).chart.wire j z)) :
    let x := issued.2.1 (Fin.cast h l)
    HEq (day.2.1 l) x ∧
      ∃ σ : ReadAt x ℓ issued.2.2.S, HEq σ ρ ∧
        (∀ j z, σ.phase j z = σ.ψ (x.chart.wire j z)) ∧
        ∀ τ, HEq (ρ.programs τ) (σ.programs τ) ∧ HEq ρ.chart σ.chart := by
  subst k'
  subst day
  exact ⟨HEq.rfl, ρ, HEq.rfl, phases, fun _ => ⟨HEq.rfl, HEq.rfl⟩⟩

end ReadingOrder
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
