import SectionConjecture.LogBound.LegendreBlock.DomainLine
import SectionConjecture.LogBound.TraceCharts.BlockModel

/-!
# Block model of the central reading

Trmark 175–209. Restrict the original neighbourhood, retaining the
entire zero section. Descend only after the two localizations so
the same domain supplies the hall and the marked line.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

namespace BlockModel

open PeriodFlags TorusCharts.GenericData LegendreBlock.Sections

variable {F Ω K' A J' : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K'] [Algebra K' Ω] [CommRing A] {h d r : ℕ} {S : FlagData F h}
    {R : FrameData S d r} {θ : F →+* Ω} {xb : J' → Ω}
    {ρ : A →+* K'} {base : A →+* B.ring}
    {e : B.ring →+* markingField K' (entries R θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J' (Index h)) A)}
    (v : Reading ρ (entries R θ xb) base e τ)
    (sub : lineTests (LegendreBlock.Sections.listed h d r J' A) 1 ⊆ τ)

/-- The moving model with both readings of the actual coordinate lifts.
The neighbourhood map is common to every block and every vertex. -/
theorem of_reading [Algebra.IsAlgebraic ℚ k] [Finite J]
    (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    (hlist : C.Listed (line v sub) 0)
    (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (Y : Fin h → T) (eq : ∀ i, q (Y i) = coord v i) :
    ∃ (T' : Type) (_ : CommRing T') (j : T →+* T') (q' : T' →+* B.ring)
      (N : PuncturedLineData T')
      (R : BlockModel C (j.comp p) q' (line v sub) N (j ∘ Y)),
      IsDomain T' ∧ (j.comp p).Etale ∧ q'.comp j = q ∧ q'.comp (j.comp p) = evalRingHom 0 ∧
      (∀ i, R.M.D.incl (R.y i) = j (Y i)) ∧
      (∀ i, R.M.D.toSpread (R.y i) = coord v i) := by
  have : IsDomain B.ring := B.M.domain
  obtain ⟨T', _, j, q', N, hT, he, hj, hzero, hQ, d⟩ :=
    domain_line v sub B.spreadChart B.spreadChart_etale p hp q hq Y eq
  obtain ⟨R⟩ := exists_model C hB he hzero d hQ hlist
  refine ⟨T', inferInstance, j, q', N, R, hT, he, hj, hzero, R.moving, fun i => ?_⟩
  exact (R.origin i).trans ((RingHom.congr_fun hj (Y i)).trans (eq i))

/-- A neighbourhood for the reading with prescribed polynomial
displacements in σ. In particular the zero displacements keep the
ordinary blocks fixed in σ. -/
theorem polynomial [Algebra.IsAlgebraic ℚ k] [Finite J]
    (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    (hlist : C.Listed (line v sub) 0) (Z : Fin h → B.ring[X]) :
    let Y := fun i => Polynomial.C (coord v i) + X * Z i
    ∃ (T' : Type) (_ : CommRing T') (j : B.ring[X] →+* T') (q' : T' →+* B.ring)
      (N : PuncturedLineData T') (R : BlockModel C j q' (line v sub) N (j ∘ Y)),
      IsDomain T' ∧ j.Etale ∧ q'.comp j = evalRingHom 0 ∧
      (∀ i, R.M.D.incl (R.y i) = j (Y i)) ∧
      (∀ i, R.M.D.toSpread (R.y i) = coord v i) := by
  intro Y
  have he : (RingHom.id B.ring[X]).Etale :=
    RingHom.Etale.of_bijective Function.bijective_id
  have heq (i : Fin h) : evalRingHom (0 : B.ring) (Y i) = coord v i := by simp [Y]
  obtain ⟨T', _, j, q', N, R, hT, hj, eq, _, hY, hσ⟩ :=
    of_reading v sub C hB hlist he (q := evalRingHom 0) rfl Y heq
  exact ⟨T', inferInstance, j, q', N, R, hT, hj, eq, hY, hσ⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
