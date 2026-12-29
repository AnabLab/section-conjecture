import SectionConjecture.LogBound.SeedEstimates.PassDisk

/-!
# The ordered opening on the actual chart

Trmark 189–211. Carry the original sections to the actual chart
before invoking SectionPorts.opening_from_disk. Keep the point and
the disk with all its ordered arms.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple

open OAI.AlgebraicGeometry.ZilberPink Transport Tangent
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep MarkedCharts CircleSeed.GeometricTree.Ordinary Polynomial

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)
    {f' : MvPolynomial (Fin g) k →+* d.base.B} {A : RationalChart f'}
    (D : MovingChart A d.base.param d.base.zero)
    {w' : d.base.B →+* ℂ} {hw' : ∀ i : k, w' (f' (MvPolynomial.C i)) = σ i}

local notation "J₁" => D.orderedHall σ w' hw'

/-- The input to the opening at a displayed row. The data at the
ordered centre are transported before taking the root order. -/
theorem display_disk (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    {C' : Cage J₁} (φ : Hom J₁ d.hall) (hg : D.incl.comp φ.ψ = d.M.D.incl)
    (cage : C' = (show Cage d.hall from d.M.line).pull φ)
    (r : Pass C'.W (show Cage d.hall from d.M.line).W)
    (comm : (show Cage d.hall from d.M.line).baseHom.comp r.toHom = φ.comp C'.baseHom)
    (par : r.ψ (show Cage d.hall from d.M.line).w = C'.w) (cusp : C'.cusp)
    {H : Hall} (u : SectionPorts H O) (h : H.A →+* E)
    (a m : ∀ j, (O.t j).ι → E) (incl : tupleCoeffs O a m ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ = p (C (a j i) + X * C (m j i)))
    (base : ∀ j i, a j i = h ((u.face j).ψ ((O.B j).face.X i)))
    (slope : ∀ j i, m j i = h (u.slope j i))
    {κ : Type} [CommRing κ] (σ₀ : κ →+* ℂ) (row : d.base.B →+* κ)
    (hf : d.base.base.comp f = f')
    (ground : ∀ x : k, σ₀ (row (f' (MvPolynomial.C x))) = σ x)
    (y : H.Mark) (read : H.eval y = σ₀.comp (row.comp (d.base.base.comp h))) :
    letI : Algebra A.R[X] (J₁).A := D.param
    let χ := (σ₀.comp row).comp A.incl
    χ.comp D.ev = σ₀.comp (row.comp D.toSpread) ∧
    (χ.comp D.ev).comp (algebraMap (J₁).E (J₁).A) = algebraMap (J₁).E ℂ ∧
    ReadsTuple (J := J₁) (withArcs O (u.arcs y)) (φ.ψ ∘ d.u) χ ∧
    ∃ (Z : Set (TupleIndex O → ℂ)) (ρ η : ℝ), 0 < ρ ∧ 0 < η ∧
      Nonempty (CuspLine.DiskLift (J := J₁) D.ev C' (φ.ψ ∘ d.u) χ Z η) ∧
      ∀ e, Nonempty (TupleDisk (O := withArcs O (u.arcs y)) (J := J₁)
        (φ.ψ ∘ d.u) (fun j => (d.legs.arm j).comp r) cusp D.ev Z ρ η e) := by
  have g₀ (x : k) : σ₀ (row (d.base.base (f (MvPolynomial.C x)))) = σ x := by
    rw [← RingHom.comp_apply d.base.base f, hf, ground]
  exact ⟨rfl, d.pass_disk D hc φ hg cage r comm par cusp (σ₀.comp row) ground (u.arcs y)
    (d.source_disk hc u h a m incl line base slope σ₀ row g₀ y read).2.2.1⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
