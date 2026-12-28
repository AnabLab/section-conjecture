import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.MovingGates.RunSolutions

/-!
# Project the common parameter path at the actual wire vertices

Trmark 190–207 and 397–425. Restrict the substituted level marking
to the punctured line ring in the intersection of the two convergence
rings. The horizontal restrictions agree as series on the entire
wire. Only equal vertex coordinates require equal maps on the line.
Both arguments stay off the possible Laurent pole.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts.LevelFactors EtalePathAction
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} {v : Emb qbar} {z w : p.A → completedAt v.base}

/-- Two arguments in the polycylinder of the original substituted wire. -/
structure InsidePair (p : Wire b ℓ σ) (v : Emb qbar) (z w : p.A → completedAt v.base) : Prop where
  first (j) : ‖z j‖ < rad p.e (p.v.h v) j
  first_ne : z (p.s.ι none) ≠ 0
  last (j) : ‖w j‖ < rad p.e (p.v.h v) j
  last_ne : w (p.s.ι none) ≠ 0

namespace InsidePair

variable (h : p.InsidePair v z w)

local notation "C₀" => (absoluteRing v.cHom z ⊓ absoluteRing v.cHom w)
local notation "V" => Fin (p.r.n + 1)

private theorem priced (p : Wire b ℓ σ) (i : Fin (p.r.n + 1)) :
    Runs p.v p.e (p.s.ι none) (p.marks i) := by
  have q : Lights p.v p.e (p.s.ι none) p.marks := p.lit.subst p.fits
  exact (q i).2

/-- The actual base map at one vertex, with both convergence proofs. -/
def vertex (h : p.InsidePair v z w) (i : V) : p.S.C.B →+* ↥C₀ :=
  let k : p.M.F.A →+* ↥C₀ := (p.marks i).codRestrict C₀ (fun a =>
    And.intro ((priced p i).absolute h.first h.first_ne a)
      ((priced p i).absolute h.last h.last_ne a))
  k.comp (algebraMap p.S.C.B p.M.F.A)

theorem vertex_base (i : V) (a : p.S.A) :
    (h.vertex i (algebraMap p.S.A p.S.C.B a)).val = p.s.run (p.U.baseSeries p.M.q a) := by
  change p.s.run ((p.γ i).1 (algebraMap p.S.C.B p.M.F.A
    (algebraMap p.S.A p.S.C.B a))) = _
  rw [(p.γ i).2.base]

theorem vertex_coord (i : V) :
    (h.vertex i p.S.C.w).val =
      p.s.run (vertexLine p.M p.U (p.r.centre i) (p.r.arc i)) := by
  change p.s.run ((p.γ i).1 (algebraMap p.S.C.B p.M.F.A p.S.C.w)) = _
  rw [(p.γ i).2.line]

/-- All these maps agree over the whole horizontal diagram. -/
theorem same_base (i j : V) :
    (h.vertex i).comp (algebraMap p.S.A p.S.C.B) =
      (h.vertex j).comp (algebraMap p.S.A p.S.C.B) :=
  RingHom.ext fun a => Subtype.ext ((h.vertex_base i a).trans (h.vertex_base j a).symm)

/-- When two vertices use the same substituted coordinate, their
entire punctured-line maps coincide, independently of the sheets. -/
theorem same_line {i j : V}
    (coord : p.s.run (vertexLine p.M p.U (p.r.centre i) (p.r.arc i)) =
      p.s.run (vertexLine p.M p.U (p.r.centre j) (p.r.arc j))) :
    h.vertex i = h.vertex j :=
  p.S.C.hom_ext (fun a => RingHom.congr_fun (h.same_base i j) a)
    (Subtype.ext ((h.vertex_coord i).trans (coord.trans (h.vertex_coord j).symm)))

/-- The horizontal restrictions of the projected paths agree. Endpoint
types depend on the vertex, so the equality uses their identification
by `same_base`. -/
theorem shared {x y : ↥C₀ →+* ℂ} (q : Line x y) (i j : V) :
    HEq (restrictLine (algebraMap p.S.A p.S.C.B) (restrictLine (h.vertex i) q))
      (restrictLine (algebraMap p.S.A p.S.C.B) (restrictLine (h.vertex j) q)) := by
  rw [restrictLine_comp, restrictLine_comp]
  exact (show ∀ {f g : p.S.A →+* ↥C₀}, f = g → HEq (restrictLine f q) (restrictLine g q)
    from fun e => by cases e; rfl) (h.same_base i j)

/-- Choose a path in the parameter ring once. Every nominated frame
of every vertex uses the projection of this path for its second value. -/
theorem at_vertices [ConnectedSpace (PrimeSpectrum p.S.C.B)] (τ : completedAt v.base →+* ℂ) :
    let x := atParameter τ
      (show absoluteRing v.cHom z ⊓ absoluteRing v.cHom w ≤ absoluteRing v.cHom z from inf_le_left)
    let y := atParameter τ
      (show absoluteRing v.cHom z ⊓ absoluteRing v.cHom w ≤ absoluteRing v.cHom w from inf_le_right)
    ∀ (q : Line x y) (i : V) (t : Sol (x.comp (h.vertex i)) p.M.F.A), ∃! g : p.M.G,
      (∀ a, τ (eval v.cHom z (p.M.F.push g (p.marks i) a)) = t a) ∧
      (∀ a, τ (eval v.cHom w (p.M.F.push g (p.marks i) a)) =
        sol (restrictLine (h.vertex i) q) t a) := by
  intro x y q i
  have : IsDomain (Puiseux p.A qbar) := CompositeHeights.coreDomain p.A qbar
  exact (priced p i).at_path h.first h.first_ne h.last h.last_ne
    (ρ := h.vertex i) (fun _ => rfl) τ (restrictLine (h.vertex i) q)
    (restrictLine_sol (h.vertex i) x y q p.M.F.A)

end InsidePair
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
