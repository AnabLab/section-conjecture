import SectionConjecture.LogBound.TorusCovariance.Central

/-!
# Scalar commutation through jet transport

Pass the common change of index through the two factors in each of the
pinned Fourier frames and through the resulting truncated gate.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {c : s.Code} {i : s.Q} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)
  {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)

include hζ in
/-- Both frame factors commute with the very same label change.
The coordinates are allowed to be arbitrary series. -/
theorem series (u : (ZMod n)ˣ) (a : EndpointSeries s c i n) :
    (unitPerm p u).pmat ℂ⟦X⟧ * seriesFrame p ζ a =
      seriesFrame p ζ a * (unitPerm p u).pmat ℂ⟦X⟧ := by
  rw [seriesFrame, frameMatrix, ← mul_assoc,
    characters hζ (sheetAction p c i) (unitPerm p u) (fun _ => commute p u _),
    mul_assoc, characters hζ (translationAction p i) (unitPerm p u) (fun _ => commute p u _),
    ← mul_assoc]

include hζ in
/-- The central factor survives truncation, inversion and the
shift of Taylor centre. -/
theorem transition (D : ℕ) (u : (ZMod n)ˣ) (a b : EndpointSeries s c i n) :
    (permuteJets D (unitPerm p u)).val * transitionMatrix D p ζ a b =
      transitionMatrix D p ζ a b * (permuteJets D (unitPerm p u)).val :=
  transitionMatrix_relabel D p hζ hζ rfl rfl _ _ _
    (series p hζ u a) (series p hζ u b)

include hζ in
/-- The global scalar commutes with the actual transport unit.
No choice of a permutation of the jet order is involved. -/
theorem gate (D : ℕ) (u : (ZMod n)ˣ) (a b : EndpointRoots s c i n) :
    permuteJets D (unitPerm p u) * rootTransport D p ζ a b =
      rootTransport D p ζ a b * permuteJets D (unitPerm p u) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, rootTransport_val D p hζ]
  exact transition p hζ D u _ _

end
end SectionConjecture.LogBound.TorusCovariance
