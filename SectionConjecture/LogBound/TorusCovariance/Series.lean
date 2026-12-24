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

variable {u : Perm m} (hu : ∀ g, u * p g = p g * u)

include hζ hu in
/-- Both frame factors commute with the very same label change.
The coordinates are allowed to be arbitrary series. -/
theorem series (a : EndpointSeries s c i n) :
    u.pmat ℂ⟦X⟧ * seriesFrame p ζ a =
      seriesFrame p ζ a * u.pmat ℂ⟦X⟧ := by
  rw [seriesFrame, frameMatrix, ← mul_assoc,
    characters hζ (sheetAction p c i) u (fun _ => hu _),
    mul_assoc, characters hζ (translationAction p i) u (fun _ => hu _),
    ← mul_assoc]

include hζ hu in
/-- The central factor survives truncation, inversion and the
shift of Taylor centre. -/
theorem transition (D : ℕ) (a b : EndpointSeries s c i n) :
    (permuteJets D u).val * transitionMatrix D p ζ a b =
      transitionMatrix D p ζ a b * (permuteJets D u).val :=
  transitionMatrix_relabel D p hζ hζ rfl rfl _ _ _
    (series p hζ hu a) (series p hζ hu b)

include hζ hu in
/-- Any such permutation commutes with the actual transport unit.
No choice of a permutation of the jet order is involved. -/
theorem central_gate (D : ℕ) (a b : EndpointRoots s c i n) :
    permuteJets D u * rootTransport D p ζ a b =
      rootTransport D p ζ a b * permuteJets D u := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, rootTransport_val D p hζ]
  exact transition p hζ hu D _ _

include hζ in
/-- The unit giving the original Tate weight commutes with
the transport in every mode. -/
theorem gate (D : ℕ) (w : (ZMod n)ˣ) (a b : EndpointRoots s c i n) :
    permuteJets D (unitPerm p w) * rootTransport D p ζ a b =
      rootTransport D p ζ a b * permuteJets D (unitPerm p w) :=
  central_gate p hζ (commute p w) D a b

end
end SectionConjecture.LogBound.TorusCovariance
