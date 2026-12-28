import SectionConjecture.LogBound.JointPlan.Centres.MovingRelabel
import SectionConjecture.LogBound.MarkedCharts.NamedFibre

/-!
# The moving comparison on the repeated named system

Trmark 338–419 and basischange. Use one entry per system in each
tuple. Form the relative comparison on the primal lattice, repeating
the same block wherever that system occurs. Transport the resulting
matrix to the actual moving wires in the original order. All
coordinates in the proof are on the unreduced band.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.JointPlan.ProbeProducts
open OAI.AlgebraicGeometry.ZilberPink Grid
open OAI.NumberTheory.Transcendence PeriodBounds DigitWindows Matrix Groups
variable {I : Type} [Fintype I] [DecidableEq I] (K : Region)

/-- Read the matrix of the relative primal change from the action
on single character columns. The order of the indices is reversed. -/
theorem relative_entry (u v : AddAut (Columns I K)) (i j : I) :
    ((primalFrame K u)⁻¹ * primalFrame K v).val i j =
      (u.symm.trans v) (Pi.single i 1) j := by
  have he := frameLabels_change K (primalFrame K u) (primalFrame K v)
  rw [frameLabels_primal, frameLabels_primal] at he
  rw [he, frameLabels, contraAdd_apply, contra_eq, inv_inv, mv_eq_mulVec, mulVec_single_one]
  rfl

/-- Pack a direct sum in the original occurrence order. It suffices
to know the relative change on each summand, even if a system occurs
repeatedly or some summands are empty. -/
theorem relative_blocks {D : Type} [DecidableEq D] {J : D → Type}
    [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (e : I ≃ Σ d, J d) (u v : AddAut (Columns I K))
    (R : ∀ d, GL (J d) (Word K))
    (h : ∀ (l : Columns I K) d j,
      (u.symm.trans v) l (e.symm ⟨d, j⟩) =
        frameLabels K (R d) (fun i => l (e.symm ⟨d, i⟩)) j) :
    ((primalFrame K u)⁻¹ * primalFrame K v).val =
      (blockDiagonal' (fun d => (R d).val)).submatrix e e := by
  ext i j
  obtain ⟨⟨c, i⟩, rfl⟩ := e.symm.surjective i
  obtain ⟨⟨d, j⟩, rfl⟩ := e.symm.surjective j
  rw [submatrix_apply, e.apply_symm_apply, e.apply_symm_apply, relative_entry, h]
  by_cases hcd : c = d
  · subst c
    have he : (fun t : J d => (Pi.single (e.symm ⟨d, i⟩) 1 : Columns I K) (e.symm ⟨d, t⟩)) =
        (Pi.single i 1 : Columns (J d) K) := by
      funext t
      simp [Pi.single_apply]
    rw [he, blockDiagonal'_apply_eq, frameLabels, contraAdd_apply, contra_eq, inv_inv,
      mv_eq_mulVec, mulVec_single_one]
    rfl
  · have he : (fun t : J d => (Pi.single (e.symm ⟨c, i⟩) 1 : Columns I K) (e.symm ⟨d, t⟩)) = 0 := by
      funext t
      refine Pi.single_eq_of_ne ?_ _
      exact fun q => hcd (congrArg Sigma.fst (e.symm.injective q)).symm
    rw [he, map_zero, blockDiagonal'_apply_ne _ i j hcd]
    rfl

end SectionConjecture.LogBound.JointPlan.ProbeProducts

noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Sources

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Nonstandard Grid ValuedLattice DigitWindows Groups Matrix
open scoped Alphabet
open PadicSchanuel MarkedWires TorusCharts.LevelMarkings
open JointPlan.ProbeProducts

attribute [local instance] SystemNames.finite SystemNames.decidable

variable {U J : Type} [CommRing U] [ConnectedSpace (PrimeSpectrum U)]
    {A : J → Type} [∀ j, CommRing (A j)] [∀ j, Algebra U (A j)]
    {x y : U →+* ℂ} {l : ℕ} {K : Region} {Z : Systems}
    {S : Polylogarithm.Shape} {z : S.Q → ℂˣ}
    (s : Sources A x y Z S z l) (hl : K.len ≤ l) (f g : Frames A y)

private theorem reordered {I J : Type} (e : I ≃ J) (k : Region)
    (p q : AddAut (J → Word k)) (v : I → Word k) (j : J) :
    let a := (LinearEquiv.piCongrLeft (Word k) (fun _ => Word k) e).toAddEquiv
    ((a.trans (p.trans a.symm)).symm.trans (a.trans (q.trans a.symm))) v (e.symm j) =
      q (p.symm (fun i => v (e.symm i))) j := by
  intro a
  change a.symm (q (a (a.symm (p.symm (a v))))) (e.symm j) = _
  rw [a.apply_symm_apply]
  have h : a v = fun i => v (e.symm i) := by
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ => Word k) e v _
  change q (p.symm (a v)) (e (e.symm j)) = _
  rw [h, e.apply_symm_apply]

/-- Every occurrence reads the very same two entries of its named
system in the two tuples. The raw primal matrix is obtained by
dualizing the label entries before reassembling the original order. -/
theorem relative [DecidableEq s.positions] :
    ((primalFrame K (s.moving hl f))⁻¹ * primalFrame K (s.moving hl g)).val =
      (blockDiagonal' (fun d => (glDual ((s.raw.value s.path f hl (s.useAt d))⁻¹ *
        s.raw.value s.path g hl (s.useAt d))).val)).submatrix s.order s.order := by
  refine relative_blocks K s.order _ _
    (fun d => glDual ((s.raw.value s.path f hl (s.useAt d))⁻¹ *
      s.raw.value s.path g hl (s.useAt d))) ?_
  intro v d j
  rw [← primalFrame_relative, ← frameLabels_change, frameLabels_primal, frameLabels_primal]
  exact reordered s.order K (s.raw.columns s.path f hl s.useAt)
    (s.raw.columns s.path g hl s.useAt) v ⟨d, j⟩

open Transport NominatedFrames

/-- The comparison at every occurrence follows by reducing the
one integral transport of the smooth family. Each system named
more than once has only one pair of matrix entries. -/
theorem relative_sail [DecidableEq s.positions] (X : Smooth Z.moving.α)
    (u : ∀ n, GL (s.raw.size n) ℤ_[2])
    (pair : ∀ n, glDual ((s.raw.value s.path f hl n)⁻¹ * s.raw.value s.path g hl n) =
      reduceP K (u n))
    (blocks : X.moveZ.val = (blockDiagonal' (fun d => (u (s.useAt d)).val)).submatrix
      s.order s.order) :
    (primalFrame K (s.moving hl f))⁻¹ * primalFrame K (s.moving hl g) =
      reduceP K X.moveZ := by
  apply Units.ext
  rw [s.relative hl f g]
  change _ = X.moveZ.val.map (PadicInt.toZModPow K.len)
  rw [blocks]
  change _ = ((blockDiagonal' (fun d => (u (s.useAt d)).val)).map
    (PadicInt.toZModPow K.len)).submatrix s.order s.order
  rw [blockDiagonal'_map _ _ (map_zero _)]
  simp only [pair]
  rfl

variable {G : Type} [AddCommGroup G] {Y : G} {h d : ℕ}
    {I : Type} {d₀ : ℕ}
    (b : RegisterMatch.Layout Z S I d₀) (D : Ingress Z K h d)
    (r : NominatedFrames.Chart Z K h S Y z)
    (p : Frames A y → PathCoordinates.Mark h (2 ^ l) Y)

/-- The doubled moving wire read at the actual named tuple g.
Only the nomination uses f. The path and torus outputs retain
the original data of the tuple. -/
theorem moving_sail [DecidableEq s.positions] {n : ℕ} (e : S.Y ≃ Fin n)
    (hr : r.moving = s.moving hl f)
    (X : Smooth Z.moving.α) (u : ∀ n, GL (s.raw.size n) ℤ_[2])
    (pair : ∀ n, glDual ((s.raw.value s.path f hl n)⁻¹ * s.raw.value s.path g hl n) =
      reduceP K (u n))
    (blocks : X.moveZ.val = (blockDiagonal' (fun d => (u (s.useAt d)).val)).submatrix
      s.order s.order) :
    (s.fibre hl b D r p e).moving g = renameP K X.moveZ⁻¹ := by
  apply JointPlan.Centres.MarkedFibre.moving_of_level
  change (primalFrame K r.moving)⁻¹ * primalFrame K (s.moving hl g) = _
  rw [hr]
  exact s.relative_sail hl f g X u pair blocks

end SectionConjecture.LogBound.MarkedCharts.Sources
end
