import SectionConjecture.LogBound.PlaneAnchor.MarkedLabels
import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane
import SectionConjecture.LogBound.PlaneAnchor.RayGeometry

/-!
# The returning points of the curve and line

Use exactly the labels of the marked pencil in trperiod, Lemma `lem:gen`.
The edge omitted from the graph rows is P. Its two endpoints are still
present in the two families of disks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open PlaneEquation

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x
local notation "src" => SFT.basePt pt

/-- The normalized point reached at the upper rim. -/
def upperEnd : Option G → r.I.C.pt pt
  | some (.inl (.inl i)) => (r.eo i ≫ r.I.r true).an pt src
  | some (.inl (.inr i)) => (r.ea i ≫ r.I.b).an pt src
  | some (.inr _) => r.I.Q.an pt src
  | none => r.I.P.an pt src

/-- Lower endpoints on the curve occur only at the self-nodes. -/
def selfEnd (i : {i // pencilSigns S i ≠ 1}) : r.I.C.pt pt :=
  match i with
  | ⟨.inl (.inl k), _⟩ => (r.eo k ≫ r.I.r false).an pt src
  | ⟨.inl (.inr _), h⟩ => False.elim (h rfl)
  | ⟨.inr _, h⟩ => False.elim (h rfl)

/-- The points on the joining line, with P retained. -/
def lineEnd : Option {i // pencilSigns S i = 1} → r.I.J.pt pt
  | some ⟨.inl (.inl _), h⟩ => False.elim (zero_ne_one (α := ℤ) h)
  | some ⟨.inl (.inr k), _⟩ => (r.ea k ≫ r.I.k).an pt src
  | some ⟨.inr _, _⟩ => r.I.jQ.an pt src
  | none => r.I.jP.an pt src

namespace CutLabels

variable (F : CutLabels r x)

theorem upper (i : Option G) :
    r.I.c.an pt (upperEnd r x i) = (r.I.branch true).an pt (F.nodes i) := by
  rw [F.branch]
  rcases i with _|((k|k)|k) <;> rfl

theorem lower_self (i : {i // pencilSigns S i ≠ 1}) :
    r.I.c.an pt (selfEnd r x i) = (r.I.branch false).an pt (F.nodes (some i.val)) := by
  rw [F.branch]
  rcases i with ⟨((k|k)|k), h⟩
  · rfl
  · exact (h rfl).elim
  · exact (h rfl).elim

theorem lower_line (i : Option {i // pencilSigns S i = 1}) :
    r.I.l.an pt (lineEnd r x i) =
      (r.I.branch false).an pt (F.nodes (i.map Subtype.val)) := by
  rw [F.branch]
  rcases i with _|⟨((k|k)|k), h⟩
  · rfl
  · exact (zero_ne_one (α := ℤ) h).elim
  · rfl
  · rfl

include F in
/-- Distinct labels have distinct affine centres. This gives disjoint
node windows before any radii or logarithms are chosen. -/
theorem distinct : Function.Injective (fun i : Option G =>
    (x (r.p.ψ (W.ν (treeIndex G i) 2)), x (r.p.ψ (W.ν (treeIndex G i) 0)))) := by
  intro i j h
  apply F.nodes.injective
  apply (r.I.i.isClosedEmbedding_pt pt).injective
  apply r.planeView_injective x
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only at h₁ h₂
  have a := CP.proj_of_rep (F.reps i)
  rw [h₁, h₂] at a
  exact a.symm.trans (CP.proj_of_rep (F.reps j))

end CutLabels
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
