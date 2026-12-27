import SectionConjecture.LogBound.LeafLinks.PairedPlacement

/-!
# All the letters of a placed pair at one window

Trmean 53–88 and trwindow 209–221. Each placement address contains a
word of arbitrary length. Intersect the events of the moving leaves and
use the preparation identity on that same event for every shear word.
The two signs can then read the same units, ports and coefficient field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter OAI.Analysis.MatrixNorm OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Schanuel Presentation Circuit ShiftedLattice Window
open HodgeBounds.FourierGates FullRows PlacementMean ArchProducts OperandLetters OperandSheets
open scoped Classical

variable {α : Type} {W : Env α} {X Y : ThermalReg W.thermalScale}
    {P : ℕ} [NeZero P] {m : α → ℕ} [∀ i, NeZero (m i)]
    (B : Design) (A : ∀ l, Fin (B.g l) → ThermalReg W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (A l j i))

section Page

variable (π : ∀ l i, X i ≃ ∀ j, A l j i) (U : B.I → beltP P m ◇ X ⇝ beltP P m ◇ X)
    (i : α) {J K : Type} [Fintype J] [Field K] [NumberField K] {Z : PortLayout}
    (a : Placement B Z J K) (p : Port J K .arch)
    (rel : (beltP P m ◇ (X ◇ ampR X B.q)) i ≃ Z.port)

local notation "act₀" => (Sum.elim U (fun _ : B.J => idG))
local notation "V" => templatesGate act₀ (fun l => shearGate (π l) (cf l)) B.q

/-- On one page only the moving inputs need analytic readings.
The three conclusions are the letter hypotheses of both signed windows. -/
theorem copies_eval_at
    (hp : ∀ l r, a.prep l r = rel.permCongr (templatesPorts π cf B.q (l, some r) i))
    (hu : ∀ l, AbsoluteGate p.σ p.z (a.motion l) ∧
      (invG assocG ⨟ (U l ⨷ idG) ⨟ assocG : beltP P m ◇ (X ◇ ampR X B.q) ⇝ _).mat i =
        (p.evalM (a.motion l).val).submatrix rel rel) :
    (∀ b, p.Absolute (a.gates b).val) ∧ (∀ b, p.Absolute (a.gates b).inv) ∧
    (∀ b, (B.copies idG (V) b).mat i = (p.evalM (a.gates b).val).submatrix rel rel) := by
  have leaf (l : B.I ⊕ B.J) : AbsoluteGate p.σ p.z (a.leaf l) ∧
      (invG assocG ⨟ (act₀ l ⨷ idG) ⨟ assocG : beltP P m ◇ (X ◇ ampR X B.q) ⇝ _).mat i =
        (p.evalM (a.leaf l).val).submatrix rel rel := by
    cases l with
    | inl l => exact hu l
    | inr l =>
      refine ⟨AbsoluteGate.one, ?_⟩
      rw [Sum.elim_inr, par_id_id, id_seq, inv_seq_self]
      exact (evalM_one_submatrix p rel).symm
  have address (l : B.I ⊕ B.J) (r : Slot B.q × List Bool) :
      AbsoluteGate p.σ p.z (a.gates (letter (l, some r))) ∧
      ((V) (l, some r)).mat i =
        (p.evalM (a.gates (letter (l, some r))).val).submatrix rel rel := by
    obtain ⟨ha, he⟩ := leaf l
    rw [Placement.placed]
    refine ⟨ha.mul (.perm _), ?_⟩
    rw [templatesGate_shear, evalM_mul_perm _ _ _ _ ha.1, ← he, hp]
    have h : ∀ w : Equiv.Perm _, rel.trans ((rel.permCongr w).trans rel.symm) = w :=
      fun w => Equiv.ext fun _ => by simp [Equiv.permCongr_apply]
    rw [h]
  have all (b : B.α) : AbsoluteGate p.σ p.z (a.gates b) ∧
      (B.copies idG (V) b).mat i = (p.evalM (a.gates b).val).submatrix rel rel := by
    rcases b with ⟨j, r⟩ | ⟨j, r⟩ | _
    · exact address (.inl j) r
    · exact address (.inr j) r
    · exact ⟨AbsoluteGate.one, (evalM_one_submatrix p rel).symm⟩
  exact ⟨fun b => (all b).1.1, fun b => (all b).1.2, fun b => (all b).2⟩

end Page

section Pair

variable (π : ∀ l i, (X ◇ Y) i ≃ ∀ j, A l j i)
    (M : B.I → beltP P m ◇ X ⇝ beltP P m ◇ X) (N : B.I → Y ⇝ Y)
    {I L J F G K X' Y' : α → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (L i)] [∀ i, Fintype (J i)] [∀ i, Field (F i)] [∀ i, Field (G i)]
    [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fintype (X' i)] [∀ i, DecidableEq (X' i)]
    [∀ i, Fintype (Y' i)] [∀ i, DecidableEq (Y' i)]
    {Z : α → PortLayout} (a : ∀ i, Placement B (Z i) (J i) (K i))
    (rel : ∀ i, (beltP P m ◇ ((X ◇ Y) ◇ ampR (X ◇ Y) B.q)) i ≃ (Z i).port)
    (r : ∀ i, X i ≃ X' i) (t : ∀ i, Y i ≃ Y' i) (js jc : ∀ i, I i)
    (φ : ∀ i, F i →+* qbar) (χ : ∀ i, G i →+* qbar) (ι : ∀ i, K i →+* qbar)
    (ψ : ∀ i, I i ↪ J i) (ξ : ∀ i, L i ↪ J i)
    (g : ∀ i, B.I → Air (I i) (F i) (X' i)) (h : ∀ i, B.I → Air (L i) (G i) (Y' i))
    (σ : α → qbar →+* ℂ) (p : ∀ i, Port (J i) (K i) .arch)
    (q : ∀ i, Port (I i) (F i) .arch) (q' : ∀ i, Port (L i) (G i) .arch)

local notation "belt₀" => (dftGate (fun i => P * m i) ⨷ idG :
  beltP P m ◇ (X ◇ Y) ⇝ beltP P m ◇ (X ◇ Y))
local notation "U" => (fun l => invG belt₀ ⨟ pairedGate (M l) (N l) ⨟ belt₀)
local notation "V" => templatesGate (Sum.elim U (fun _ : B.J => idG))
  (fun l => shearGate (π l) (cf l)) B.q

/-- A single event for all letters and both directions, even when the
variable types and number fields change from page to page. For
`pairedPlacement` the preparation equation is definitional and the
coefficient equation follows from `Stored.upU_downU`. -/
theorem paired_copies_simultaneous [Finite B.I]
    (hj : ∀ᶠ i in W.U, js i ≠ jc i)
    (hp : ∀ᶠ i in W.U, (p i).σ = (σ i).comp (ι i))
    (hq : ∀ᶠ i in W.U, q i = ⟨(σ i).comp (φ i), (p i).z ∘ ψ i⟩)
    (hq' : ∀ᶠ i in W.U, q' i = ⟨(σ i).comp (χ i), (p i).z ∘ ξ i⟩)
    (hprep : ∀ᶠ i in W.U, ∀ l u, (a i).prep l u =
      (rel i).permCongr (templatesPorts π cf B.q (l, some u) i))
    (hu : ∀ l, ∀ᶠ i in W.U, upU (ι i) ((a i).motion l) =
      jointPump (P * m i) (r i) (t i) (js i) (jc i) (rel i)
        (φ i) (χ i) (ψ i) (ξ i) (g i l) (h i l))
    (hg : ∀ l, ∀ᶠ i in W.U, (q i).Absolute (g i l).val ∧ (q i).Absolute (g i l).inv)
    (hh : ∀ l, ∀ᶠ i in W.U, (q' i).Absolute (h i l).val ∧ (q' i).Absolute (h i l).inv)
    (hm : ∀ l, ∀ᶠ i in W.U, (M l).mat i = rowBlockDiagonal fun j : Fin (P * m i) =>
      ((samplePort (P * m i) (js i) (jc i) (q i) j).evalM (g i l).val).submatrix (r i) (r i))
    (hn : ∀ l, ∀ᶠ i in W.U, (N l).mat i = ((q' i).evalM (h i l).val).submatrix (t i) (t i)) :
    ∀ᶠ i in W.U, (∀ b, (p i).Absolute ((a i).gates b).val) ∧
      (∀ b, (p i).Absolute ((a i).gates b).inv) ∧
      (∀ b, (B.copies idG (V) b).mat i =
        ((p i).evalM ((a i).gates b).val).submatrix (rel i) (rel i)) := by
  filter_upwards [hj, hp, hq, hq', hprep, eventually_all.mpr hu, eventually_all.mpr hg,
    eventually_all.mpr hh, eventually_all.mpr hm, eventually_all.mpr hn] with
    i hji hpi hqi hqi' prep u g₀ h₀ m₀ n₀
  refine copies_eval_at B A cf π U i (a i) (p i) (rel i) prep fun l => ?_
  rw [paired_conj]
  exact jointPump_eval (W := W) (X := X) (Y := Y) (A := ampR (X ◇ Y) B.q)
    (fun i => P * m i) (M l) (N l) i (r i) (t i) (rel i) hji (φ i) (χ i) (ψ i) (ξ i)
    (g i l) (h i l) (ι i) (σ i) hpi hqi hqi' (u l) (g₀ l) (h₀ l) (m₀ l) (n₀ l)

end Pair

end
end SectionConjecture.LogBound.LeafLinks
