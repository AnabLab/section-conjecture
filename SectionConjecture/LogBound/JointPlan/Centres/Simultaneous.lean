import SectionConjecture.LogBound.JointPlan.Centres.Extension

/-!
# Simultaneous frames at the central quotient

Lemma 17.1, proof of the common upper estimates, and §19.1.
The simultaneous bases below stop at the free output. In particular
there is no minor hypothesis for a relative logarithm matrix on
a zero-output restriction.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Equations.Jet
open scoped Matrix

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI}
  {a : Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H} {arc : Bool}

/-- A subspace spanned by a subset of the columns of a given basis. -/
def Adapted {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (V : Set (ι → ℂ)) : Prop :=
  ∃ J : Set ι, ∀ x, M *ᵥ x ∈ V ↔ ∀ j ∉ J, x j = 0

/-- Restrictions before imposing zero output. The scalar copy has
no moving or equation coordinates. On the full list keep all of P,
its constant line or zero, always with the whole fibre over P. -/
inductive Preliminary
  | full | constant | zero | scalar

/-- Subspaces in the original coordinates. The equation and scalar
input blocks can be set to zero separately. O is always free. -/
def Presentation.preliminary (e : Presentation a L R) (mode : Preliminary)
    (keepI keepC keepX keepN : Bool) : Set (ListIndex S → ℂ) :=
  {v | ∃ z P D I c x n o, v = e.vector z P D I c x n o ∧
    (match mode with
      | .full => True
      | .constant => ∃ t, P = Pi.single (DigitBlocks.origin h d) t
      | .zero => P = 0
      | .scalar => z = 0 ∧ P = 0 ∧ D = 0 ∧ I = 0) ∧
    (keepI = false → I = 0) ∧ (keepC = false → c = 0) ∧
    (keepX = false → x = 0) ∧ (keepN = false → n = 0)}

/-- An adapted basis, with bounds on it and its inverse. First
display the raw kernel. At the common centre display also the
preliminary restrictions, with the output still free. -/
def Simultaneous (e : Presentation a L R) (arc : Bool)
    (F : Tape ℂ (ListIndex S)) (B : ℝ) : Prop :=
  ∃ (d : ListIndex S → ℤ) (M : Matrix (ListIndex S) (ListIndex S) ℂ),
    Shows F d M ∧ (∀ j k, ‖M j k‖ ≤ B ∧ ‖M⁻¹ j k‖ ≤ B) ∧
    Adapted M (Set.range fun z => e.vector z 0 0 0 0 0 0 0) ∧
    (arc = false → ∀ mode i c x n, Adapted M (e.preliminary mode i c x n))

/-- A coefficient bound in ordinary displacement coordinates.
Only the coefficients strictly below the truncation order matter. -/
def JetBound {σ : Type} {i : ℕ} (B : ℝ) (x : Ambient.Space ℂ σ i) : Prop :=
  ∃ p, Ambient.proj ℂ σ i p = x ∧
    ∀ j : σ →₀ ℕ, j.degree < i → ‖p.coeff j‖ ≤ B

/-- Bounds for conversion of the ordinary matrices at the common
centre. These are imposed on the unrestricted jet algebra, before
any kernel or rank test. The scalar equation takes the Taylor
expansion of the output at `e.output` before `outputChange`, so the
logarithmic centres are bounded too (trrank 185–195, 220–227). -/
structure Conversion {b : Location A false} (e : Extension b) (B : ℝ) : Prop where
  input : ∀ j, ‖b.inputScale j‖ ≤ B ∧ ‖(b.inputScale j)⁻¹‖ ≤ B
  time : ‖b.theta‖ ≤ B ∧ ‖b.theta⁻¹‖ ≤ B
  output : ∀ j, ‖e.output j‖ ≤ B
  ramp : ∀ i, JetBound B (e.ramp i).val ∧ JetBound B (e.ramp i)⁻¹.val
  change : ∀ i x, JetBound 1 x →
    JetBound B (e.outputChange i x) ∧ JetBound B ((e.outputChange i).symm x)

/-- A cut on the uncentred columns of the original presentation. -/
def cutoff {ι : Type} (m : ι → ℝ) (r : ℝ) : Set (ι → ℂ) :=
  {v | ∀ j, r < m j → v j = 0}

/-- All three filtrations of the central subquotient and the lengths
before charging any row. The same presentation and marker vector
are used for both the kernel and the quotient. -/
structure CentralFlags (e : Presentation a L R) {b : Location A arc}
    (E : Extension b) (f : Display S) (energy : ℝ) (m : L.α → ℝ) : Prop where
  active : ∀ r P D I c x n o,
    e.image (f.active r) P D I c x n o ↔ E.active r P D I c x n o
  dormant : ∀ r P D I c x n o,
    e.image (f.dormant r) P D I c x n o ↔ E.dormant r P D I c x n o
  markers : ∀ r P D I c x n o,
    e.image (cutoff f.marker r) P D I c x n o ↔ Extension.markers A energy r P D I c x n o
  kernel : ∀ r z, e.vector z 0 0 0 0 0 0 0 ∈ cutoff f.marker r ↔ z ∈ cutoff m r
  /-- The literal scalar sublist carries the same flags: with the
  omitted inputs zero the output jet equations agree (trrank 74–99,
  `lem:inclusion` in trrank 395–419). The converse is `active` at `z = 0`. -/
  scalarActive : ∀ r c x n o, E.active r 0 0 0 c x n o → e.vector 0 0 0 0 c x n o ∈ f.active r
  scalarDormant : ∀ r c x n o, E.dormant r 0 0 0 c x n o → e.vector 0 0 0 0 c x n o ∈ f.dormant r
  activeFrame : Simultaneous e arc f.active f.activeBound
  dormantFrame : Simultaneous e arc f.dormant f.dormantBound
  lengths : ∀ r η, (f.lengths r η) .eta = η ∧
    A.Lengths r energy (e.rawLength f m r η) (f.lengths r η)

namespace CentralFlags

variable {e : Presentation a L R} {b : Location A arc} {E : Extension b} {f : Display S}
  {energy : ℝ} {m : L.α → ℝ}

/-- On the literal scalar sublist the active flag is read without
choosing a kernel coordinate. -/
theorem scalar_active_iff (g : CentralFlags e E f energy m) (r : ℤ) (c : ℂ)
    (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    e.vector 0 0 0 0 c x n o ∈ f.active r ↔ E.active r 0 0 0 c x n o :=
  ⟨fun h => (g.active r 0 0 0 c x n o).1 ⟨0, h⟩, g.scalarActive r c x n o⟩

/-- The same for the dormant flag. -/
theorem scalar_dormant_iff (g : CentralFlags e E f energy m) (r : ℤ) (c : ℂ)
    (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    e.vector 0 0 0 0 c x n o ∈ f.dormant r ↔ E.dormant r 0 0 0 c x n o :=
  ⟨fun h => (g.dormant r 0 0 0 c x n o).1 ⟨0, h⟩, g.scalarDormant r c x n o⟩

end CentralFlags

end
end SectionConjecture.LogBound.JointPlan.Centres
