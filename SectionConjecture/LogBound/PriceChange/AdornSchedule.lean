import SectionConjecture.LogBound.PriceChange.AdornGate
import SectionConjecture.LogBound.PriceChange.TerminalPieces
import SectionConjecture.LogBound.TorusCovariance.PortCopies

/-!
# Ordinary marked schedules on the prepared output

In pojunction 155–164 every step has one fresh Taylor register. Keep
that register first when adjoining the passive labels of the prepared
output, so the resulting gates still read the prescribed marked ports.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Circuit CAT Presentation Filter
open HodgeBounds RecoveryOrders
open scoped Alphabet Kronecker

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (r : RecoveryOrders G F S) {Y : Type} [PeriodBounds.Alphabet Y] {Q : SeedTable}
  (d : SeedPreparation Q Y) (n : ℕ)

local notation "Y₀" => Safe.post (F.page n Y)
local notation "Z₀" => Safe.post (ThermalInput.page F n (SeedPreparation.W d))
local notation "P₀" =>
  Safe.post (Reg.safe (ArithmeticPlans.modes (K r n) (SeedPreparation.pile d)) F.C.mood)
local notation "T₀" => Safe.post (table r n (Y × SeedPreparation.W d) (SeedPreparation.pile d))

/-- The active matrix comes first when the Taylor mode stays on the left. -/
theorem adornGate_mat_active (M : ThermalReg (F.b.env F.side F.price).thermalScale)
    (i : F.ι) (g : M ◇ Y₀ ⇝ M ◇ Y₀) :
    let e := (Equiv.prodAssoc (M i) (Y₀ i) ((Z₀ ◇ P₀) i)).trans
      ((Equiv.refl (M i)).prodCongr ((Equiv.prodAssoc (Y₀ i) (Z₀ i) (P₀ i)).symm.trans
        ((rowZip (pageLen F.B n) Y d.W i).prodCongr (Equiv.refl (P₀ i)))))
    (adornGate r d n M g).mat i =
      Matrix.reindex e e (g.mat i ⊗ₖ (1 : Matrix ((Z₀ ◇ P₀) i) ((Z₀ ◇ P₀) i) ℂ)) := by
  intro e
  rw [adornGate_mat]
  apply Matrix.ext
  intro u w
  obtain ⟨⟨x, z⟩, rfl⟩ := e.surjective u
  obtain ⟨⟨y, t⟩, rfl⟩ := e.surjective w
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_symm, Matrix.kronecker_apply]
  exact mul_comm _ _

open HodgeBounds.DiagramBounds PriceBounds ScalarSteps TerminalBudget
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance

variable {s : Shape} {N : ℕ}

omit [Digit] [OperatorBounds] [Stabilize] in
private theorem copy_mul {X Z T : Type} [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype T]
    (e : X × Z ≃ T) (A B : Matrix X X ℂ) :
    Matrix.reindex e e ((A * B) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      Matrix.reindex e e (A ⊗ₖ (1 : Matrix Z Z ℂ)) *
        Matrix.reindex e e (B ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  have eq := Matrix.mul_kronecker_mul A B (1 : Matrix Z Z ℂ) (1 : Matrix Z Z ℂ)
  rw [one_mul] at eq
  rw [eq]
  exact (Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm).symm

/-- Adding the passive registers commutes with inserting a fresh mode
and applying the next physical step. -/
theorem adornGate_follow {H J : ThermalReg (F.b.env F.side F.price).thermalScale}
    (g : H ◇ Y₀ ⇝ H ◇ Y₀) (h : J ◇ Y₀ ⇝ J ◇ Y₀) :
    adornGate r d n (J ◇ H) (Physical.follow g h) =
      Physical.follow (adornGate r d n H g) (adornGate r d n J h) := by
  apply MatrixIso.ext
  funext i
  rw [adornGate_mat_active, Physical.follow_mat, Physical.follow_mat,
    adornGate_mat_active, adornGate_mat_active, copy_mul]
  congr 1 <;> apply Matrix.ext <;> intro u w <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, mul_assoc] <;> rfl

section
variable [NeZero N] {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (m i : ℕ)
    {S' : Mask (Safe c.fuel.C.mood)} (t : RecoveryOrders G c.fuel S')
    {E : Type} {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s N} {q : Ordered μ o x} {a : ℕ}

local notation "V" => Safe.post (transportModes c orders m 0)
local notation "U" => Safe.post (c.fuel.page n Y)
local notation "W" => Safe.post (table t n (Y × SeedPreparation.W d) (SeedPreparation.pile d))
local notation "Z" => Safe.post (ThermalInput.page c.fuel n (SeedPreparation.W d))
local notation "P" =>
  Safe.post (Reg.safe (ArithmeticPlans.modes (K t n) (SeedPreparation.pile d)) c.fuel.C.mood)
local notation "pack₀" => Equiv.trans (Equiv.symm (Equiv.prodAssoc (U i) (Z i) (P i)))
  (Equiv.prodCongr (rowZip (pageLen c.fuel.B n) Y (SeedPreparation.W d) i) (Equiv.refl (P i)))

/-- Adorning the individual gates gives the adornment of the whole path,
with the tags still in their original order. -/
theorem adornGate_schedule (raw : E → V ◇ U ⇝ V ◇ U) (tags : Fin (a + 1) → E) :
    adornGate t d n (Safe.post (transportModes c orders m a))
        (Schedule.gate c orders m U raw tags) =
      Schedule.gate c orders m W (fun u => adornGate t d n V (raw u)) tags := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Schedule.gate, Schedule.gate]
    refine (adornGate_follow t d n (Schedule.gate c orders m U raw (Fin.tail tags))
      (raw (tags 0))).trans ?_
    exact congrArg (fun x => Physical.follow x (adornGate t d n V (raw (tags 0))))
      (ih (Fin.tail tags))

/-- The same tags and vertices give a marked schedule on the prepared output,
on either side, with the original Taylor width at every step. The hypothesis
`act` is precisely equivariance of the installed action for the row zip. -/
theorem adornGate_marked (p : GL s.Wire (ZMod N) →* Equiv.Perm (U i))
    (pc : GL s.Wire (ZMod N) →* Equiv.Perm (W i))
    (act : ∀ g x z, pc g (pack₀ (x, z)) = pack₀ (p g x, z))
    (raw : E → V ◇ U ⇝ V ◇ U) {arc : Bool} (l : Schedule E (Calendar.width orders m i) q a)
    (h : Schedule.Marked c orders m i U p raw arc l) :
    Schedule.Marked c orders m i W pc
      (fun u => adornGate t d n V (raw u)) arc l := by
  induction l with
  | first u =>
    rw [Schedule.Marked] at h ⊢
    rw [adornGate_mat_active, h]
    cases arc <;>
      exact (Route.port_copies p pc pack₀ act _ _ _ _ _ _).symm
  | next l u ih =>
    rw [Schedule.Marked] at h ⊢
    refine ⟨ih h.1, ?_⟩
    rw [adornGate_mat_active, h.2]
    cases arc <;>
      exact (Route.port_copies p pc pack₀ act _ _ _ _ _ _).symm

open VolumeComparison Puiseux Groups
variable {J K : Type} [Field K] [NumberField K] {e : J → ℕ+}

/-- The ordered fold of the issued prices is unchanged, before choosing
the evaluation port or the marking of the path (trchoice 65–107). -/
theorem adornPiece_schedule_cost
    (u : Fin (a + 1) → Piece K e (Fin (Calendar.width orders m i) × U i)) :
    (Schedule.fromPieces orders m i (fun j => adornPiece t d n V i (u j))).cost =
      (Schedule.fromPieces orders m i u).cost := by
  exact (Schedule.fromPieces_cost orders m i (X := W i)
    (fun j => adornPiece t d n V i (u j))).trans (Schedule.fromPieces_cost orders m i u).symm

/-- The issued steps on the prepared output read the extended product
at exactly the port used for the scalar gates. -/
theorem adornPiece_schedule_reads [Fintype J] (p : GL s.Wire (ZMod N) →* Equiv.Perm (U i))
    (pc : GL s.Wire (ZMod N) →* Equiv.Perm (W i))
    (act : ∀ g x z, pc g (pack₀ (x, z)) = pack₀ (p g x, z))
    (raw : E → V ◇ U ⇝ V ◇ U) {arc : Bool} (l : Schedule E (Calendar.width orders m i) q a)
    (h : Schedule.Marked c orders m i U p raw arc l)
    (u : Fin (a + 1) → Piece K e (Fin (Calendar.width orders m i) × U i))
    {v : Port J K .arch} (read : ∀ j, (u j).Reads v ((raw (l.tags j)).mat i)) :
    (Schedule.terminal c orders m i W pc l
      (l.partsOfPieces (fun j => adornPiece t d n V i (u j)))).Reads v
        ((adornGate t d n (Safe.post (transportModes c orders m a))
          (Schedule.gate c orders m U raw l.tags)).mat i) := by
  rw [adornGate_schedule]
  exact Schedule.terminal_reads_pieces orders m i c W _ l _
    (adornGate_marked d n c orders m i t p pc act raw l h)
    (fun j => adornPiece_reads t d n V i (read j))

end

end

end SectionConjecture.LogBound.PriceChange
