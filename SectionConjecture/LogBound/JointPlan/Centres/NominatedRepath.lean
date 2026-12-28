import SectionConjecture.LogBound.JointPlan.Centres.NominatedGraph

/-!
# Replacing the path roots in a nominated comparison

Use the division markings to read the arithmetic matrix first. Change
the path on either side afterwards. Neither the raw frames nor the
copied torus block change. The two path substitutions have unit Tate
generator, so the original ratio still acts exactly once.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires FlagChanges ShortTranslations PadicSchanuel

variable {Z : Systems} {S : Polylogarithm.Shape} {A L : Type}
    [AddCommGroup A] [Field L] {Y : A} {y : S.Q → Lˣ} {h d : ℕ} {J : Type}

namespace NominatedFrames

variable {K : Region}

/-- Apply the new path coordinates only on the polynomial quotient. -/
def repath (U : Ingress Z K h d) (F : ShortTranslations.Frame h K.len) : Ingress Z K h d where
  allowed := U.allowed
  poly := (F.act d).toAddMonoidHom.comp U.poly
  coeff := U.coeff
  onto := (F.act d).surjective.comp U.onto

set_option maxHeartbeats 400000 in
/-- The nominated view commutes with independent changes of the two paths. -/
theorem view_repath (E : Z.duplicate.α ≃ J × S.Pin) (U : Ingress Z K h d)
    (r a : Chart Z K h S Y y) (p q : PathCoordinates.Mark h (2 ^ K.len) Y) :
    repath (view E U r a) (a.path.frame q 1 S.D) =
      view E (repath U (r.path.frame p 1 S.D)) {r with path := p} {a with path := q} := by
  refine view_of_actions E (repath U (r.path.frame p 1 S.D))
    (repath (view E U r a) (a.path.frame q 1 S.D))
    {r with path := p} {a with path := q} (fun _ => Iff.rfl) ?_ (fun _ => rfl)
  intro x
  let z := U.poly (pull U r a x)
  change (a.path.frame q 1 S.D).act d
      ((r.path.frame a.path (r.torus.ratio a.torus) S.D).act d z) =
    (p.frame q (r.torus.ratio a.torus) S.D).act d ((r.path.frame p 1 S.D).act d z)
  rw [PathCoordinates.Mark.through, PathCoordinates.Mark.through, mul_one, one_mul]

end NominatedFrames

namespace JointPlan.Centres.Restriction.Basis

open NominatedFrames

variable {W : FI} {R : ℕ} {u : Restriction W h d R}
    (b : u.Basis) (K : Region) (t : u.Basis) (I X O : FI)

private theorem same_poly {T : Systems} {B : AddSubgroup (Columns T.moving.α K)}
    {P Q : B →+ Ranks.Block h d K.len} {C : B →+ Columns T.duplicate.α K}
    {hp : Function.Surjective P} {hq : Function.Surjective Q} (eq : ∀ x, P x = Q x) :
    (⟨B, P, C, hp⟩ : Ingress T K h d) = ⟨B, Q, C, hq⟩ := by
  have he : P = Q := AddMonoidHom.ext eq
  subst Q
  rfl

theorem repath_ingress (m : PathCoordinates.Mark h (2 ^ K.len) Y) (F : ShortTranslations.Frame h K.len) :
    repath (b.ingress K I X O (m.frame m 1 0)) F = b.ingress K I X O F := by
  apply same_poly K
  intro x
  let z := fromMonomial (Word K) h d (fun j => (b.coords K).symm x (.inr (.inl j)))
  change F.act d ((m.frame m 1 0).act d z) = F.act d z
  rw [m.unchanged]

set_option maxHeartbeats 400000 in
/-- Apply directly to the last equality of `DisplayColumns.on_tilt_route`.
Both new markings may use arbitrary cycle bases. -/
theorem nominated_repath (E : Coeff h d R ≃ J × S.Pin)
    (r a : Chart (systems W h d R I X O) K h S Y y)
    (read : t.ingress K I X O (a.path.frame a.path 1 0) =
      view E (b.ingress K I X O (r.path.frame r.path 1 0)) r a)
    (p q : PathCoordinates.Mark h (2 ^ K.len) Y) :
    t.ingress K I X O (a.path.frame q 1 S.D) =
      view E (b.ingress K I X O (r.path.frame p 1 S.D))
        {r with path := p} {a with path := q} := by
  have eq := view_repath E (b.ingress K I X O (r.path.frame r.path 1 0)) r a p q
  rw [← read, repath_ingress, repath_ingress] at eq
  exact eq

end JointPlan.Centres.Restriction.Basis

end SectionConjecture.LogBound
