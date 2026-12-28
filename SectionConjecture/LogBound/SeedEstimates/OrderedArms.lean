import SectionConjecture.LogBound.SeedEstimates.FormulaCap
import SectionConjecture.LogBound.SeedEstimates.WalkReturn
import SectionConjecture.LogBound.GeneratingLine.Projections

/-!
# The two arms of the ordered model at every marked endpoint

Trmark 155–174, 187–220 and 249–267. Start with the actual projections
on the chosen connected component. At each endpoint use the marks of
these very passes on the two factors, retaining the common source.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix GeneratingLine
open scoped unitInterval Real

variable {n : Type} [Fintype n] [DecidableEq n] {F : SeedFamily n} (a₁ a₂ : Arc F.B)
    {L : IntermediateField ℚ ℂ} {c v : Option F.ι ⊕ Option F.ι → L}
    (Q : Formula c v)

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)
local notation "Idx" => Option F.ι ⊕ Option F.ι

/-- Which half of a paired coordinate tuple is used in a given leg. -/
def side : ∀ j, Option ((O).t j).ι → Idx
  | .inl () => Sum.inl
  | .inr () => Sum.inr

section Ordered
variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {J : Hall} {C : Cage J} {hF : L ≤ J.E} {b : Option F.ι ⊕ Option F.ι → J.A}
    (D : GeneratingLine.Projections F.B C Q b hF)
    (p : J.A →+* E.A) (m : C.W.A →+* W) (d : ℕ+)
    (passive : ∀ z, m (algebraMap J.A C.B z) = E.loc (p z))
    (root : m C.w = E.loc (E.t ^ d.val))

def arms (D : Projections F.B C Q b hF) : ∀ j, Pass C.W ((O).B j).U
  | .inl () => D.left
  | .inr () => D.right

theorem armField (D : Projections F.B C Q b hF) : ∀ j, ((O).t j).E ≤ J.E
  | .inl () => D.baseLeft.le
  | .inr () => D.baseRight.le

include passive root in
theorem issued_pair
    (bl : b (.inl none) = 0) (br : b (.inr none) = 0)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∀ j, Q.Issued b ((O).B j) (armField a₁ a₂ Q D j) hF d p m
      (side a₁ a₂ j) (arms a₁ a₂ Q D j) := by
  have den (x : C.W.Pt) : Polynomial.aeval (x C.w) Q.D ≠ 0 :=
    ((D.domain _ _).mp (C.pt_clear x)).2.1
  have start (l : MarkedSystems.Hom J F.B.D) (t : F.ι → J.A)
      (eq : ∀ i, l.ψ (F.B.face.X i) = t i) (s : J.Pt) :
      splice (fun i => s (t i)) 0 ∈ F.B.good := by
    apply (F.B.good_face _).mp
    have coords : F.B.face.coord (l.pt s) = fun i => s (t i) := by
      funext i
      change s (l.ψ (F.B.face.X i)) = _
      rw [eq]
    exact coords ▸ F.B.face.good_coord (l.pt s)
  rintro (⟨⟩|⟨⟩)
  · exact Q.issued b F.B D.baseLeft.le hF d p m passive root Sum.inl D.left
      (fun x => (D.reads x).1) den (start D.baseLeft _ D.baseLeft_eq) bl vl sl
  · exact Q.issued b F.B D.baseRight.le hF d p m passive root Sum.inr D.right
      (fun x => (D.reads x).2) den (start D.baseRight _ D.baseRight_eq) br vr sr

end Ordered

include a₁ a₂ in
/-- The first two arcs specify a fixed template. The radius works
simultaneously for all base marks and directions of the same pair. -/
theorem ordered_caps_all (K : Set (Idx → ℂ)) (compact : IsCompact K)
    (left : ∀ b ∈ K, (fun i => b (.inl (some i))) ∈ F.B.face.good)
    (right : ∀ b ∈ K, (fun i => b (.inr (some i))) ∈ F.B.face.good)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ l₁ l₂ : Arc F.B,
    ∀ {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
      {J : Hall} {C : Cage J} {hF : L ≤ J.E} {b : Option F.ι ⊕ Option F.ι → J.A}
      (D : Projections F.B C Q b hF) (p : J.A →+* E.A) (m : C.W.A →+* W) (d : ℕ+),
      b (.inl none) = 0 → b (.inr none) = 0 →
      (∀ z, m (algebraMap J.A C.B z) = E.loc (p z)) → m C.w = E.loc (E.t ^ d.val) →
    ∃ A : ∀ j, Arm E ((VariationTuple.join (F.limb l₁) (F.limb l₂)).B j) d,
      m.comp D.left.ψ = (A (.inl ())).sq.openMap ∧
      m.comp D.right.ψ = (A (.inr ())).sq.openMap ∧
    ∀ {φ s τ} (f : (VariationTuple.join (F.limb l₁) (F.limb l₂)).RayLift φ s τ)
      {a : Ray E.A} {x : R →+* ℂ} {u : W →+* ℂ},
      E.Runs a x u → (∀ t, a.point t E.t ≠ 0 → a.z t = rayLog τ t / d.val) →
      (∀ t : I, t ≠ 0 → a.point t E.t ≠ 0) → ‖Puiseux.q τ‖ ≤ r →
      (∀ t, (a.point t).comp (p.comp (algebraMap J.E J.A)) = algebraMap J.E ℂ) →
      (∀ t, a.point t ∘ p ∘ b ∈ K) →
      (∀ t i, a.point t (p (b (.inl (some i)))) = l₁.line φ s t i) →
      (∀ t i, a.point t (p (b (.inr (some i)))) = l₂.line φ s t i) →
      Clear f (onRay A a) r ∧
      AlongCap E f (onRay A a) (Puiseux.q τ) x a (fun j => (A j).sq) d ∧
      ∀ y : C.W.Mark, u.comp m = (C.W.loc y).toRingHom →
      ∃ endpt : End f (onRay A a) (Puiseux.q τ),
        endpt.mark = across l₁ l₂ D.left D.right y := by
  obtain ⟨r, pos, disks⟩ := arm_disks Q (O) (side a₁ a₂) K compact (by
    rintro b hb (⟨⟩|⟨⟩)
    · exact left b hb
    · exact right b hb)
  refine ⟨r, pos, ?_⟩
  intro l₁ l₂ R W _ _ E J C hF b D p m d bl br passive root
  obtain ⟨A, maps, run⟩ := formula_cap_at Q (VariationTuple.join (F.limb l₁) (F.limb l₂))
    (side l₁ l₂) (K := K) (r := r) (by
      rintro (⟨⟩|⟨⟩)
      · exact disks (.inl ())
      · exact disks (.inr ()))
    (armField l₁ l₂ Q D) hF b p m d (arms l₁ l₂ Q D)
    (issued_pair l₁ l₂ Q D p m d passive root bl br vl vr sl sr)
  have l : m.comp D.left.ψ = (A (.inl ())).sq.openMap := (maps (.inl ())).symm
  have r' : m.comp D.right.ψ = (A (.inr ())).sq.openMap := (maps (.inr ())).symm
  refine ⟨A, l, r', ?_⟩
  intro φ s τ f a x u h log nz small k mem ls rs
  obtain ⟨clear, cap⟩ := run f h log nz small k mem (by
    rintro (⟨⟩|⟨⟩)
    · exact ls
    · exact rs)
  refine ⟨clear, cap, fun y hy => ?_⟩
  exact ⟨cap.at_mark h clear small (across l₁ l₂ D.left D.right y)
    (across_loc (a₁ := l₁) (a₂ := l₂) (sq := fun j => (A j).sq)
      (y := y) (l := D.left) (m := D.right) m hy l r'), rfl⟩

/-- Pick the radius on the compact chart. With an ordered model and
its rooted edge fixed, retain the two actual morphisms and pick their
endpoint markings for every compatible ray and every lift of the tip. -/
theorem ordered_caps (K : Set (Idx → ℂ)) (compact : IsCompact K)
    (left : ∀ b ∈ K, (fun i => b (.inl (some i))) ∈ F.B.face.good)
    (right : ∀ b ∈ K, (fun i => b (.inr (some i))) ∈ F.B.face.good)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∃ r : ℝ, 0 < r ∧
    ∀ {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
      {J : Hall} {C : Cage J} {hF : L ≤ J.E} {b : Option F.ι ⊕ Option F.ι → J.A}
      (D : Projections F.B C Q b hF) (p : J.A →+* E.A) (m : C.W.A →+* W) (d : ℕ+),
      b (.inl none) = 0 → b (.inr none) = 0 →
      (∀ z, m (algebraMap J.A C.B z) = E.loc (p z)) → m C.w = E.loc (E.t ^ d.val) →
    ∃ A : ∀ j, Arm E ((O).B j) d,
      m.comp D.left.ψ = (A (.inl ())).sq.openMap ∧
      m.comp D.right.ψ = (A (.inr ())).sq.openMap ∧
    ∀ {φ s τ} (f : (O).RayLift φ s τ)
      {a : Ray E.A} {x : R →+* ℂ} {u : W →+* ℂ},
      E.Runs a x u → (∀ t, a.point t E.t ≠ 0 → a.z t = rayLog τ t / d.val) →
      (∀ t : I, t ≠ 0 → a.point t E.t ≠ 0) → ‖Puiseux.q τ‖ ≤ r →
      (∀ t, (a.point t).comp (p.comp (algebraMap J.E J.A)) = algebraMap J.E ℂ) →
      (∀ t, a.point t ∘ p ∘ b ∈ K) →
      (∀ t i, a.point t (p (b (.inl (some i)))) = a₁.line φ s t i) →
      (∀ t i, a.point t (p (b (.inr (some i)))) = a₂.line φ s t i) →
      Clear f (onRay A a) r ∧
      AlongCap E f (onRay A a) (Puiseux.q τ) x a (fun j => (A j).sq) d ∧
      ∀ y : C.W.Mark, u.comp m = (C.W.loc y).toRingHom →
      ∃ endpt : End f (onRay A a) (Puiseux.q τ),
        endpt.mark = across a₁ a₂ D.left D.right y := by
  obtain ⟨r, pos, all⟩ := ordered_caps_all a₁ a₂ Q K compact left right vl vr sl sr
  exact ⟨r, pos, all a₁ a₂⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
