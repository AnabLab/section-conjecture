import SectionConjecture.LogBound.GeneratingLine.OrderedAffine
import SectionConjecture.LogBound.SeedEstimates.OrderedArms
import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcInput

/-!
# The affine detector pair at the lifted target

Trmark 122–174 and trwindow 92–116. Spread the detector coordinates
and the one active slope before the ordering. At the target read these
functions on the chosen lift. No relation between different extensions
of an embedding through the ordered cover is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Availability Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Polynomial
open scoped Classical

variable [Tangent.Current] {H : Hall} {E R : Type} [CommRing E] [CommRing R] {n : Type}
    [DecidableEq n] [Fintype n] {Y : Availability.HodgeEstimate n}
    (h : Pass H Y.hall) (i : H.A →+* E) (a : Y.ι) (c : H.A)

/-- The common constant coefficient at the source of the line. -/
def detectorBase (j : Y.ι) : E := i (h.ψ (Y.B.face.X j))

/-- Include these finitely many elements among the requested functions
on the horizontal base. -/
def detectorCoeffs : Set E := insert (i c) (insert 0 (Set.range (detectorBase h i)))

theorem detectorCoeffs_finite : (detectorCoeffs h i c).Finite :=
  ((Set.finite_range _).insert _).insert _

variable (p : E[X] →+* R)

/-- Move only the nominated coordinate of the first projection. -/
def detectorPair : Option Y.ι ⊕ Option Y.ι → R :=
  Sum.elim
    (splice (fun j => p (C (detectorBase h i j) + X * C ((Pi.single a (i c) : Y.ι → E) j))) 0)
    (splice (fun j => p (C (detectorBase h i j))) 0)

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {q : R →+* E} {z : E →+* ℂ}
    {J : Type} {L : IntermediateField ℚ ℂ}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {e v : Option Y.ι ⊕ Option Y.ι → L}
    {s : Set E} {t : Set R} {Q : Formula e v}
    (d : OrderedPair (p := p) (q := q) Y.B σ hz w (detectorPair h i a c p) s t Q)

omit [Tangent.Current] in
private theorem single_cast {ι A B U : Type} [DecidableEq ι] [CommRing A] [CommRing B]
    [CommRing U] (r : ι) (f : A →+* U) (g : B →+* U) (v : A) (w : B)
    (eq : f v = g w) (j : ι) :
    f ((Pi.single r v : ι → A) j) = g ((Pi.single r w : ι → B) j) := by
  by_cases h : j = r
  · subst j
    simpa only [Pi.single_eq_same] using eq
  · simp [Pi.single_eq_of_ne h]

set_option maxHeartbeats 400000 in
/-- One constant coefficient on both sides. The lifted slope works
for every target admitting the specified restriction to the original
base. -/
theorem detector_sections (incl : detectorCoeffs h i c ⊆ s) :
    ∃ (b : Y.ι → d.M.A.R) (m : d.M.A.R),
      (∀ j, d.u (.inl (some j)) = algebraMap d.M.A.R[X] d.M.D.R
        (C (b j) + X * C ((Pi.single a m : Y.ι → d.M.A.R) j))) ∧
      (∀ j, d.u (.inr (some j)) = algebraMap d.M.A.R[X] d.M.D.R (C (b j))) ∧
      ∀ (x : d.base.B →+* ℂ) (χ : d.M.A.R →+* ℂ) (y : H.Mark),
        x.comp d.M.A.incl = χ → H.eval y = x.comp (d.base.base.comp i) →
        (∀ j, χ (b j) = Y.hall.eval (h.lift y) (Y.B.face.X j)) ∧
        (∀ j, χ ((Pi.single a m : Y.ι → d.M.A.R) j) =
          (Pi.single a (H.eval y c) : Y.ι → ℂ) j) := by
  choose b hb using fun j => d.extra (detectorBase h i j)
    (incl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self j))))
  obtain ⟨m, hm⟩ := d.extra (i c) (incl (Set.mem_insert ..))
  refine ⟨b, m, fun j => ?_, fun j => ?_, ?_⟩
  · refine d.affine_at (.inl (some j)) (a := detectorBase h i j) (a' := b j)
      (m := (Pi.single a (i c) : Y.ι → E) j) (m' := (Pi.single a m : Y.ι → d.M.A.R) j)
      rfl (hb j) ?_
    exact single_cast a d.M.A.incl d.base.base m (i c) hm j
  · simpa only [map_zero, mul_zero, add_zero] using
      d.affine_at (.inr (some j)) (a := detectorBase h i j) (m := 0) (m' := 0)
        (by simp only [map_zero, mul_zero, add_zero]; rfl) (hb j) (by simp)
  · rintro x _ y rfl read
    constructor
    · intro j
      rw [RingHom.comp_apply, hb, h.eval_lift, read]
      rfl
    · exact single_cast a (x.comp d.M.A.incl) (RingHom.id ℂ) m (H.eval y c)
        ((congrArg x hm).trans (RingHom.congr_fun read.symm c))


open RootedSweep


section Pair
variable {U V : Type} [CommRing U] [CommRing V] [Algebra U[X] V]
    {F : SeedFamily n} (l₁ l₂ : Arc F.B)

local notation "Z" => VariationTuple.join (F.limb l₁) (F.limb l₂)

/-- Evaluate the constant coefficient and slope on both arms in
the indexing of the tensor presentation. -/
def ReadsArms (u : Option F.ι ⊕ Option F.ι → V) (χ : U →+* ℂ) : Prop :=
  ∃ b m : ∀ j, ((Z).t j).ι → U,
    (∀ j k, u (side l₁ l₂ j (some k)) =
      algebraMap U[X] V (C (b j k) + X * C (m j k))) ∧
    (∀ j k, χ (b j k) = ((Z).a j).b k) ∧
    (∀ j k, χ (m j k) = ((Z).a j).slope k)

omit [Tangent.Current] in
private theorem from_sections (u : Option F.ι ⊕ Option F.ι → V) (χ : U →+* ℂ)
    (b m : F.ι → U)
    (first : ∀ j, u (.inl (some j)) = algebraMap U[X] V (C (b j) + X * C (m j)))
    (second : ∀ j, u (.inr (some j)) = algebraMap U[X] V (C (b j)))
    (base : ∀ j, χ (b j) = l₁.b j) (both : ∀ j, χ (b j) = l₂.b j)
    (slope : ∀ j, χ (m j) = l₁.slope j) (flat : l₂.slope = 0) :
    ReadsArms l₁ l₂ u χ := by
  let A : ∀ j, ((Z).t j).ι → U
    | .inl () => b
    | .inr () => b
  let M : ∀ j, ((Z).t j).ι → U
    | .inl () => m
    | .inr () => 0
  refine ⟨A, M, ?_, ?_, ?_⟩
  · rintro (⟨⟩|⟨⟩) j
    · exact first j
    · change u (.inr (some j)) = algebraMap U[X] V (C (b j) + X * C (0 : U))
      rw [map_zero, mul_zero, add_zero]
      exact second j
  · rintro (⟨⟩|⟨⟩) j
    · exact base j
    · exact both j
  · rintro (⟨⟩|⟨⟩) j
    · exact slope j
    · exact (map_zero χ).trans (congrFun flat.symm j)

end Pair

variable (y : H.Mark) (l r : Y.ι → ℂ)

local notation "a₁" => Y.b.arc (h.lift y) l
local notation "a₂" => Y.b.arc (h.lift y) r

set_option maxHeartbeats 400000 in
/-- The two affine equations and their values in the form used by
`DiskArms.issued`. Both arcs start at the same lifted target. -/
theorem target_arms (incl : detectorCoeffs h i c ⊆ s)
    (x : d.base.B →+* ℂ) (χ : d.M.A.R →+* ℂ)
    (lift : x.comp d.M.A.incl = χ) (read : H.eval y = x.comp (d.base.base.comp i))
    (left : l = Pi.single a (H.eval y c)) (right : r = 0) :
    ReadsArms (F := Y.flower) (a₁) (a₂) d.u χ := by
  obtain ⟨b, m, first, second, values⟩ := detector_sections h i a c p d incl
  obtain ⟨base, slope⟩ := values x χ y lift read
  exact from_sections (F := Y.flower) (a₁) (a₂) d.u χ b (Pi.single a m : Y.ι → d.M.A.R)
    first second base base (fun j => (slope j).trans (congrFun left.symm j)) right

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
