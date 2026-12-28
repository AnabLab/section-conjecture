import SectionConjecture.LogBound.SeedEstimates.ReadRelation

/-!
# The graph of an instruction in two frames

Trmark 298–318 and basischange 70–105. Use one change of coordinates
at each vertex. On a hot or cold edge its action on the anchor takes
place in the observed graph, leaving the actual anchor input fixed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Nonstandard Grid Wire Wire.Register ValuedLattice

variable [M : World] {A B C D E : Wire}

/-- Compare the relation of the issued maps with the one read on the
observed diagram, using the indicated changes on the two ends. -/
def Matches (s : Hom A A) (t : Hom B B) (R S : A.E → B.E → Prop) : Prop :=
  ∀ x y, R x y ↔ S (s x) (t y)

namespace Matches

variable [ExactWireKit M] {s : Hom A A} {t : Hom B B} {R S : A.E → B.E → Prop}

/-- At a quotient the extra coordinate is added on the target. -/
theorem row (e : Matches s t R S) (ht : t.Surj) {c : Hom C C} (hc : c.Inj)
    {f g : Hom B C} (sq : c.comp f = g.comp t) :
    Matches (s.prodMap (.id C)) c
      (fun x z => ∃ v, R (Hom.fst _ _ x) v ∧ f v + Hom.snd _ _ x = z)
      (fun x z => ∃ v, S (Hom.fst _ _ x) v ∧ g v + c (Hom.snd _ _ x) = z) := by
  intro x z
  obtain ⟨u, y, rfl⟩ := Wire.surjective_pair x
  simp only [Hom.prodMap_pair, Hom.fst_pair, Hom.snd_pair, Hom.id_apply]
  have comm (v) : c (f v + y) = g (t v) + c y := by
    rw [Hom.map_add, ← Hom.comp_apply, sq, Hom.comp_apply]
  constructor
  · rintro ⟨v, h, rfl⟩
    exact ⟨t v, (e u v).mp h, (comm v).symm⟩
  · rintro ⟨w, h, hw⟩
    obtain ⟨v, rfl⟩ := ht w
    exact ⟨v, (e u v).mpr h, hc ((comm v).trans hw)⟩

/-- At a pullback the extra coordinate is the argument of the arrow. -/
theorem col (e : Matches s t R S) {c : Hom C C} (hc : c.Inj)
    {f g : Hom C B} (sq : t.comp f = g.comp c) :
    Matches ((Hom.id C).prodMap s) c
      (fun x z => Hom.fst _ _ x = z ∧ R (Hom.snd _ _ x) (f z))
      (fun x z => c (Hom.fst _ _ x) = z ∧ S (Hom.snd _ _ x) (g z)) := by
  intro x z
  obtain ⟨y, u, rfl⟩ := Wire.surjective_pair x
  have comm : t (f z) = g (c z) := by rw [← Hom.comp_apply, sq, Hom.comp_apply]
  have inj : c y = c z ↔ y = z := ⟨fun h => hc h, congrArg c⟩
  simp only [Hom.prodMap_pair, Hom.fst_pair, Hom.snd_pair, Hom.id_apply, inj, ← comm, e u (f z)]

/-- Both children are placed in the given block order on the output. -/
theorem sum (e : Matches s t R S) {s' : Hom C C} {t' : Hom D D}
    {R' S' : C.E → D.E → Prop} (e' : Matches s' t' R' S') (ht : t.Surj) (ht' : t'.Surj)
    {c : Hom E E} (hc : c.Inj) {m : Hom (B.prod D) E}
    (sq : c.comp m = m.comp (t.prodMap t')) :
    Matches (s.prodMap s') c
      (fun x z => ∃ v w, R (Hom.fst _ _ x) v ∧ R' (Hom.snd _ _ x) w ∧ m (pair v w) = z)
      (fun x z => ∃ v w, S (Hom.fst _ _ x) v ∧ S' (Hom.snd _ _ x) w ∧ m (pair v w) = z) := by
  intro x z
  obtain ⟨u, y, rfl⟩ := Wire.surjective_pair x
  simp only [Hom.prodMap_pair, Hom.fst_pair, Hom.snd_pair]
  have comm (v w) : c (m (pair v w)) = m (pair (t v) (t' w)) := by
    rw [← Hom.comp_apply, sq, Hom.comp_apply, Hom.prodMap_pair]
  constructor
  · rintro ⟨v, w, hv, hw, rfl⟩
    exact ⟨_, _, (e u v).mp hv, (e' y w).mp hw, (comm v w).symm⟩
  · rintro ⟨v, w, hv, hw, h⟩
    obtain ⟨v, rfl⟩ := ht v
    obtain ⟨w, rfl⟩ := ht' w
    exact ⟨v, w, (e u v).mpr hv, (e' y w).mpr hw, hc ((comm v w).trans h)⟩

end Matches

variable [Arith M] [BandRules M] {ρ : ★ℝ} {a : ★ Arena} {τ : Temp} {L : Type}

/-- The issued relation is specified before the observation. Only its
presentation on the measured wires may depend on the observation. -/
def ReadsIn (b : RegisterModel ρ a τ) (s : Hom A A) (t : Hom B B) (R : A.E → B.E → Prop)
    (x : L → A.Register a) (X : L → b.Obj B) : Prop :=
  ∃ S, Matches s t R S ∧ ReadsAlong b S x X

namespace ReadsIn

variable {b : RegisterModel ρ a τ} {x : L → A.Register a} {X : L → b.Obj B}
    {s : Hom A A} {t : Hom B B} {R : A.E → B.E → Prop}

/-- The same change applies at both ends of a single measured leaf. -/
theorem single {Z : L → b.Obj A} (hs : s.Inj) (h : ∀ l, b.Rep (x l) (Z l)) :
    ReadsIn b s s Eq x Z :=
  ⟨Eq, fun _ _ => ⟨congrArg s, fun e => hs e⟩, ReadsAlong.single h⟩

/-- Use the registered order of the end maps without changing any measurement. -/
theorem congr {R' : A.E → B.E → Prop} {X' : L → b.Obj B}
    (h : ReadsIn b s t R x X) (hr : ∀ u v, R u v ↔ R' u v) (hx : ∀ l, X l = X' l) :
    ReadsIn b s t R' x X' := by
  obtain ⟨_, e, read⟩ := h
  exact ⟨_, fun u v => (hr u v).symm.trans (e u v), read.congr (fun _ _ => Iff.rfl) hx⟩

/-- Supply the observation in the form used by M5.central_reading, with
one presentation for the entire family of measurements. -/
theorem observation (h : ReadsIn b s t R x X) :
    ∃ δ : DropSpec A B, (∀ u v, R u v ↔ δ.q (s u) = δ.i (t v)) ∧
      ∀ l, Live ρ τ (x l) ∧ residue δ (b.obj (x l)) = X l := by
  obtain ⟨_, e, δ, rel, read⟩ := h
  exact ⟨δ, fun u v => (e u v).trans (rel _ _), read⟩

end ReadsIn
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
