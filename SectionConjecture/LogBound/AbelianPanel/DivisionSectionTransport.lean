import SectionConjecture.LogBound.AbelianPanel.DivisionCover
import SectionConjecture.LogBound.MarkedCharts.Simultaneous
import SectionConjecture.LogBound.PathCoordinates.Marks
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Route

/-!
# Labelled division points over one parameter ring

Use the same projected path as on the named frame and root covers.
The two specializations of a division section determine the transport
of its label, by uniqueness in the pullback defining the division cover.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink

namespace SectionConjecture.LogBound.AbelianPanel.DivisionCover

open EtalePathAction

variable {S : Type} [CommRing S] [ConnectedSpace (PrimeSpectrum S)]

/-- Project the parameter path after identifying its two endpoints with
the prescribed evaluations. The underlying section maps are unchanged. -/
theorem sol_section {R B : Type} [CommRing R] [CommRing B]
    [ConnectedSpace (PrimeSpectrum R)] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (σ : R →+* S) {x y : S →+* ℂ} {u v : R →+* ℂ}
    (hx : x.comp σ = u) (hy : y.comp σ = v) (γ : Line x y) (b : Sol σ B) :
    sol (Tangent.send σ hx hy γ) ((b.map x).ofEq hx) = (b.map y).ofEq hy := by
  subst u
  subst v
  exact MarkedCharts.LevelFactors.restrictLine_sol σ x y γ B b

variable {H : Hall} {G : AGp (Sp H.E)}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))} {N h : ℕ} (C : DivisionCover Y N)
    (σ : H.A →+* S) {x y : S →+* ℂ} {s t : H.Mark}
    (hx : x.comp σ = H.eval s) (hy : y.comp σ = H.eval t)
    (γ : Line x y) {q : H.Route (H.loc s) (H.loc t)}
    (hq : q = Tangent.send σ hx hy γ)
    (m : PathCoordinates.Mark h N (atMark G Y s))
    (k : PathCoordinates.Mark h N (atMark G Y t))

include hq in
/-- The hypothesis of `Framed.path_points` from labelled sections over
the common parameter ring. The source solution may be any lift. -/
theorem carried_of_sections
    (sections : ∀ z, ∃ b : Sol σ C.B,
      m.point z = C.specialize (map_eval s) ((b.map x).ofEq hx) ∧
      k.point z = C.specialize (map_eval t) ((b.map y).ofEq hy)) :
    ∀ (a : Sol (H.eval s) C.B) z, m.point z = C.specialize (map_eval s) a →
      k.point z = C.specialize (map_eval t) (sol (x := H.eval s) (y := H.eval t) q a) := by
  intro a z ha
  obtain ⟨b, hs, ht⟩ := sections z
  have ea : a = (b.map x).ofEq hx :=
    (C.lift (map_eval s) (m.point z) (m.over_point z)).unique ha.symm hs.symm
  rw [hq, ea, sol_section σ hx hy γ b]
  exact ht

omit [ConnectedSpace (PrimeSpectrum S)] in
/-- Evaluating a section after lifting a division point gives the
ordinary specialization of that point. -/
lemma specialize_section (b : Sol σ C.B) :
    (C.specialize (map_eval s) ((b.map x).ofEq hx)).val =
      (C.specialize (x := σ) rfl b).val.map x := by
  unfold specialize
  rw [AGp.val_map, AGp.val_map, Scheme.pt.map_map] <;> rfl

include hq in
/-- It suffices to construct the division points themselves over the
parameter ring and check their values at the two evaluations. -/
theorem carried_of_points
    (points : ∀ z, ∃ D : G.pt ((Sp.pt (algebraMap H.E H.A)).map σ),
      N • D = G.map σ rfl Y ∧ (m.point z).val = D.val.map x ∧
        (k.point z).val = D.val.map y) :
    ∀ (a : Sol (H.eval s) C.B) z, m.point z = C.specialize (map_eval s) a →
      k.point z = C.specialize (map_eval t) (sol (x := H.eval s) (y := H.eval t) q a) := by
  refine C.carried_of_sections σ hx hy γ hq m k ?_
  intro z
  obtain ⟨D, hd, hs, ht⟩ := points z
  obtain ⟨b, hb, -⟩ := C.lift (x := σ) rfl D hd
  refine ⟨b, AGp.pt.ext ?_, AGp.pt.ext ?_⟩
  · rw [C.specialize_section σ hx b, hb, hs]
  · rw [C.specialize_section σ hy b, hb, ht]

end SectionConjecture.LogBound.AbelianPanel.DivisionCover
