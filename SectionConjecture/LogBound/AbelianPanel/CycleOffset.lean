import SectionConjecture.LogBound.AbelianPanel.DivisionPath

/-!
# Positive paths with an arbitrary integral offset

For #2720, relativepaths 23–53. Work on the original fibre.
Dividing a shifted logarithm gives the point of its record, and
the undivided path reads the negative record in every coefficient
ring. No section of the division cover is chosen on this base.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ} [ExpTheory]
    (E : G.VecExt) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : E.total.Lie (base H)) (z : Fin h → ℤ)

/-- Remove the marked period before dividing the logarithm. -/
def offsetLog : E.total.Lie (base H) :=
  L - (E.liftZ (base H) (m.int hm z)).val

lemma exp_offsetLog :
    E.total.exp (base H) (offsetLog E m hm L z) = E.total.exp (base H) L := by
  rw [offsetLog, map_sub, AGp.mem_lattice.mp (E.liftZ (base H) (m.int hm z)).property, sub_zero]

/-- This is the same root-minus-torsion convention as in the path marking. -/
theorem offsetLog_point (hg : G.Good) (N : ℕ) [NeZero N] {Y : G.pt (base H)}
    (e : G.exp (base H) (E.p.d (base H) L) = Y) :
    E.p.pt (base H) (E.total.exp (base H) ((N : ℂ)⁻¹ • offsetLog E m hm L z)) =
      (markOfLog m hm hg N _ e).point (SectionConjecture.LogBound.Marking.reduce N z) := by
  have proj : E.p.d (base H) (E.liftZ (base H) (m.int hm z)).val = (m.int hm z).val :=
    E.d_liftZ (m.int hm z)
  rw [AGp.pt_exp, map_smul, offsetLog, map_sub, proj, smul_sub, map_sub]
  simp only [PathCoordinates.Mark.point, markOfLog, cycleBasis_reduce, AGp.divide]

variable (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (v : H.Mark)
    (hL : E.total.exp (base H) L = atMark E.total Z v)
    [PreconnectedSpace (G.pt (base H))]
    {d : Basis (Fin h) H.E ((single G.alg).HN 1)}
    (F : Framed (E.p.pt _ Z) m.betti d)

theorem Framed.offset_read (hg : G.AbVar) (hb : E.total.Balanced (base H))
    (ℓ : Fin h → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (hc : ∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z)
    (hr : ∀ j, (F.P.P v).val (.inl ()) (.inr j) = extendDual (base H) (ℓ j) L) :
    ∀ i, logRead E Z v (offsetLog E m hm L z) ((exp_offsetLog E m hm L z).trans hL) ℚ
        (F.m.b v (.inr i)) = -(z i : ℚ) := by
  obtain ⟨Ω, ho⟩ := ground_period hg m.betti d
  let w := offsetLog E m hm L z
  have hw : E.total.exp (base H) w = atMark E.total Z v := (exp_offsetLog E m hm L z).trans hL
  refine F.reading_of_period ho v (logRead E Z v w hw ℚ) (logRead E Z v w hw ℂ)
    (fun x => TwoMarks.reading_cast (extensionMap E Z) (fieldAlong Z (H.eval v))
      (logRoute v Z w hw) x) ?_ (fun j => -(z j : ℚ)) ?_
  · rw [F.first_at]
    exact logRead_unit E Z v w hw
  · intro j
    rw [logRead_period E Z v w hw hg hb (ℓ j) _ (hc j), hr]
    simp only [w, offsetLog, map_add, map_neg, Rat.cast_neg, Rat.cast_intCast, mul_neg,
      Finset.sum_neg_distrib, integral_lift_period E m hm hg ho ℓ hd z j, sub_eq_add_neg]

omit [ExpTheory] in
private lemma offset_reading_coeff {A : Type} [CommRing A] {s : A →+* ℂ}
    {X : SchFT ℂ} {x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)}
    {U V : Cell (SchFT A)} (f : V ⟶ U) (g : Along (TwoMarks.cell x) V (Sp.map s))
    (p : TwoMarks.Route x (Sp.pt (RingHom.id ℂ)))
    {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (a : U.HB (Sp.pt s) R 1) :
    TwoMarks.reading f g p T (U.coeffB (Sp.pt s) 1 φ a) = φ (TwoMarks.reading f g p R a) := by
  simp only [TwoMarks.reading, LinearMap.comp_apply, ← coeffB_pullB, ← Along.coeffB_pullB]
  exact TwoMarks.read_coeff _ _ _ _ φ _

omit [PreconnectedSpace (G.pt (base H))] in
/-- A rational reading on an integral representative determines its
reading in every finite coefficient ring. -/
theorem logRead_of_int (R : Type) [CommRing R] (r : ℤ)
    (x : (relative (E.p.pt _ Z)).HB (H.seat (H.loc v)) ℤ 1)
    (e : logRead E Z v L hL ℚ
      ((relative (E.p.pt _ Z)).castB (H.seat (H.loc v)) 1 ℤ ℚ x) = (r : ℚ)) :
    logRead E Z v L hL R
      ((relative (E.p.pt _ Z)).coeffB (H.seat (H.loc v)) 1 (algebraMap ℤ R) x) = (r : R) := by
  have hx : logRead E Z v L hL ℤ x = r := by
    rw [logRead_cast_int] at e
    exact Int.cast_injective (α := ℚ) e
  have hr := congrArg (algebraMap ℤ R) hx
  refine Eq.trans ?_ hr
  exact offset_reading_coeff (extensionMap E Z) (fieldAlong Z (H.eval v))
    (logRoute v Z L hL) (algebraMap ℤ R) x

end SectionConjecture.LogBound.AbelianPanel
