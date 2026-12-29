import SectionConjecture.LogBound.PlaneAnchor.ComponentEnds
import SectionConjecture.LogBound.PlaneAnchor.NormalizedReturn
import SectionConjecture.LogBound.PlaneAnchor.RayGeometry
import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Oriented returns on the normalization of the actual pencil

In trperiod, Lemma `lem:gen`, keep the outgoing branch, the exterior leg
and the incoming branch on the normalization in that order. For the
joining rows the return through P on the line takes the second half
of the unit interval. The central period uses the first half alone.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {x : J.Pt} {B : Type}

private theorem sitting_return (s : J.Mark)
    {u v : r.I.C.pt (J.seat (J.loc s))} (p : Path u v)
    (hp : Curves.Sits p) (aff : ∀ t, p t ∉ atInfinity r (J.loc s)) :
    ∃ a : r.I.Return s (fun z => (PlaneEquation.model W.a).incl ((W.m.hom.an _) (r.z.pt z))),
      ∀ t : I, a.atCurve t = p t := by
  let Y := r.I.C.baseChange (Sp.map (J.eval s))
  let c := r.I.C.cart (Sp.map (J.eval s))
  have hs : (Sp.map (J.eval s)).pt (Sp.pt (RingHom.id ℂ)) = J.seat (J.loc s) := by
    change _ = Sp.pt (J.eval s)
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  let : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  let e := c.pb.anHomeomorph hs
  let g : ℝ → Y.ratPt := e.symm ∘ p.extend
  have h (t : I) : c.ptEquiv' hs (g t) = p t := by
    change e (e.symm (p.extend t)) = _
    rw [e.apply_symm_apply, p.extend_apply t.property]
  have sm : SmoothOn g (Set.Icc 0 1) := by
    intro t _
    exact (c.pb.regAt_anHomeomorph_symm (k := .hol) hs _).smoothAt.comp (hp.smooth t)
  obtain ⟨a, ha⟩ := r.I.normalized_return s
    (fun z => (PlaneEquation.model W.a).incl ((W.m.hom.an _) (r.z.pt z))) c hs g sm
    (fun t => by rw [h]; exact not_not.mp (aff t))
  exact ⟨a, fun t => (ha t).trans (h t)⟩

local notation "pt" => J.seat x
local notation "src" => SFT.basePt pt

/-- The cut of a self-return goes from the true branch to the false branch. -/
theorem projects_self (i : S.o)
    (p : Path ((r.eo i ≫ r.I.r true).an pt src) ((r.eo i ≫ r.I.r false).an pt src))
    (hp : Curves.Sits p) (aff : ∀ t, p t ∉ atInfinity r x)
    {z : r.I.Z.pt pt} (γ : Path z z)
    (eq : ∀ t, γ t = (r.I.c ≫ r.I.π).an pt (p t)) :
    Projects (B := B) r x (.inr (.inl (.inl i))) γ := by
  intro s he
  subst x
  obtain ⟨a, ha⟩ := sitting_return r s p hp aff
  exact ⟨a, (ha 0).trans p.source, (ha 1).trans p.target, fun t =>
    (eq t).trans (congrArg _ (ha t).symm)⟩

/-- On a joining return the normalized leg ends at P. The line closes
the return from P to the same attachment, including the case of Q. -/
theorem projects_joining (i : S.a ⊕ Unit)
    (p : Path ((i.elim (fun k => r.ea k ≫ r.I.b) (fun _ => r.I.Q)).an pt src)
      (r.I.P.an pt src))
    (hp : Curves.Sits p) (aff : ∀ t, p t ∉ atInfinity r x)
    (q : Path (r.I.jP.an pt src)
      ((i.elim (fun k => r.ea k ≫ r.I.k) (fun _ => r.I.jQ)).an pt src))
    {z : r.I.Z.pt pt}
    (u : Path z ((r.I.l ≫ r.I.π).an pt (r.I.jP.an pt src)))
    (v : Path ((r.I.l ≫ r.I.π).an pt (r.I.jP.an pt src)) z)
    (hu : ∀ t, u t = (r.I.c ≫ r.I.π).an pt (p t))
    (hv : ∀ t, v t = (r.I.l ≫ r.I.π).an pt (q t)) :
    Projects (B := B) r x (.inr (i.elim (fun k => .inl (.inr k)) .inr)) (u.trans v) := by
  intro s he
  subst x
  obtain ⟨a, ha⟩ := sitting_return r s p hp aff
  have eq (t : I) : u t = a.atZ t :=
    (hu t).trans (congrArg _ (ha t).symm)
  cases i <;> exact ⟨a, (ha 0).trans p.source, (ha 1).trans p.target, q, u, v, eq, hv, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
