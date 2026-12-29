import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane
import SectionConjecture.LogBound.PlaneAnchor.PlaneAxes
import SectionConjecture.LogBound.PlaneAnchor.AnalyticPencil

/-!
# Order the two germs on the given incidence spread

The upper branch belongs to the original curve. The lower branch can
lie on that curve or on the joining line. In trperiod, Lemma `lem:gen`,
the same ordering is used for both the cut and the adapted loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open PlaneEquation Smoothing

/-- The excision square with the two branch labels over each node. -/
theorem IncidenceSpread.branch_square {H : Hall} (I : IncidenceSpread H)
    (s : (Sp H.A).pt ℂ) :
    Excises (@Prod.fst (I.E.pt s) Bool)
      (fun z => (I.branch z.2).an s z.1) (I.i.an s) (I.π.an s) := by
  have h (e : I.E.pt s) (z : Bool) :
      I.π.an s ((I.branch z).an s e) = I.i.an s e := by
    rw [← I.branch_π z, SFT.comp_an, ContinuousMap.comp_apply]
  have hi := (I.i.isClosedEmbedding_pt s).injective
  refine ⟨fun _ => (h _ _).symm, hi, ?_, fun e y he => ?_, I.offNodes s⟩
  · rintro ⟨e, a⟩ ⟨e', b⟩ eq
    change (I.branch a).an s e = (I.branch b).an s e' at eq
    have he := hi ((h e a).symm.trans ((congrArg (I.π.an s) eq).trans (h e' b)))
    subst e'
    exact Prod.ext rfl ((I.onNodes s _ _ (h e a)).unique rfl eq.symm)
  · obtain ⟨z, hz, -⟩ := I.onNodes s e y he.symm
    exact ⟨(e, z), rfl, hz⟩

namespace PlaneSpread.Source.Restriction

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

local notation "pt" => J.seat x

/-- Read the two coordinates on any branch using the original projective arrow. -/
theorem planeView_branch {T : SchFT J.A} (l : T ⟶ r.I.N) (u : T.pt pt) :
    HolAt (r.planeView x ∘ r.I.π.an pt ∘ l.an pt) u := by
  let k := l.hom ≫ r.I.π.hom ≫ r.z.hom ≫ W.m.hom.hom ≫ (model W.a).j
  exact (k.regAt_pt u.val).comp regAt_subtype_val

/-- Evaluation of the central equation at an affine representative on
the incidence spread. The constant term is unaffected by the first variation. -/
theorem planeView_zero {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (e : B → J.A →+* ℂ) (p : B) (he : e p = x.toRingHom) (b : Terms d → J.A)
    (y : r.I.Z.pt pt) (z : ℂ × ℂ) (rep : PSpace.Rep (r.planeView x y) ![z.2, 1, z.1]) :
    (analyticPencil e (r.p.ψ ∘ W.a) b).equation ((p, 0, 0), z) = 0 := by
  have h := (point_iff _ _ rep).mp (r.planeView_mem x y)
  rw [Sp.toRingHom_pt] at h
  simp only [Node.Pencil.equation, analyticPencil, he, zero_mul, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  exact h

set_option maxHeartbeats 400000 in
/-- The upper parametrization follows the true branch. Choose both
parameters before quantifying over the free coefficients. -/
theorem ordered_node {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (e : B → J.A →+* ℂ) (p : B) (he : e p = x.toRingHom) (b : Terms d → J.A)
    {c : B → ℂ × ℂ} (A : Node.Charts (analyticPencil e (r.p.ψ ∘ W.a) b) p c)
    [Finite (r.I.E.pt pt)] [T2Space (r.I.N.pt pt)]
    {T : SchFT J.A} (l : T ⟶ r.I.N) (inj : Function.Injective (l.an pt))
    (i : r.I.E.pt pt) (u : r.I.C.pt pt) (v : T.pt pt)
    (hu : HasDim u 1) (hv : HasDim v 1)
    (up : r.I.c.an pt u = (r.I.branch true).an pt i)
    (down : l.an pt v = (r.I.branch false).an pt i)
    (rep : PSpace.Rep (r.planeView x (r.I.i.an pt i)) ![(c p).2, 1, (c p).1]) :
    ∃ (A' : Node.Charts (analyticPencil e (r.p.ψ ∘ W.a) b) p c)
      (a : BranchParam v) (f : BranchParam u), ∀ g : Terms d → ℂ, ∀ᶠ z in 𝓝 (0 : ℂ),
        let h := (A'.chart g).xy ((p, g, 0), z, 0)
        let k := (A'.chart g).xy ((p, g, 0), 0, z)
        PSpace.Rep (r.planeView x (r.I.π.an pt (l.an pt (a.map z)))) ![h.2, 1, h.1] ∧
        PSpace.Rep (r.planeView x (r.I.π.an pt (r.I.c.an pt (f.map z)))) ![k.2, 1, k.1] := by
  have sq := r.I.branch_square pt
  have ne : l.an pt v ≠ r.I.c.an pt u := by
    rw [up, down]
    intro h
    have h' : (i, false) = (i, true) := sq.mono' h
    exact Bool.noConfusion (congrArg Prod.snd h')
  have hl : r.I.π.an pt (l.an pt v) = r.I.i.an pt i := by
    rw [down]
    exact (sq.comm (i, false)).symm
  have hr : r.I.π.an pt (r.I.c.an pt u) = r.I.i.an pt i := by
    rw [up]
    exact (sq.comm (i, true)).symm
  exact A.projective_axes sq (r.I.π.an pt).continuous (l.an pt) (r.I.c.an pt) inj
    (fun _ _ h => Sum.inl_injective ((r.I.hN pt).injective h)) v u hv hu ne (hl.trans hr.symm)
    (r.planeView x) (r.planeView x).continuous (r.planeView_injective x)
    (r.planeView_branch x l v) (r.planeView_branch x r.I.c u)
    (by rwa [hl]) (r.planeView_zero x e p he b)

end PlaneSpread.Source.Restriction
end SectionConjecture.LogBound.PlaneAnchor.Relative
