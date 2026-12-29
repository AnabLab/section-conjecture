import SectionConjecture.LogBound.PlaneAnchor.PlanePatchPoints
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveReading
import SectionConjecture.LogBound.PlaneAnchor.NeckLifts
import SectionConjecture.LogBound.PlaneAnchor.WaistWinding

/-!
# The rim of an actual projective fibre

Trperiod, Lemma `lem:gen`, C2.13 of #2721. The projective chart on the
tube recovers both affine coordinates. This puts a loop carried by the
tube inside the very cylinder used for integrating the measured forms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial Node Smoothing.Necks
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {R : Type} [CommRing R] [IsNoetherianRing R] {d : ℕ} {a : Terms d → R}
  {χ : R →+* ℂ} {S G : Type} {F : Pencil S G} {y : S × G × ℂ}
  {C : Chart S G} {u v L : ℂ}

/-- Normalizing the middle coordinate recovers the affine coordinates
used in the readings on this sheet. -/
theorem patch_rep (z : (patch a 1).pt (Sp.pt χ)) :
    PSpace.Rep ((model a).incl ((incl a 1).an _ z))
      ![z.val.evalΓ (ratio a 1 0), 1, z.val.evalΓ (ratio a 1 2)] := by
  have hi := inChart_patch a z.val
  have hv : ![z.val.evalΓ (ratio a 1 0), 1, z.val.evalΓ (ratio a 1 2)] =
      PSpace.normVec 1 ((model a).j.pt ((incl a 1).hom.pt z.val)) := by
    funext k
    fin_cases k
    · exact eval_ratio_norm a z.val 0
    · exact hi.normVec_self.symm
    · exact eval_ratio_norm a z.val 2
  rw [hv]
  exact hi.rep

variable (k : C(F.fibre y, (model a).sft.pt (Sp.pt χ)))
  (rep : ∀ z, PSpace.Rep ((model a).incl (k z)) ![z.val.2, 1, z.val.1])

include rep in
omit [IsNoetherianRing R] in
private theorem rim_injective : Function.Injective (fun z => (model a).incl (k z)) := by
  have norm (z : F.fibre y) (j : Fin 3) :
      PSpace.normVec 1 ((model a).incl (k z)) j = ![z.val.2, 1, z.val.1] j := by
    have hi : PSpace.InChart ((model a).incl (k z)) 1 := (rep z).inChart_iff.mpr (by simp)
    simpa using (rep z).mul_normVec hi j
  intro z w h
  change (model a).incl (k z) = (model a).incl (k w) at h
  exact Subtype.ext (Prod.ext ((norm z 2).symm.trans
    ((congrArg (fun q => PSpace.normVec 1 q 2) h).trans (norm w 2)))
    ((norm z 0).symm.trans ((congrArg (fun q => PSpace.normVec 1 q 0) h).trans (norm w 0))))

include rep in
/-- The loop can move inside the cylinder. Its winding compares all
class evaluations at once, regardless of its base point. -/
theorem rim_multiple (m : C.Cylinder F y u v (neck u v L)) (hu : u ≠ 0) (hl : L.re < 0)
    (chart : ∀ z : ℂ × ℂ, F.equation (y,z) =
      eval₂ χ ![z.1,z.2] (affineEquation a))
    {O : Set ((PSpace (Fin 3)).pt ℂ)}
    (aff : ∀ q ∈ O, PSpace.InChart q 1)
    (patches : ∀ q ∈ O, ∀ z : F.fibre y, PSpace.Rep q ![z.val.2, 1, z.val.1] →
      z.val ∈ C.patch F y u v)
    {x : (model a).sft.pt (Sp.pt χ)} (γ : Path x x)
    (inside : ∀ t, (model a).incl (γ t) ∈ O) :
    ∃ n : ℤ, ∀ w : cohom ℚ ((model a).sft.pt (Sp.pt χ)) 1,
      loopValue γ w = n • loopValue (m.rimLoop.map k.continuous) w := by
  let e := k.comp m.lift
  have he : Topology.IsEmbedding e := by
    have ci : Continuous ((model a).incl (s := Sp.pt χ)) :=
      (model a).j.continuous_pt.comp continuous_subtype_val
    refine Topology.IsEmbedding.of_comp e.continuous ci ?_
    refine (ci.comp e.continuous).isClosedEmbedding (fun t t' h => ?_) |>.isEmbedding
    have hx : m.lift t = m.lift t' := rim_injective k rep h
    exact (m.embedding hu hl).injective (congrArg Subtype.val hx)
  have tube (t) : γ t ∈ Set.range e := by
    let q := (model a).incl (γ t)
    have hi : PSpace.InChart q 1 := aff _ (inside t)
    let z := (PSpace.normVec 1 q 2, PSpace.normVec 1 q 0)
    have hq : PSpace.Rep q ![z.2, 1, z.1] := by
      convert hi.rep using 1
      funext j
      fin_cases j <;> simp [z, hi.normVec_self]
    have hz : F.equation (y,z) = 0 := by
      have hit := (point_iff a (Sp.pt χ) hq).mp ⟨γ t, rfl⟩
      rw [Sp.toRingHom_pt] at hit
      rw [chart]
      exact (chart_eval a χ ![z.1, z.2]).trans hit
    let z' : F.fibre y := ⟨z, hz⟩
    have mem : z' ∈ Set.range m.lift := by
      rw [m.lift_range]
      exact patches q (inside t) z' hq
    obtain ⟨v, hv⟩ := mem
    refine ⟨v, ?_⟩
    change k (m.lift v) = γ t
    rw [hv]
    exact (model a).injective_incl _ ((rep z').unique hq)
  exact Smoothing.loopValue_on_cylinder e he γ tube
    ((Path.refl (0 : I)).prod (positiveTurn 1)) (fun _ => rfl)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
