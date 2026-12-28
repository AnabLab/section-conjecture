import SectionConjecture.Ported.OAI.FullRoom

/-!
# Recovering the convergence ring of a normalized root chart

Trmark 190–207 and 397–425. Apply this with the subring of series
convergent at the issued argument. The root monomial and the
original punctured frame have already been priced.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open HodgeBounds PuiseuxBounds

variable {A G K : Type} [CommRing A] [Group G] [CommRing K]
    {C : PuncturedLineData A} {c : A} {e : ℕ+} {F : Torsor C.B G}
    {r : Room c F e}

/-- On a full cusp chart, membership in a subring for the root and
the punctured frame implies membership for every room function. -/
theorem FullRoom.subring_of_root (full : FullRoom r) (reads : FullRoom.Reads r) (hc : c ∈ C.holes)
    (B : Subring K) (δ : r.M →+* K)
    (root : δ (algebraMap r.E r.M (r.rail Polynomial.X)) ∈ B)
    (frame : ∀ x, δ (r.take x) ∈ B) :
    ∀ y, δ y ∈ B := by
  let v : F →+* B := (δ.comp r.take).codRestrict B frame
  let a : A →+* B := (v.comp (algebraMap C.B F)).comp (algebraMap A C.B)
  let t : B := ⟨_, root⟩
  let p : Polynomial A →+* B := Polynomial.eval₂RingHom a t
  have pa (x : A) : p (Polynomial.C x) = a x := Polynomial.eval₂_C ..
  have pt : p Polynomial.X = t := Polynomial.eval₂_X ..
  -- After inclusion into `K`, the polynomial map is the rail followed by `δ`.
  have hp (q : Polynomial A) : (p q : K) = δ (algebraMap r.E r.M (r.rail q)) := by
    refine RingHom.congr_fun (f := B.subtype.comp p)
      (g := δ.comp ((algebraMap r.E r.M).comp r.rail))
      (Polynomial.ringHom_ext (fun x => ?_) ?_) q
    · exact (congrArg Subtype.val (pa x)).trans (congrArg δ (r.base x))
    · exact congrArg Subtype.val pt
  have pw : p (Polynomial.C c + Polynomial.X ^ e.val) = v (algebraMap C.B F C.w) :=
    Subtype.ext ((hp _).trans (congrArg δ r.line.symm))
  -- The clearance of the holes, read in `B`.
  have hw (i : A) (hi : i ∈ C.holes) : IsUnit (a c + t ^ e.val - a i) := by
    have h := (C.w_clear i hi).map (v.comp (algebraMap C.B F))
    rw [map_sub, RingHom.comp_apply, ← pw, map_add, map_pow, pa, pt] at h
    exact h
  have unit : IsUnit (p (shade C c e)) := by
    classical
    rw [shade, map_prod, IsUnit.prod_iff]
    intro i hi
    rw [map_add, map_pow, pt, pa, map_sub, ← add_sub_assoc, add_comm (t ^ e.val)]
    exact hw i (Finset.mem_erase.mp hi).2
  have ht : IsUnit t := by
    have h := hw c hc
    rwa [add_sub_cancel_left, isUnit_pow_iff e.pos.ne'] at h
  let b : r.D →+* B := IsLocalization.Away.lift (shade C c e) unit
  have hb (q : Polynomial A) : b (algebraMap (Polynomial A) r.D q) = p q :=
    IsLocalization.Away.lift_eq _ unit q
  obtain ⟨op, opb, opm⟩ := reads b (by rw [hb, pt]; exact ht) v
    (fun x => ((hb _).trans (pa x)).symm) ((hb _).trans pw).symm
  have eq : B.subtype.comp op = δ := by
    apply full.ext
    · intro q
      exact (congrArg Subtype.val ((opb (algebraMap _ r.D q)).trans (hb q))).trans (hp q)
    · exact fun x => congrArg Subtype.val (RingHom.congr_fun opm x)
  intro y
  rw [← eq]
  exact (op y).property

end SectionConjecture.LogBound.TraceCharts
