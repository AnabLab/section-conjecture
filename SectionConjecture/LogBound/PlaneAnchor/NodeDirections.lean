import SectionConjecture.LogBound.PlaneAnchor.FiniteJetLift
import SectionConjecture.LogBound.PlaneAnchor.NodeCover
import SectionConjecture.LogBound.PlaneAnchor.NodeSlope

/-!
# Detecting the labelled nodes by tangent directions

Read the two affine coordinates on complex points and on dual-number
points. A critical zero of the joined equation lies on the curve itself,
even on the joining line. Away from the labels its unique preimage would
have an injective differential, yet both coordinate directions would lift
to its one-dimensional tangent space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Polynomial

open scoped DualNumber

variable {K : Type} [Field K] {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
    {J : JoiningSection V P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))
    {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V)

local instance pointReadFintype : Fintype (J.baseChange b).ι := inferInstanceAs (Fintype J.ι)

/-- A character of the affine chart with the two prescribed values, read
on the base change. The coefficient ring can also be the dual numbers. -/
private theorem read_chart_point {A : Type} [CommRing A] [IsLocalRing A]
    (ρ : ℂ →+* A) (aff : IsAffineOpen (J.axisOpen c))
    (f : J.axisRing c →+* A) (r s : A)
    (hf : f.comp (axisAlgebraMap hX) = eval₂RingHom (ρ.comp σ) r)
    (hs : f (axisOrdinate hP) = s) :
    ∃ z : D.X.pt A, D.π.pt z = Sp.pt ρ ∧ b.hom.pt z = aff.genericPt.map f ∧
      z.support ∈ (J.baseChange b).movingChart (σ ∘ c) ∧
      z.eval ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) = r ∧
      z.eval ((J.baseChange b).ordinate (σ ∘ c)) = s := by
  let y := aff.genericPt.map f
  have hy : y.support ∈ J.axisOpen c := aff.generic_mem (Sp.map f (IsLocalRing.closedPoint A))
  have ev (t : J.axisRing c) : y.evalOs (V.X.germOs _ y.support hy t) = f t := by
    have := ((aff.generic_reads t).map f).eval
    rw [Scheme.pt.eval_def, V.X.rawOf_apply t hy] at this
    exact this
  have ee : V.π.pt y = (Sp.map σ).pt (Sp.pt ρ) := by
    rw [Sp.map_pt, Sp.toRingHom_pt, ← Sp.pt_toRingHom (V.π.pt y)]
    congr 1
    ext t
    have u := DFunLike.congr_fun hf (C t)
    rw [RingHom.comp_apply, axisAlgebraMap_C, ← ev, germ_scalar, ← Scheme.pt.eval_def,
      Scheme.Hom.eval_spCoord, coe_eval₂RingHom, eval₂_C] at u
    exact u
  let z := b.pb.ptLift y (Sp.pt ρ) ee
  have he : b.hom.pt z = y := b.pb.ptLift_fst ..
  have hz : z.support ∈ b.hom ⁻¹ᵁ J.axisOpen c := by
    rw [← he, Scheme.pt.support_pt] at hy
    exact hy
  have ez (t : J.axisRing c) :
      z.evalOs (D.X.germOs _ z.support hz (b.hom.app _ t)) = f t := by
    have u := ((aff.generic_reads t).map f).eval
    change y.eval _ = _ at u
    rw [← he, Scheme.pt.eval_pt, Scheme.pt.eval_def, Scheme.Hom.rawMap_apply,
      V.X.rawOf_apply t hz] at u
    erw [b.hom.mapOs_germOs] at u
    exact u
  refine ⟨z, b.pb.ptLift_snd .., he, (chart_iff b J c _).mp hz, ?_, ?_⟩
  · have u := DFunLike.congr_fun hf X
    rw [RingHom.comp_apply, ← ez, germ_axis, coe_eval₂RingHom, eval₂_X] at u
    exact u
  · rw [← ez, germ_ordinate] at hs
    exact hs

private theorem generic_map_inj {A : Type} [CommRing A] [IsLocalRing A]
    (aff : IsAffineOpen (J.axisOpen c)) :
    Function.Injective (fun f : J.axisRing c →+* A => aff.genericPt.map f) := by
  intro f g e
  ext t
  exact ((aff.generic_reads t).map f).eval.symm.trans
    ((congrArg (fun x : V.X.pt A => x.eval (V.X.rawOf _ t)) e).trans
      ((aff.generic_reads t).map g).eval)

/-- The two variables of the projected affine chart, with ordinate outermost. -/
private def chartPull : K[X][X] →+* J.axisRing c :=
  eval₂RingHom (axisAlgebraMap hX) (axisOrdinate hP)

private def reading {A : Type} [CommRing A] (τ : K →+* A) (r s : A) : K[X][X] →+* A :=
  eval₂RingHom (eval₂RingHom τ r) s

private theorem reading_comp {A B : Type} [CommRing A] [CommRing B]
    (τ : K →+* A) (r s : A) (g : A →+* B) :
    g.comp (reading τ r s) = reading (g.comp τ) (g r) (g s) := by
  have he : g.comp (eval₂RingHom τ r) = eval₂RingHom (g.comp τ) (g r) := by
    apply Polynomial.ringHom_ext <;> simp
  apply RingHom.ext
  intro p
  simp only [reading, RingHom.comp_apply, coe_eval₂RingHom, hom_eval₂, he]

private theorem chart_point {A : Type} [CommRing A] [IsLocalRing A]
    (ρ : ℂ →+* A) (aff : IsAffineOpen (J.axisOpen c))
    (f : J.axisRing c →+* A) (r s : A)
    (hf : f.comp (chartPull hX hP) = reading (ρ.comp σ) r s) :
    ∃ z : D.X.pt A, D.π.pt z = Sp.pt ρ ∧ b.hom.pt z = aff.genericPt.map f ∧
      z.support ∈ (J.baseChange b).movingChart (σ ∘ c) ∧
      z.eval ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) = r ∧
      z.eval ((J.baseChange b).ordinate (σ ∘ c)) = s := by
  refine read_chart_point hX hP b ρ aff f r s ?_ ?_
  · simpa only [chartPull, reading, RingHom.comp_assoc, eval₂RingHom_comp_C] using
      congrArg (fun u : K[X][X] →+* A => u.comp C) hf
  · simpa only [chartPull, reading, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X] using
      DFunLike.congr_fun hf X

private theorem complex_point (aff : IsAffineOpen (J.axisOpen c))
    (f : J.axisRing c →+* ℂ) (r s : ℂ)
    (hf : f.comp (chartPull hX hP) = reading σ r s) :
    ∃ z : D.ratPt, b.hom.pt z.val = aff.genericPt.map f ∧
      z.val.support ∈ (J.baseChange b).movingChart (σ ∘ c) ∧
      z.val.eval ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) = r ∧
      z.val.eval ((J.baseChange b).ordinate (σ ∘ c)) = s := by
  obtain ⟨z, hz, he, hc, hr, hs⟩ :=
    chart_point hX hP b (RingHom.id ℂ) aff f r s (by simpa using hf)
  exact ⟨⟨z, hz⟩, he, hc, hr, hs⟩

private theorem jet_point (aff : IsAffineOpen (J.axisOpen c))
    {f : J.axisRing c →+* ℂ} {z : D.ratPt} (hz : b.hom.pt z.val = aff.genericPt.map f)
    (r s u v : ℂ) (g : J.axisRing c →+* ℂ[ε])
    (hg : g.comp (chartPull hX hP) =
      reading ((algebraMap ℂ ℂ[ε]).comp σ) (⟨r, u⟩ : ℂ[ε]) (⟨s, v⟩ : ℂ[ε]))
    (hred : (DualNumber.red ℂ).comp g = f) :
    ∃ t : D.π.Tangent z.val, b.hom.pt t.dualPt = aff.genericPt.map g ∧
      t.raw ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) = u ∧
      t.raw ((J.baseChange b).ordinate (σ ∘ c)) = v := by
  obtain ⟨w, hw, he, _, hr, hs⟩ :=
    chart_point hX hP b (algebraMap ℂ ℂ[ε]) aff g _ _ hg
  have red : w.map (DualNumber.red ℂ) = z.val := by
    refine b.pb.pt_ext ?_ ?_
    · rw [Scheme.pt.pt_map, he, Scheme.pt.map_map, hred, hz]
    · rw [Scheme.pt.pt_map, hw, Sp.pt_map, z.property]
      congr 1
  obtain ⟨t, rfl⟩ := Scheme.Hom.Tangent.exists_dualPt (f := D.π) w red (by
    rw [hw, z.property, Sp.pt_map, RingHom.comp_id])
  rw [Scheme.Hom.Tangent.eval_dualPt] at hr hs
  exact ⟨t, he, congrArg TrivSqZeroExt.snd hr, congrArg TrivSqZeroExt.snd hs⟩

private theorem unique_character (aff : IsAffineOpen (J.axisOpen c))
    {f : J.axisRing c →+* ℂ} {r s : ℂ} (hf : f.comp (chartPull hX hP) = reading σ r s)
    (hoff : ∀ l, ¬ PSpace.Rep (PSpace.relPt (node (J.baseChange_plane_generates c d b hP) l))
      ![s, 1, r]) (f' : J.axisRing c →+* ℂ)
    (hf' : f'.comp (chartPull hX hP) = f.comp (chartPull hX hP)) : f' = f := by
  let g := J.baseChange_plane_generates c d b hP
  obtain ⟨p, hp, mp, rp, sp⟩ := complex_point hX hP b aff f r s hf
  obtain ⟨q, hq, mq, rq, sq⟩ := complex_point hX hP b aff f' r s (hf'.trans hf)
  apply generic_map_inj aff
  change aff.genericPt.map f' = aff.genericPt.map f
  rw [← hp, ← hq]
  by_cases e : p = q
  · rw [e]
  have vp := chart_rep g p mp
  have vq := chart_rep g q mq
  erw [rp, sp] at vp
  erw [rq, sq] at vq
  have h := PSpace.relPt_injective (vq.unique vp)
  exact (hoff (.inr ⟨_, p, q, e, rfl, h⟩) vp).elim

private theorem unique_jet (aff : IsAffineOpen (J.axisOpen c))
    {f : J.axisRing c →+* ℂ} {r s : ℂ} (hf : f.comp (chartPull hX hP) = reading σ r s)
    (hu : ∀ f' : J.axisRing c →+* ℂ,
      f'.comp (chartPull hX hP) = f.comp (chartPull hX hP) → f' = f)
    {p : D.ratPt} (hp : b.hom.pt p.val = aff.genericPt.map f)
    (hi : ∀ t : D.π.Tangent p.val,
      t.raw ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) = 0 →
      t.raw ((J.baseChange b).ordinate (σ ∘ c)) = 0 → t = 0)
    (g : J.axisRing c →+* ℂ[ε])
    (hg : g.comp (chartPull hX hP) =
      (algebraMap ℂ ℂ[ε]).comp (f.comp (chartPull hX hP))) :
    g = (algebraMap ℂ ℂ[ε]).comp f := by
  have red : (DualNumber.red ℂ).comp g = f := by
    refine hu _ ?_
    rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc]
    rfl
  rw [hf, reading_comp] at hg
  obtain ⟨t, ht, hx, hy⟩ := jet_point hX hP b aff hp r s 0 0 g hg red
  rw [hi t hx hy, Scheme.Hom.Tangent.zero_dualPt, Scheme.pt.pt_map, hp,
    Scheme.pt.map_map] at ht
  exact generic_map_inj aff ht.symm

private def direction (σ : K →+* ℂ) (r s u v : ℂ) : K[X][X] →+* ℂ[ε] :=
  reading ((algebraMap ℂ ℂ[ε]).comp σ) (⟨r, u⟩ : ℂ[ε]) (⟨s, v⟩ : ℂ[ε])

private theorem direction_red (σ : K →+* ℂ) (r s u v : ℂ) :
    (DualNumber.red ℂ).comp (direction σ r s u v) = reading σ r s := by
  erw [direction, reading_comp]
  rfl

private theorem direction_X (σ : K →+* ℂ) (r s u v : ℂ) :
    direction σ r s u v X = (⟨s, v⟩ : ℂ[ε]) := by
  unfold direction reading
  exact eval₂_X ..

/-- At a singular point the curve equation itself must vanish. This includes
points on the joining line, by the first-order test in the ordinate. -/
private theorem curve_value {H : K[X][X]} {r s : ℂ}
    (h : direction σ r s 0 1 (X * H) = 0) : reading σ r s H = 0 := by
  by_contra hn
  have hu : IsUnit (direction σ r s 0 1 H) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← DualNumber.red_apply,
      ← RingHom.comp_apply, direction_red]
    exact isUnit_iff_ne_zero.mpr hn
  rw [map_mul, mul_comm, hu.mul_right_eq_zero, direction_X] at h
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg TrivSqZeroExt.snd h)

private theorem vanishes_on_kernel {H : K[X][X]}
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    {A : Type} [CommRing A] (g : K[X][X] →+* A) (he : g H = 0) :
    RingHom.ker (chartPull hX hP) ≤ RingHom.ker g := by
  intro p hp
  obtain ⟨q, rfl⟩ := (hk p).mp (RingHom.mem_ker.mp hp)
  rw [RingHom.mem_ker, map_mul, he, zero_mul]

/-- At a point off the joining line the missing labels would give a single
immersed preimage. Both coordinate directions would then lift to the curve. -/
theorem labelled_of_directions [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n)
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d)) {H : K[X][X]}
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (r s : ℂ) (hj : ∀ u v : ℂ,
      (X * H).eval₂ (eval₂RingHom ((algebraMap ℂ ℂ[ε]).comp σ)
        (⟨r, u⟩ : ℂ[ε])) (⟨s, v⟩ : ℂ[ε]) = 0) :
    ∃ l, PSpace.Rep (PSpace.relPt (node (J.baseChange_plane_generates c d b hP) l))
      ![s, 1, r] := by
  by_contra! hoff
  let g := J.baseChange_plane_generates c d b hP
  obtain ⟨aff, _, _, _, fin, _⟩ := axisChart_finite_free hX hd hn
  have hfin : (chartPull hX hP).Finite := by
    refine RingHom.Finite.of_comp_finite (f := C) ?_
    rw [chartPull, eval₂RingHom_comp_C]
    exact fin
  obtain ⟨f, hf⟩ := lift_algClosed_of_integral (RingHom.IsIntegral.of_finite hfin)
    (reading σ r s) (vanishes_on_kernel hX hP hk _ (curve_value (hj 0 1)))
  obtain ⟨p, hp, mp, rp, sp⟩ := complex_point hX hP b aff f r s hf
  have hs : s ≠ 0 := by
    intro he
    have hz : p.val.eval (J.baseChange b).coord = 0 := by
      have h := sp.trans he
      rw [ordinate, map_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (((J.baseChange b).scaled_unit _ p mp).map
        p.val.evalOs).ne_zero
    have hrep := chart_rep g p mp
    erw [rp, sp] at hrep
    exact hoff (.inl ⟨p, hz⟩) hrep
  have := b.smooth_π
  obtain ⟨_, hi, hdim⟩ := off_immersion (fun z => (b.rdim_π z).trans (hd _))
    T p mp (sp.trans_ne hs)
  have hu := unique_character hX hP b aff hf hoff
  have den := single_point_denominator _ hfin f hu (unique_jet hX hP b aff hf hu hp hi)
  have lift (u v : ℂ) : ∃ t : D.π.Tangent p.val,
      t.raw ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) = u ∧
      t.raw ((J.baseChange b).ordinate (σ ∘ c)) = v := by
    have he : direction σ r s u v (X * H) = 0 := hj u v
    have hunit : IsUnit (direction σ r s u v X) := by
      erw [direction_X, TrivSqZeroExt.isUnit_iff_isUnit_fst]
      exact isUnit_iff_ne_zero.mpr hs
    rw [map_mul, hunit.mul_right_eq_zero] at he
    obtain ⟨w, hw, hr⟩ := lift_dual_of_denominator _ f den (direction σ r s u v)
      ((direction_red ..).trans hf.symm) (vanishes_on_kernel hX hP hk _ he)
    obtain ⟨t, _, h₁, h₂⟩ := jet_point hX hP b aff hp r s u v w hw hr
    exact ⟨t, h₁, h₂⟩
  exact hdim ⟨lift 1 0, lift 0 1⟩

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
