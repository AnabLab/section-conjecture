import SectionConjecture.LogBound.AbelianPanel.Logarithm

/-!
# Integral logarithmic calibration of the relative Betti marking

For #2720, relativepaths 23–53. At a chosen mark the restriction of a relative class and its reading on the
chosen logarithm determine the class. Construct the normalized lifts integrally
and compare them with the rational frame at the base mark.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type}

/-- Integral absolute classes on the fixed variety, transported to a marked fibre. -/
def constantBettiInt {i : ℤ} (v : H.Mark)
    (b : Basis ι ℤ ((single G.alg).HB (base H) ℤ i)) :
    Basis ι ℤ ((single (overHall G)).HB (H.seat (H.loc v)) ℤ i) :=
  b.map ((Along.isCart_singleCart (G.alg.cart (toE H))).pullBEquiv ℤ i (seat_over H v))

lemma cast_constantBettiInt (v : H.Mark)
    (b : Basis ι ℤ ((single G.alg).HB (base H) ℤ 1))
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (ha : ∀ i, (single G.alg).castB (base H) 1 ℤ ℚ (b i) = a i) (i : ι) :
    (single (overHall G)).castB (H.seat (H.loc v)) 1 ℤ ℚ (constantBettiInt v b i) =
      constantBetti v a i := by
  let f := Along.singleCart (G.alg.cart (toE H))
  exact (f.coeffB_pullB 1 (seat_over H v) (algebraMap ℤ ℚ) (b i)).trans
    (congrArg (f.pullB ℚ 1 (seat_over H v)) (ha i))

private lemma reading_coeff {A : Type} [CommRing A] {s : A →+* ℂ}
    {X : SchFT ℂ} {x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)}
    {U V : Cell (SchFT A)} (f : V ⟶ U) (g : Along (TwoMarks.cell x) V (Sp.map s))
    (p : TwoMarks.Route x (Sp.pt (RingHom.id ℂ)))
    {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (a : U.HB (Sp.pt s) R 1) :
    TwoMarks.reading f g p T (U.coeffB (Sp.pt s) 1 φ a) = φ (TwoMarks.reading f g p R a) := by
  simp only [TwoMarks.reading, LinearMap.comp_apply, ← coeffB_pullB, ← Along.coeffB_pullB]
  exact TwoMarks.read_coeff _ _ _ _ φ _

section Reading

variable (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    [ExpTheory] (v : H.Mark) (z : E.total.Lie (base H))
    (hz : E.total.exp (base H) z = atMark E.total Z v)

local notation "Y₀" => E.p.pt _ Z
local notation "s₀" => H.seat (H.loc v)
local notation "D₀" => difference (sectionOf G 0) (sectionOf G Y₀)

/-- The positive boundary class has reading one, over the integers as well. -/
lemma logRead_boundary (R : Type) [CommRing R] (r : R) :
    logRead E Z v z hz R
      (δB s₀ R D₀ (show (0 : ℤ) + 1 = 1 from rfl) (unitB s₀ R r)) = r := by
  change TwoMarks.read (fieldMarks Z (H.eval v)) _ R (logRoute v Z z hz)
    ((fieldAlong Z (H.eval v)).pullB R 1 (hol_pt_comp (RingHom.id_comp (H.eval v)))
      (pullB (Sp.pt (H.eval v)) R 1 (onSections (section_zero E.p) (section_map E.p Z))
        (δB (Sp.pt (H.eval v)) R D₀
          (show (0 : ℤ) + 1 = 1 from rfl) (unitB (Sp.pt (H.eval v)) R r)))) = r
  rw [pullB_boundary]
  have e := TwoMarks.pullB_boundary _ (fieldMarks_comm Z (H.eval v)) R
    (hol_pt_comp (RingHom.id_comp (H.eval v))) r
  exact (congrArg (TwoMarks.read _ _ R (logRoute v Z z hz)) e).trans
    (TwoMarks.read_boundary _ _ _ _ _)

lemma logRead_cast_int (x : (relative Y₀).HB s₀ ℤ 1) :
    logRead E Z v z hz ℚ ((relative Y₀).castB s₀ 1 ℤ ℚ x) =
      algebraMap ℤ ℚ (logRead E Z v z hz ℤ x) := by
  exact reading_coeff (extensionMap E Z) (fieldAlong Z (H.eval v))
    (logRoute v Z z hz) (algebraMap ℤ ℚ) x

/-- The two readings separate relative classes, including over finite rings. -/
lemma eq_of_restrict_logRead (R : Type) [CommRing R]
    {x y : (relative Y₀).HB s₀ R 1}
    (hg : pullB s₀ R 1 (inCone D₀) x = pullB s₀ R 1 (inCone D₀) y)
    (hq : logRead E Z v z hz R x = logRead E Z v z hz R y) : x = y := by
  have ex := exact_δS_pullS (SFT.anFunctor s₀) R D₀ (show (0 : ℤ) + 1 = 1 from rfl)
  obtain ⟨u, hu⟩ := (ex (x - y)).mp (by rw [map_sub]; exact sub_eq_zero.mpr hg)
  obtain ⟨r, rfl⟩ := (unitB s₀ R).surjective u
  have hr : r = 0 := by
    rw [← logRead_boundary E Z v z hz R r]
    change δB s₀ R D₀ (show (0 : ℤ) + 1 = 1 from rfl) (unitB s₀ R r) = x - y at hu
    rw [hu, map_sub, hq, sub_self]
  apply sub_eq_zero.mp
  rw [← hu, hr, map_zero, map_zero]

set_option maxHeartbeats 400000 in
/-- Lift a prescribed integral absolute basis. The distinguished vector is the
boundary of one and every other vector integrates to zero on the chosen path. -/
theorem integral_log_basis (h : G.Good)
    (a : Basis ι ℤ ((single G.alg).HB (base H) ℤ 1)) :
    ∃ b : Basis (Unit ⊕ ι) ℤ ((relative Y₀).HB s₀ ℤ 1),
      b (.inl ()) = δB s₀ ℤ D₀ (show (0 : ℤ) + 1 = 1 from rfl) (unitB s₀ ℤ 1) ∧
      (∀ j, pullB s₀ ℤ 1 (inCone D₀) (b (.inr j)) = constantBettiInt v a j) ∧
      ∀ j, logRead E Z v z hz ℤ (b (.inr j)) = 0 := by
  have := (h.exp_surjective (base H)).pathConnectedSpace (G.continuous_exp (base H))
  let b₀ := (Basis.singleton Unit ℤ).map
    (Betti.constEquiv (G.pt (base H)) ℤ ℤ ≪≫ₗ (G.singlePt (base H) ℤ 0).symm)
  let pt := (Basis.singleton Unit ℤ).map (unitB s₀ ℤ)
  have : Nonempty ((SFT.base (Sp H.A)).pt s₀) := ⟨SFT.basePt _⟩
  have : Subsingleton (Betti.cohom ℤ ((SFT.base (Sp H.A)).pt s₀) 1) :=
    Betti.cohom_subsingleton_contractible (by decide)
  have h₁ := (singleB s₀ ℤ 1 (SFT.base _)).injective.subsingleton
  let f := δB s₀ ℤ D₀ (show (0 : ℤ) + 1 = 1 from rfl)
  let g := pullB s₀ ℤ 1 (inCone D₀)
  let q := logRead E Z v z hz ℤ
  have hh : Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g :=
    exact_coeff (sectionOf G 0) (sectionOf G Y₀) ℤ (Betti.via (SFT.anFunctor s₀) ℤ)
      pt (constantBettiInt (G := G) v b₀) h₁
  obtain ⟨hi, he, hs⟩ := hh
  have hq : q (f (pt ())) = 1 := by
    rw [show pt () = unitB s₀ ℤ 1 by simp only [pt, Basis.map_apply, Basis.singleton_apply]]
    exact logRead_boundary E Z v z hz ℤ 1
  choose x hx using fun j => hs (constantBettiInt v a j)
  let y (j : ι) := x j - q (x j) • f (pt ())
  have hy (j : ι) : g (y j) = constantBettiInt v a j := by
    unfold y
    rw [map_sub, hx, map_smul, he.apply_apply_eq_zero, smul_zero, sub_zero]
  obtain ⟨b, hb, hb'⟩ := specified_basis f g hi he pt (constantBettiInt v a) y hy
  refine ⟨b, ?_, fun j => (congrArg g (hb' j)).trans (hy j), ?_⟩
  · exact hb.trans (congrArg f (show pt () = unitB s₀ ℤ 1 by
      simp only [pt, Basis.map_apply, Basis.singleton_apply]))
  · intro j
    refine (congrArg q (hb' j)).trans ?_
    unfold y
    rw [map_sub, map_smul, hq, smul_eq_mul, mul_one, sub_self]

set_option maxHeartbeats 400000 in
/-- The pullback and period row retained by `logarithmic_frame` force the
rational path readings to vanish, at any mark admitting that logarithm. -/
theorem Framed.logRead_zero_of_row [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)}
    (F : Framed Y₀ a d) (h : G.AbVar) (hb : E.total.Balanced (base H))
    (ℓ : ι → Dual H.E E.total.ratLie)
    (hc : ∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z)
    (hr : ∀ j, (F.P.P v).val (.inl ()) (.inr j) = extendDual (base H) (ℓ j) z) :
    ∀ j, logRead E Z v z hz ℚ (F.m.b v (.inr j)) = 0 := by
  obtain ⟨Ω, ho⟩ := ground_period h a d
  let q := logRead E Z v z hz ℚ
  have hfirst : q (F.m.b v (.inl ())) = 1 := by
    rw [F.first_at]
    exact logRead_unit E Z v z hz
  let w : ι → ℂ := fun i => (q (F.m.b v (.inr i)) : ℂ)
  have hw : w = 0 := by
    apply Matrix.vecMul_injective_of_isUnit Ω.isUnit
    funext j
    have hp := F.period_action v q (logRead E Z v z hz ℂ)
      (fun x => TwoMarks.reading_cast (extensionMap E Z) (fieldAlong Z (H.eval v))
        (logRoute v Z z hz) x) (.inr j)
    rw [logRead_period E Z v z hz h hb (ℓ j) _ (hc j), F.period_matrix ho v] at hp
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hfirst, Rat.cast_one, mul_one, hr] at hp
    change (w ᵥ* Ω.val) j = ((0 : ι → ℂ) ᵥ* Ω.val) j
    rw [Matrix.zero_vecMul, Pi.zero_apply]
    refine Eq.trans ?_ (add_left_cancel (hp.trans (add_zero _).symm))
    exact Finset.sum_congr rfl fun i _ => mul_comm (w i) (Ω.val i j)
  intro j
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero]
  exact congrFun hw j

end Reading

section Comparison

private lemma integral_of_cast_basis {M V κ : Type} [AddCommGroup M] [AddCommGroup V]
    [Module ℚ V] (f : M →ₗ[ℤ] V) (a : Basis κ ℤ M) (b : Basis κ ℚ V)
    (ha : ∀ i, f (a i) = b i) :
    OAI.NumberTheory.Transcendence.IntegralBasis f b := by
  change Submodule.span ℤ (Set.range b) = LinearMap.range f
  rw [show ⇑b = f ∘ a from funext fun i => (ha i).symm, Set.range_comp,
    ← Submodule.map_span, a.span_eq, Submodule.map_top]

variable (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    [ExpTheory] (z : E.total.Lie (base H))
    (hz : E.total.exp (base H) z = atMark E.total Z H.zero)
    [Fintype ι] [DecidableEq ι]

local notation "Y₀" => E.p.pt _ Z
local notation "s₀" => H.seat (H.loc H.zero)
local notation "D₀" => difference (sectionOf G 0) (sectionOf G Y₀)

set_option maxHeartbeats 400000 in
/-- The normalized rational panel uses the integral lattice at every mark.
Only the logarithmic reading at the base mark is needed. -/
theorem Framed.lattice_of_logRead (h : G.AbVar)
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)}
    (F : Framed Y₀ a d)
    (b : Basis ι ℤ ((single G.alg).HB (base H) ℤ 1))
    (ha : ∀ i, (single G.alg).castB (base H) 1 ℤ ℚ (b i) = a i)
    (hq : ∀ i, logRead E Z H.zero z hz ℚ (F.m.b H.zero (.inr i)) = 0) :
    F.m.Lattice := by
  have := BettiMarkingLaws.holds
  apply BettiMarkingLaws.integral_basis
    (BettiMarkingLaws.solid (compatible_eCell G h Y₀)) F.m H.zero
  obtain ⟨c, hc, hr, hq'⟩ := integral_log_basis E Z H.zero z hz h.toGood b
  apply integral_of_cast_basis ((relative Y₀).castB s₀ 1 ℤ ℚ) c (F.m.b H.zero)
  intro i
  apply eq_of_restrict_logRead E Z H.zero z hz ℚ
  · refine (coeffB_pullB s₀ 1 (inCone D₀) (algebraMap ℤ ℚ) (c i)).symm.trans ?_
    cases i with
    | inl u =>
      cases u
      have eℤ := exact_δS_pullS (SFT.anFunctor s₀) ℤ D₀ (show (0 : ℤ) + 1 = 1 from rfl)
      have eℚ := exact_δS_pullS (SFT.anFunctor s₀) ℚ D₀ (show (0 : ℤ) + 1 = 1 from rfl)
      rw [hc, F.firstB]
      have hℤ : pullB s₀ ℤ 1 (inCone D₀)
          (δB s₀ ℤ D₀ (show (0 : ℤ) + 1 = 1 from rfl) (unitB s₀ ℤ 1)) = 0 :=
        eℤ.apply_apply_eq_zero _
      rw [hℤ, map_zero]
      exact (eℚ.apply_apply_eq_zero _).symm
    | inr j =>
      exact (congrArg ((single (overHall G)).coeffB s₀ 1 (algebraMap ℤ ℚ)) (hr j)).trans
        ((cast_constantBettiInt H.zero b a ha j).trans (F.restB j).symm)
  · refine (logRead_cast_int E Z H.zero z hz (c i)).trans ?_
    cases i with
    | inl u =>
      cases u
      rw [hc, logRead_boundary, map_one, F.firstB, logRead_unit]
    | inr j => rw [hq', map_zero, hq]

end Comparison

section Absolute

variable [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    [Finite ι] [DecidableEq ι]

/-- The integral dual of the cycle basis gives precisely the rational Betti
basis used in the period comparison. -/
theorem integral_absolute_basis (m : G.Mark (base H) ι) (hm : m.Integral) :
    ∃ b : Basis ι ℤ ((single G.alg).HB (base H) ℤ 1),
      ∀ i, (single G.alg).castB (base H) 1 ℤ ℚ (b i) = m.betti i := by
  let r := G.bettiRule (base H)
  let b := (m.basisInt hm).dualBasis.map (r.Z (R := ℤ)).symm
  refine ⟨b, fun i => (r.Q (R := ℚ)).injective ?_⟩
  apply m.basisRat.ext
  intro j
  have hinc : G.incQ (base H) (m.basisInt hm j) = m.basisRat j := by
    apply Subtype.ext
    rw [AGp.incQ_val, m.coe_basisInt, m.coe_basisRat]
  change r.Q ((single G.alg).castB (base H) 1 ℤ ℚ (b i)) (m.basisRat j) =
    r.Q (r.basis m.basisRat i) (m.basisRat j)
  rw [AGp.BettiRule.Q_basis_apply, ← hinc, AGp.BettiRule.Q_inc, castB_apply,
    AGp.BettiRule.Z_post, show r.Z (b i) = (m.basisInt hm).dualBasis i by
      rw [show b i = (r.Z (R := ℤ)).symm ((m.basisInt hm).dualBasis i) from
        Basis.map_apply _ _ _, LinearEquiv.apply_symm_apply],
    Basis.dualBasis_apply, hinc, Basis.repr_self_apply, Basis.repr_self_apply]
  split <;> simp

end Absolute

end SectionConjecture.LogBound.AbelianPanel
