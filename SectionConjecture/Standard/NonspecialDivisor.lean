import SectionConjecture.Standard.HypersurfaceRigidity
import SectionConjecture.Standard.PointHilbert.Cartier
import SectionConjecture.Standard.PointHilbert.RelDimension
import SectionConjecture.Standard.ProperGlobalSections
import SectionConjecture.Standard.ReducedCurveH1
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SerreVanishing
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Cut
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Length
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.FibTop
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Non-special divisors on reduced curves, without duality

Let `X` be a reduced connected projective curve over an algebraically closed field `κ`, and
`g = h¹(𝒪_X)`. `NonspecialDivisor.exists_divisor` gives an effective Cartier divisor `Z` of degree
`g`, contained in the smooth locus of `X`, with `h¹(𝒪(Z)) = 0`. This is the existence of the
divisor in S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, Lemma 9.3/4;
the proof here doesn't use duality or the normalization, and the singularities may be arbitrary.

Consider pairs `(L, σ)` of a line bundle `L` with `h¹(L) = 0` and a section `σ` that is a unit at
the finitely many bad points: the singular points and the generic points of the components.
* `exists_start`: there is such a pair, a section of a high power of an ample line bundle
  (Serre vanishing and prime avoidance).
* `descent`: if `h⁰(L) = n + 2`, there is such a pair with `h⁰ = n + 1`. For a section `s` that is
  not a multiple of `σ`, the function `s / σ` takes infinitely many values at smooth closed points
  (`infinite_values`), and all but finitely many values `c` give a section `s - c σ` that is again
  a unit at the bad points (`finite_bad`). It vanishes at a smooth closed point `p` with
  `σ(p) ≠ 0`. As `σ` doesn't vanish at `p`, `H⁰(L) → L(p)` is onto, so `L(-p)` has `h¹ = 0` and one
  section less (`split_point`), and `s - c σ` is a section of it.
* `exists_nonspecial`: so there is such a pair with `h⁰(L) = 1`. By Riemann–Roch the zero scheme of
  `σ` has degree `χ(L) - χ(𝒪_X) = 1 - (1 - g) = g`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence Filter Topology
open TopologicalSpace
open scoped nonZeroDivisors

namespace SectionConjecture.NonspecialDivisor

variable {κ : Type} [Field κ] {X : Scheme.{0}} (f : X ⟶ Sp κ) {L : X.Line} {s t σ : X.Raw}

section Reduced

variable [IsReduced X]

/-- On a reduced scheme, a section of a line bundle that is nowhere a unit is zero. -/
lemma eq_zero_of_forall_not_isUnit (hs : L.Reg s) (h : ∀ x, ¬ IsUnit (s x)) : s = 0 := by
  funext x
  obtain ⟨u, hu⟩ := L.exists_frame' x
  have hr := hu.frame_iff'.mp (hs x)
  obtain ⟨n, hn⟩ := hr.exists_pow_mul_eq_zero (X.regAt_one x) (Eventually.of_forall fun y hy ↦
    (h y (isUnit_of_mul_isUnit_right (x := (↑(u⁻¹) : X.Raw) y) hy)).elim)
  have : _root_.IsReduced (X.Os x) := isReduced_stalk_of_isReduced ..
  have h0 : (↑(u⁻¹) : X.Raw) x * s x = 0 := eq_zero_of_pow_eq_zero (by simpa using hn)
  exact ((Pi.isUnit_iff.mp (u⁻¹).isUnit x).mul_right_eq_zero).mp h0

/-- On a reduced locally noetherian scheme, a section of a line bundle that does not vanish at the
generic points of the irreducible components is a non-zero-divisor in every local ring. -/
lemma isRegular_of_isUnit_of_isMax [IsLocallyNoetherian X] (hs : L.Reg s)
    (h : ∀ x, IsMax x → IsUnit (s x)) (x : X) : IsRegular (s x) := by
  refine isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_right.mpr fun a ha ↦ ?_)
  obtain ⟨t, ht, rfl⟩ := X.exists_regAt a
  have h0 : ∀ᶠ y in 𝓝 x, t y * s y = 0 :=
    Sheets.RegAt.eventuallyEq (a := L.sheets) ((hs x).left_mul' ht) (L.regAt_zero x) ha
  have : _root_.IsReduced (X.Os x) := isReduced_stalk_of_isReduced ..
  obtain ⟨n, hn⟩ := ht.exists_pow_mul_eq_zero (X.regAt_one x) (by
    filter_upwards [eventually_eventually_nhds.mpr h0, ht.eventually] with y hy hty hu
    obtain ⟨z, hz, hm⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.sch_exists_max_ge y
    have hzy : z ⤳ y := hz
    have h1 : ∀ᶠ w in 𝓝 z, t w * s w = 0 := hy.filter_mono hzy
    have h2 : ∀ᶠ w in 𝓝 z, IsUnit (t w) :=
      (hty.line.eventually_isUnit hu).filter_mono hzy
    exact absurd h1.self_of_nhds ((h2.self_of_nhds.mul (h z hm)).ne_zero))
  exact eq_zero_of_pow_eq_zero (by simpa using hn)

end Reduced

section Bad

/-- At a point where `σ` does not vanish, `s - c σ` vanishes for at most one constant `c`. -/
lemma eq_of_not_isUnit {x : X} (hσ : IsUnit (σ x)) {c d : κ}
    (hc : ¬ IsUnit ((s - f.spCoord c * σ) x)) (hd : ¬ IsUnit ((s - f.spCoord d * σ) x)) :
    c = d := by
  by_contra hne
  have hu : IsUnit ((f.spCoord (c - d) * σ) x) :=
    (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map f.spCoord).map
      (Pi.evalRingHom _ x)).mul hσ
  have e : (f.spCoord (c - d) * σ) x =
      (s - f.spCoord d * σ) x + -((s - f.spCoord c * σ) x) := by
    simp only [map_sub, Pi.mul_apply, Pi.sub_apply]
    ring
  rw [e] at hu
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
  · exact hd h
  · exact hc ((IsUnit.neg_iff _).mp h)

/-- For all but finitely many constants `c`, the section `s - c σ` does not vanish at the points of
a finite set where `σ` does not vanish. -/
lemma finite_bad {B : Set X} (hB : B.Finite) (hσ : ∀ b ∈ B, IsUnit (σ b)) :
    {c : κ | ∃ b ∈ B, ¬ IsUnit ((s - f.spCoord c * σ) b)}.Finite := by
  have : {c : κ | ∃ b ∈ B, ¬ IsUnit ((s - f.spCoord c * σ) b)} =
      ⋃ b ∈ B, {c : κ | ¬ IsUnit ((s - f.spCoord c * σ) b)} := by
    ext; simp
  rw [this]
  exact hB.biUnion fun b hb ↦ Set.Subsingleton.finite fun c hc d hd ↦
    eq_of_not_isUnit f (hσ b hb) hc hd

lemma reg_sub (hs : L.Reg s) (hσ : L.Reg σ) (c : κ) : L.Reg (s - f.spCoord c * σ) :=
  hs.sub (hσ.left_mul' fun x ↦ f.regAt_spCoord c x)

/-- The local ring of the spectrum of a field `κ` is `κ`. -/
lemma surjective_spCoord (y : Sp κ) (a : (Sp κ).Os y) :
    ∃ c : κ, (𝟙 (Sp κ) : Sp κ ⟶ Sp κ).spCoord c y = a := by
  have : y.asIdeal.IsPrime := PrimeSpectrum.isPrime (R := κ) y
  obtain ⟨⟨c, d⟩, h⟩ := IsLocalization.surj y.asIdeal.primeCompl (Sp.osEquiv y a)
  have hd : (d : κ) ≠ 0 := fun h0 ↦ d.2 (h0 ▸ y.asIdeal.zero_mem)
  refine ⟨c * (d : κ)⁻¹, (Sp.osEquiv y).injective ?_⟩
  rw [Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap, RingHom.id_apply, Sp.osEquiv_raw, map_mul,
    ← h, mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, mul_one]

lemma eq_zero_of_not_isUnit (y : Sp κ) {a : (Sp κ).Os y} (ha : ¬ IsUnit a) : a = 0 := by
  obtain ⟨c, rfl⟩ := surjective_spCoord y a
  by_contra h
  have hc : c ≠ 0 := by
    rintro rfl
    exact h (congrFun (map_zero _) y)
  exact ha (((isUnit_iff_ne_zero.mpr hc).map (𝟙 (Sp κ) : Sp κ ⟶ Sp κ).spCoord).map
    (Pi.evalRingHom _ y))

/-- Over an algebraically closed field, a closed point where `σ` does not vanish is a zero of
`s - c σ` for some constant `c`. -/
lemma exists_not_isUnit [IsAlgClosed κ] [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x})
    (hσ : IsUnit (σ x)) : ∃ c : κ, ¬ IsUnit ((s - f.spCoord c * σ) x) := by
  obtain ⟨p, hp, y, rfl⟩ : ∃ p : Sp κ ⟶ X, p ≫ f = 𝟙 _ ∧ ∃ y, p y = x :=
    ⟨pointOfClosedPoint f x hx, pointOfClosedPoint_comp f x hx, IsLocalRing.closedPoint κ,
      pointOfClosedPoint_apply f x hx _⟩
  have hσ' : IsUnit (p.rawMap σ y) := hσ.map (p.mapOs y)
  -- the value of `s / σ` at `x`
  obtain ⟨c, hc⟩ : ∃ c : κ, (𝟙 (Sp κ) : Sp κ ⟶ Sp κ).spCoord c y = ↑(hσ'.unit⁻¹) * p.rawMap s y :=
    surjective_spCoord y _
  refine ⟨c, fun hu ↦ ?_⟩
  have hu := hu.map (p.mapOs y)
  have e : p.mapOs y ((s - f.spCoord c * σ) (p y)) =
      p.rawMap s y - (𝟙 (Sp κ) : Sp κ ⟶ Sp κ).spCoord c y * p.rawMap σ y := by
    rw [← hp, Scheme.Hom.comp_spCoord]
    simp only [Pi.sub_apply, Pi.mul_apply, map_sub, map_mul, Scheme.Hom.rawMap_apply]
  rw [e, hc, mul_right_comm, IsUnit.val_inv_mul, one_mul, sub_self] at hu
  exact not_isUnit_zero hu

end Bad

section Points

variable [IsAlgClosed κ] [IsReduced X] [ConnectedSpace X]

/-- Let `X` be reduced, connected and of finite type over an algebraically closed field, and `σ` a
section of a line bundle that is nonzero at a dense set of points and vanishes only at points whose
local ring is a domain. If a section `s` is not a multiple of `σ` by a constant, then infinitely
many constants `c` are values of `s / σ` at closed points of a given dense open subset. -/
lemma infinite_values [LocallyOfFiniteType f] [IsLocallyNoetherian X] (hs : L.Reg s)
    (hσ : L.Reg σ) (hreg : ∀ x, IsRegular (σ x))
    (hdom : ∀ x, ¬ IsUnit (σ x) → IsDomain (X.Os x)) (hne : ∀ c, s ≠ f.spCoord c * σ)
    (W : X.Opens) (hW : ∀ x, IsMax x → x ∈ W) :
    {c : κ | ∃ x ∈ W, IsClosed {x} ∧ IsUnit (σ x) ∧
      ¬ IsUnit ((s - f.spCoord c * σ) x)}.Infinite := by
  classical
  intro hfin
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let F := hfin.toFinset
  let P : X.Raw := ∏ c ∈ F, (s - f.spCoord c * σ)
  have hP : (L ^ F.card).Reg P := by
    have := LineBundle.reg_prod (I := F) (N := fun _ ↦ L) (f := fun c ↦ s - f.spCoord c * σ)
      fun c _ ↦ reg_sub f hs hσ c
    rwa [Finset.prod_const] at this
  -- the product `P` of the sections `s - c σ` vanishes at the closed points of an open dense set
  have hP0 : P = 0 := by
    refine eq_zero_of_forall_not_isUnit hP fun x hx ↦ ?_
    obtain ⟨z, hz, hm⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.sch_exists_max_ge x
    have hzx : z ⤳ x := hz
    have hz1 : z ∈ X.unitOpen P := hzx.mem_open (X.unitOpen P).isOpen (hP.mem_unitOpen.mpr hx)
    have hzc : z ∈ closure (X.unitOpen σ : Set X) := by
      obtain ⟨u, hu⟩ := L.exists_frame' z
      have := (hu.frame_iff'.mp (hσ z)).mem_closure_unitOpen
        (mul_mem (LineBundle.isUnit_apply (R := X.𝒪) _ _).mem_nonZeroDivisors
          (isRegular_iff_mem_nonZeroDivisors.mp (hreg z)))
      rwa [Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit, top_inf_eq] at this
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.mp hzc _ (X.unitOpen P ⊓ W).isOpen ⟨hz1, hW z hm⟩
    obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hyc⟩ := nonempty_inter_closedPoints
      (Z := (X.unitOpen P ⊓ W : X.Opens) ∩ (X.unitOpen σ : Set X)) ⟨w, hw, hw'⟩
      (((X.unitOpen P ⊓ W).isOpen.inter (X.unitOpen σ).isOpen).isLocallyClosed)
    have hyσ := hσ.mem_unitOpen.mp hy3
    obtain ⟨c, hc⟩ := exists_not_isUnit f (s := s) hyc hyσ
    have hcF : c ∈ F := hfin.mem_toFinset.mpr ⟨y, hy2, hyc, hyσ, hc⟩
    have h : IsUnit ((∏ c ∈ F, (s - f.spCoord c * σ)) y) := hP.mem_unitOpen.mp hy1
    rw [Finset.prod_apply] at h
    exact hc (IsUnit.prod_iff.mp h c hcF)
  -- so in every local ring one of the factors is zero
  let E (c : κ) : Set X := {x | (s - f.spCoord c * σ) x = 0}
  have hE (c : κ) : IsOpen (E c) := isOpen_iff_mem_nhds.mpr fun x hx ↦
    Sheets.RegAt.eventuallyEq (a := L.sheets) (reg_sub f hs hσ c x) (L.regAt_zero x) hx
  have hdisj {c d : κ} {x : X} (hc : x ∈ E c) (hd : x ∈ E d) : c = d := by
    by_contra hne
    have hu : IsUnit (f.spCoord (c - d) x) :=
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map f.spCoord).map (Pi.evalRingHom _ x)
    have e : f.spCoord (c - d) x * σ x = 0 := by
      have hc : s x - f.spCoord c x * σ x = 0 := hc
      have hd : s x - f.spCoord d x * σ x = 0 := hd
      rw [map_sub, Pi.sub_apply]
      linear_combination hd - hc
    exact (hu.isRegular.mul (hreg x)).ne_zero e
  have hcov (x : X) : ∃ c, x ∈ E c := by
    have h : ∏ c ∈ F, (s - f.spCoord c * σ) x = 0 := by
      rw [← Finset.prod_apply]; exact congrFun hP0 x
    by_cases hx : IsUnit (σ x)
    · by_contra! hn
      by_cases hb : ∃ c, ¬ IsUnit ((s - f.spCoord c * σ) x)
      · obtain ⟨c, hc⟩ := hb
        have h' : ∀ d ≠ c, IsUnit ((s - f.spCoord d * σ) x) := fun d hd ↦ by
          by_contra hd'
          exact hd (eq_of_not_isUnit f hx hd' hc)
        by_cases hcF : c ∈ F
        · rw [← Finset.mul_prod_erase _ _ hcF] at h
          refine hn c ((IsUnit.mul_left_eq_zero ?_).mp h)
          exact (IsUnit.prod_iff.mpr fun d hd ↦ h' d (Finset.ne_of_mem_erase hd))
        · exact (IsUnit.prod_iff.mpr fun d hd ↦ h' d fun e ↦ hcF (e ▸ hd)).ne_zero h
      · push Not at hb
        exact (IsUnit.prod_iff.mpr fun d _ ↦ hb d).ne_zero h
    · have := hdom x hx
      obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.mp h
      exact ⟨c, hc⟩
  -- and `X` is connected
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨c, hc⟩ := hcov x₀
  have hcl : IsClopen (E c) := by
    refine ⟨⟨?_⟩, hE c⟩
    have : (E c)ᶜ = ⋃ d ∈ {d | d ≠ c}, E d := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun h ↦ ?_, fun ⟨d, hd, hx⟩ h ↦ hd (hdisj hx h)⟩
      obtain ⟨d, hd⟩ := hcov x
      exact ⟨d, fun e ↦ h (e ▸ hd), hd⟩
    rw [this]
    exact isOpen_biUnion fun d _ ↦ hE d
  refine hne c (funext fun x ↦ ?_)
  have : x ∈ E c := hcl.eq_univ ⟨x₀, hc⟩ ▸ Set.mem_univ x
  exact sub_eq_zero.mp this

end Points

section FiniteBad

/-- On a reduced curve of finite type over a perfect field, the points where the curve is not smooth
and the generic points of the irreducible components are finitely many. -/
lemma finite_not_smooth_or_isMax [PerfectField κ] [LocallyOfFiniteType f] [IsReduced X]
    [NoetherianSpace X] (hd : Order.krullDim X ≤ 1) : {x | ¬ f.SmoothAt x ∨ IsMax x}.Finite := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine Set.Finite.union (s := {x | ¬ f.SmoothAt x}) (t := {x | IsMax x}) ?_ ?_
  · have hc : IsClosed {x | ¬ f.SmoothAt x} := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      exact (show f.SmoothAt x by simpa using hx).eventually.mono fun y hy ↦ by simpa using hy
    obtain ⟨S, hS, hcl, hirr, hU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
    rw [hU]
    refine hS.sUnion fun t ht ↦ Set.Subsingleton.finite ?_
    have hz := (hirr t ht).isGenericPoint_genericPoint (hcl t ht)
    have key (y : X) (hy : y ∈ t) : y = (hirr t ht).genericPoint := by
      set z := (hirr t ht).genericPoint
      have hzy : z ⤳ y := hz.specializes hy
      have hzn : ¬ f.SmoothAt z := by
        have : z ∈ {x | ¬ f.SmoothAt x} := hU ▸ Set.mem_sUnion_of_mem hz.mem ht
        exact this
      by_contra hne
      obtain ⟨w, hw⟩ := not_isMax_iff.mp fun hm ↦ hzn (f.smoothAt_of_isMax hm)
      have hyz : y < z := lt_of_le_not_ge (show y ≤ z from hzy) fun h ↦
        hne (Specializes.antisymm (show y ⤳ z from h) hzy).eq
      have h1 := Order.height_add_one_le hyz
      have h2 := Order.height_add_one_le hw
      have h3 : (2 : ℕ∞) ≤ Order.height w := by
        refine le_trans ?_ h2
        rw [← one_add_one_eq_two]
        exact add_le_add_left (le_trans (by simp) h1) 1
      have h4 := ((WithBot.coe_le_coe.mpr h3).trans (Order.height_le_krullDim w)).trans hd
      norm_num at h4
    exact fun a ha b hb ↦ (key a ha).trans (key b hb).symm
  · refine ((NoetherianSpace.finite_irreducibleComponents (α := X)).preimage
      (f := fun x ↦ closure {x}) ?_).subset fun x hx ↦ ?_
    · intro a _ b _ h
      exact (Specializes.antisymm (specializes_iff_closure_subset.mpr h.ge)
        (specializes_iff_closure_subset.mpr h.le)).eq
    · exact Scheme.component_iff.mpr ⟨x, hx, rfl⟩

end FiniteBad

section Descent

/-- A smooth closed point of a connected curve over an algebraically closed field is the zero
scheme of a section `τ` of a line bundle. -/
lemma exists_point_divisor [IsAlgClosed κ] [LocallyOfFiniteType f] [IsSeparated f]
    [ConnectedSpace X]
    (hd : Order.krullDim X = 1) {x : X} (hx : IsClosed {x}) (hs : f.SmoothAt x) :
    ∃ (p : Sp κ ⟶ X) (N : X.Line) (τ : X.Raw), p ≫ f = 𝟙 _ ∧ (∀ y, p y = x) ∧ N.Reg τ ∧
      (∀ x, IsRegular (τ x)) ∧ p.IsHypersurface τ := by
  let p := pointOfClosedPoint f x hx
  have hp : p ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hx
  have hpx : ∀ y, p y = x := pointOfClosedPoint_apply f x hx
  have hcl : IsClosedImmersion p := by
    have : IsClosedImmersion (p ≫ f) := hp ▸ inferInstance
    exact .of_comp p f
  obtain ⟨j, hj⟩ := PointHilbert.exists_iso_of_ker_eq p.ker.subschemeι p
    (Scheme.IdealSheafData.ker_subschemeι _)
  have he : p.ker.subschemeι ≫ f = j.hom := by rw [← hj, Category.assoc, hp, Category.comp_id]
  have : Flat (p.ker.subschemeι ≫ f) := he ▸ inferInstance
  have : IsFinite (p.ker.subschemeι ≫ f) := he ▸ inferInstance
  have hc := PointHilbert.isCartier f p.ker (by
    rintro _ ⟨z, rfl⟩
    have hz : p.ker.subschemeι z = x := by rw [← hj, Scheme.Hom.comp_apply, hpx]
    rw [hz]
    exact ⟨hs, PointHilbert.rdim_eq_one_of_field f hd hs⟩)
  obtain ⟨N, τ, hN, hτ⟩ := hc.exists_line
  refine ⟨p, N, τ, hp, hpx, hN, fun y ↦ isRegular_iff_mem_nonZeroDivisors.mpr ?_, ⟨hcl, hτ⟩⟩
  exact (hc.principal y).of_le_span (hτ y).le

/-- The raw function of a global section of a line bundle. -/
def secRaw (a : L.toMod.Sections) : X.Raw := fun x ↦ a x ()

/-- **Splitting off a point.** Let `σ` be a section of a line bundle `L` on a curve that vanishes at
a smooth rational point `p`, and suppose that some section of `L` does not vanish at `p`. If
`h¹(L) = 0`, then `L(-p)` has a section `σ'` with `σ = σ' τ`, where `τ` is the canonical section of
`𝒪(p)`, and `h¹(L(-p)) = 0`, `h⁰(L(-p)) + 1 = h⁰(L)`. -/
lemma split_point [IsProper f] (hd : Order.krullDim X ≤ 1) {p : Sp κ ⟶ X} (hp : p ≫ f = 𝟙 _)
    {N : X.Line} {τ : X.Raw} (hN : N.Reg τ) (hτ : ∀ x, IsRegular (τ x)) (hpτ : p.IsHypersurface τ)
    (hσ : L.Reg σ) (h0 : p.rawMap σ = 0) (hs : L.Reg s) (hsp : p.rawMap s ≠ 0)
    (h1 : L.toMod.h f 1 = 0) :
    ∃ σ' : X.Raw, (N⁻¹ * L).Reg σ' ∧ σ = τ * σ' ∧ (N⁻¹ * L).toMod.h f 1 = 0 ∧
      (N⁻¹ * L).toMod.h f 0 + 1 = L.toMod.h f 0 := by
  have := f.noetherian_dom
  have hdiv (x : X) : ∃ a, τ x * a = σ x := by
    by_cases hx : IsUnit (τ x)
    · exact (hx.dvd (a := σ x)).imp fun _ h ↦ h.symm
    obtain ⟨y, rfl⟩ := (hpτ.mem_range_iff x).mpr hx
    have h : σ (p y) ∈ p.ker.stalk (p y) := by
      have := hpτ.closed
      rw [p.stalk_ker]
      exact congrFun h0 y
    rw [hpτ.stalk, Ideal.mem_span_singleton] at h
    exact h.imp fun _ h ↦ h.symm
  choose σ' hσ' using hdiv
  have e : τ * (σ' : X.Raw) = σ := funext hσ'
  have hr : (N⁻¹ * L).Reg σ' :=
    hN.div (fun x ↦ isRegular_iff_mem_nonZeroDivisors.mp (hτ x)) (by
      rwa [mul_inv_cancel_left, e])
  have hχ := hpτ.euler_line_cut hN hτ f L
  have hpt : (p.lineMap L).euler (p ≫ f) = 1 := by
    have h : (Sp κ).pic (p.lineMap L) = 0 := HypersurfaceRigidity.pic_eq_zero_of_isLocalRing _
    rw [hp, ((Sp κ).pic_eq_zero.mp h).euler_eq, LineBundle.euler, LineBundle.toMod_one,
      ModSh.euler_self_sp]
  rw [hpt, LineBundle.euler, LineBundle.euler, ModSh.euler_dim_one _ _ hd,
    ModSh.euler_dim_one _ _ hd, h1] at hχ
  have hlt : (N⁻¹ * L).toMod.h f 0 < L.toMod.h f 0 := by
    let := Module.compHom L.toMod.Sections f.spSections
    let := Module.compHom (N⁻¹ * L).toMod.Sections f.spSections
    rw [← ModSh.finrank_sections, ← ModSh.finrank_sections]
    have : Module.Finite κ L.toMod.Sections := L.fp.finite_sections f
    have hmul (a : (N⁻¹ * L).toMod.Sections) : L.Reg (τ * secRaw a) := by
      have := hN.mul ((N⁻¹ * L).reg_sections a)
      rwa [mul_inv_cancel_left] at this
    let F : (N⁻¹ * L).toMod.Sections →ₗ[κ] L.toMod.Sections :=
      { toFun := fun a ↦ L.sectionOfReg _ (hmul a)
        map_add' := fun a b ↦ by
          ext x
          exact mul_add (τ x) (a x ()) (b x ())
        map_smul' := fun c a ↦ by
          ext x
          exact mul_left_comm (τ x) _ _ }
    have hF : Function.Injective F := fun a b h ↦ by
      ext x ⟨⟩
      exact (hτ x).left
        (show τ x * secRaw a x = τ x * secRaw b x from congrFun (congrArg secRaw h) x)
    have hF' : F.range ≠ ⊤ := fun htop ↦ by
      obtain ⟨a, ha⟩ := LinearMap.range_eq_top.mp htop (L.sectionOfReg s hs)
      refine hsp ?_
      have : s = τ * secRaw a :=
        funext fun x ↦ (congrArg (fun u : L.toMod.Sections ↦ u x ()) ha).symm
      rw [this, map_mul, hpτ.eq_zero, zero_mul]
    rw [← LinearMap.finrank_range_of_inj hF]
    exact Submodule.finrank_lt hF'
  exact ⟨σ', hr, e.symm, by omega, by omega⟩

/-- A section that is not a multiple of `σ` exists if `h⁰ ≥ 2`. -/
lemma exists_section (hσ : L.Reg σ) (h : 2 ≤ L.toMod.h f 0) :
    ∃ s : X.Raw, L.Reg s ∧ ∀ c, s ≠ f.spCoord c * σ := by
  by_contra! hn
  let := Module.compHom L.toMod.Sections f.spSections
  rw [← ModSh.finrank_sections] at h
  have : Module.finrank κ L.toMod.Sections ≤ 1 := by
    refine finrank_le_one (L.sectionOfReg σ hσ) fun w ↦ ?_
    obtain ⟨c, hc⟩ := hn _ (L.reg_sections w)
    refine ⟨c, ?_⟩
    ext x
    exact (congrFun hc x).symm
  omega

variable [IsAlgClosed κ] [IsProper f] [IsReduced X] [ConnectedSpace X]

/-- **The descent step.** Let `X` be a reduced connected proper curve over an algebraically closed
field and `σ` a section of a line bundle `L` with `h¹(L) = 0` that vanishes only at smooth closed
points. If `h⁰(L) ≥ 2`, there is such a pair with `h⁰` smaller by one. -/
theorem descent (hd : Order.krullDim X = 1) (hσ : L.Reg σ)
    (hu : ∀ x, ¬ f.SmoothAt x ∨ IsMax x → IsUnit (σ x)) (h1 : L.toMod.h f 1 = 0) {n : ℕ}
    (h0 : L.toMod.h f 0 = n + 2) :
    ∃ (L' : X.Line) (σ' : X.Raw), L'.Reg σ' ∧
      (∀ x, ¬ f.SmoothAt x ∨ IsMax x → IsUnit (σ' x)) ∧ L'.toMod.h f 1 = 0 ∧
      L'.toMod.h f 0 = n + 1 := by
  have := f.noetherian_dom
  obtain ⟨s, hs, hne⟩ := exists_section f hσ (by omega : 2 ≤ L.toMod.h f 0)
  let W : X.Opens := ⟨{x | f.SmoothAt x}, isOpen_iff_mem_nhds.mpr fun x hx ↦
    Scheme.Hom.SmoothAt.eventually hx⟩
  have hinf := infinite_values f hs hσ
    (isRegular_of_isUnit_of_isMax hσ fun x hx ↦ hu x (.inr hx))
    (fun x hx ↦ (not_not.mp fun h ↦ hx (hu x (.inl h)) : f.SmoothAt x).isDomain) hne W
    fun x hx ↦ f.smoothAt_of_isMax hx
  obtain ⟨c, ⟨x, hxW, hxc, hxσ, hxt⟩, hc⟩ :=
    (hinf.sdiff (finite_bad f (s := s) (finite_not_smooth_or_isMax f hd.le) hu)).nonempty
  obtain ⟨p, N, τ, hp, hpx, hN, hτ, hpτ⟩ := exists_point_divisor f hd hxc hxW
  obtain ⟨σ', hσ', e, h1', h0'⟩ := split_point f hd.le hp hN hτ hpτ (reg_sub f hs hσ c)
    (funext fun y ↦ eq_zero_of_not_isUnit y fun h ↦
      hxt (hpx y ▸ (p.isUnit_rawMap _ y).mp h)) hσ (fun h ↦
      ((p.isUnit_rawMap σ (IsLocalRing.closedPoint κ)).mpr (hpx _ ▸ hxσ)).ne_zero
        (congrFun h _)) h1
  refine ⟨_, σ', hσ', fun b hb ↦ ?_, h1', by omega⟩
  have hub : IsUnit ((s - f.spCoord c * σ) b) := by
    by_contra h
    exact hc ⟨b, hb, h⟩
  rw [e] at hub
  exact isUnit_of_mul_isUnit_right hub

omit [ConnectedSpace X] in
/-- On a reduced projective curve there is a section of a line bundle `L` with `h¹(L) = 0` that
vanishes only at smooth closed points: a section of a high power of an ample line bundle. -/
theorem exists_start [IsProjective f] (hd : Order.krullDim X ≤ 1) :
    ∃ (L : X.Line) (σ : X.Raw), L.Reg σ ∧
      (∀ x, ¬ f.SmoothAt x ∨ IsMax x → IsUnit (σ x)) ∧ L.toMod.h f 1 = 0 := by
  have := f.noetherian_dom
  obtain ⟨A, hA⟩ := IsProjective.exists_isAmple f
  have hv : (1 : X.Line).toMod.FP := (1 : X.Line).fp
  obtain ⟨n, ha, σ, hσ, -, hu, -⟩ := ((hv.eventually_acyclic_nat f hA).and
    (hA.eventually_avoid (U := ⊤) (finite_not_smooth_or_isMax f hd) fun _ _ ↦ trivial)).exists
  refine ⟨A ^ n, σ, hσ, fun x hx ↦ hσ.mem_unitOpen.mp (hu hx), ModSh.h_eq_zero f ?_⟩
  rw [← LineBundle.toMod_mul, mul_one] at ha
  exact ha 1 one_pos

/-- On a reduced connected projective curve over an algebraically closed field there is a section
of a line bundle `L` with `h¹(L) = 0` and `h⁰(L) = 1` that vanishes only at smooth closed points. -/
theorem exists_nonspecial [IsProjective f] (hd : Order.krullDim X = 1) :
    ∃ (L : X.Line) (σ : X.Raw), L.Reg σ ∧
      (∀ x, ¬ f.SmoothAt x ∨ IsMax x → IsUnit (σ x)) ∧ L.toMod.h f 1 = 0 ∧
      L.toMod.h f 0 = 1 := by
  have key (n : ℕ) : ∀ (L : X.Line) (σ : X.Raw), L.Reg σ →
      (∀ x, ¬ f.SmoothAt x ∨ IsMax x → IsUnit (σ x)) → L.toMod.h f 1 = 0 →
      L.toMod.h f 0 = n + 1 → ∃ (L : X.Line) (σ : X.Raw), L.Reg σ ∧
      (∀ x, ¬ f.SmoothAt x ∨ IsMax x → IsUnit (σ x)) ∧ L.toMod.h f 1 = 0 ∧
      L.toMod.h f 0 = 1 := by
    induction n with
    | zero => exact fun L σ h hu h1 h0 ↦ ⟨L, σ, h, hu, h1, h0⟩
    | succ n ih =>
      intro L σ h hu h1 h0
      obtain ⟨L', σ', h', hu', h1', h0'⟩ := descent f hd h hu h1 h0
      exact ih L' σ' h' hu' h1' h0'
  obtain ⟨L, σ, h, hu, h1⟩ := exists_start f hd.le
  -- `h⁰(L) ≠ 0`, as `σ ≠ 0`
  have h0 : L.toMod.h f 0 ≠ 0 := by
    rw [Ne, L.fp.h_zero_eq_zero_iff f]
    intro hsub
    obtain ⟨x⟩ : Nonempty X := inferInstance
    obtain ⟨z, -, hz⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.sch_exists_max_ge x
    exact (hu z (.inr hz)).ne_zero
      (congrFun (congrArg secRaw (Subsingleton.elim (L.sectionOfReg σ h) 0)) z)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact key n L σ h hu h1 hn

/-- **A non-special divisor in the smooth locus.** On a reduced connected projective curve `X` over
an algebraically closed field there is an effective Cartier divisor `Z` of degree `h¹(𝒪_X)`,
contained in the smooth locus, with `h¹(𝒪(Z)) = 0`. -/
theorem exists_divisor [IsProjective f] (hd : Order.krullDim X = 1) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X) (L : X.Line) (σ : X.Raw), L.Reg σ ∧ (∀ x, IsRegular (σ x)) ∧
      i.IsHypersurface σ ∧ IsFinite (i ≫ f) ∧ (∀ z, f.SmoothAt (i z)) ∧
      (RingSh.free Z.𝒪 Unit).h (i ≫ f) 0 = (RingSh.free X.𝒪 Unit).h f 1 ∧
      L.toMod.h f 1 = 0 := by
  have := f.noetherian_dom
  obtain ⟨L, σ, hσ, hu, h1, h0⟩ := exists_nonspecial f hd
  have hreg := isRegular_of_isUnit_of_isMax hσ fun x hx ↦ hu x (.inr hx)
  obtain ⟨Z, i, hi⟩ := hσ.exists_isHypersurface
  have := hi.closed
  have := (i ≫ f).noetherian_dom
  have hdZ : Order.krullDim Z ≤ 0 := hi.krullDim_le hreg (n := 0) (by simpa using hd.le)
  have : IsLocallyArtinian Z := IsLocallyArtinian.of_topologicalKrullDim_le_zero
    (by rwa [Scheme.topologicalKrullDim_eq])
  have : Finite Z := finite_of_compact_of_discrete
  have : LocallyQuasiFinite (i ≫ f) := .of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  refine ⟨Z, i, L, σ, hσ, hreg, hi, .of_isProper_of_locallyQuasiFinite _,
    fun z ↦ not_not.mp fun h ↦ hi.nonunit z (hu _ (.inl h)), ?_, h1⟩
  have h := hi.degree_eq_euler hσ hreg f hd.le
  have h2 := Standard.h_free_zero_eq_one f
  rw [Standard.ReducedCurveH1.h_free_unit] at h2 ⊢
  rw [Standard.ReducedCurveH1.h_free_unit]
  rw [LineBundle.degree, LineBundle.euler, LineBundle.euler, LineBundle.euler,
    ModSh.euler_dim_one _ _ hd.le, ModSh.euler_dim_one _ _ hd.le, ModSh.euler_dim_zero _ _ hdZ,
    LineBundle.toMod_one, LineBundle.toMod_one, h1, h0, h2] at h
  omega

end Descent

end SectionConjecture.NonspecialDivisor
