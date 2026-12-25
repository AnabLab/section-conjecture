import SectionConjecture.Standard.AlgTrivialDegree
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Image

/-!
# Sections of algebraically trivial line bundles on a proper curve (#2306)

Let `X` be a proper, reduced and connected scheme of dimension at most one over a field, and `L` an
algebraically trivial line bundle on `X`. A nonzero global section of `L` vanishes nowhere, so it
trivializes `L` (`isUnit_of_algTrivial`). For irreducible `X` this is the fact that a line bundle
of degree `0` with a nonzero section is trivial (R. Hartshorne, *Algebraic Geometry*, IV.1.2). In
general, restrict to the integral closed subschemes `Z ⊆ X`: the restriction of `L` to `Z` is
algebraically trivial, so it has degree `0` and the section either vanishes on `Z` or generates `L`
at every point of `Z`. So the locus where the section generates `L` is stable under specialization
and generization, hence empty or equal to `X`, as `X` is connected. If it is empty, the section is
`0`, as `X` is reduced. (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990,
use this argument for 9.4/2.)
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD Topology

namespace SectionConjecture.AlgTrivialDegree

/-- A section of a line bundle on a reduced scheme that generates the bundle nowhere is `0`. -/
theorem eq_zero_of_forall_not_isUnit {X : Scheme.{0}} [IsReduced X] {L : X.Line} {s : X.Raw}
    (hs : L.Reg s) (h : ∀ x, ¬ IsUnit (s x)) : s = 0 := by
  funext x
  obtain ⟨u, hu⟩ := L.exists_frame' x
  have hv : IsUnit ((u⁻¹).val x) := (u⁻¹).isUnit.map (Pi.evalRingHom X.Os x)
  obtain ⟨U, hx, a, ha⟩ := hu.frame_iff'.mp (hs x)
  have ha0 : a = 0 := by
    rw [← basicOpen_eq_bot_iff a]
    refine le_bot_iff.mp fun y hy ↦ ?_
    obtain ⟨hyU, hy⟩ := X.mem_basicOpen'' a y |>.mp hy
    refine (h y ?_).elim
    have e : (u⁻¹).val y * s y = X.germOs U y hyU a := ha y hyU
    exact isUnit_of_mul_isUnit_right (e ▸ hy)
  have e : (u⁻¹).val x * s x = X.germOs U x hx a := ha x hx
  rw [ha0, map_zero] at e
  exact hv.mul_right_eq_zero.mp e

open PicCore in
/-- **A nonzero section of an algebraically trivial line bundle** on a proper, reduced and connected
scheme of dimension at most one over a field vanishes nowhere. -/
theorem isUnit_of_algTrivial {k : Type} [Field k] {X : SchFT k} [IsProper X.π] [IsReduced X.X]
    [ConnectedSpace X.X] (hd : Order.krullDim X.X ≤ 1) {L : X.X.Line}
    (hL : AlgTrivial X (X.X.pic L)) {s : X.X.Raw} (hs : L.Reg s) (h0 : s ≠ 0) (x : X.X) :
    IsUnit (s x) := by
  have := X.π.noetherian_dom
  have key (x y : X.X) (h : x ⤳ y) : IsUnit (s x) = IsUnit (s y) := by
    let i := (X.X.fromSpecResidueField x).imageι
    have : IsIntegral (X.X.fromSpecResidueField x).image :=
      Resolution.integral_image _
    have : IsSFT (i ≫ X.π) := { }
    let Z : SchFT k := ⟨_, i ≫ X.π⟩
    let j : Z ⟶ X := ⟨i, rfl⟩
    have : IsProper Z.π := inferInstanceAs (IsProper (i ≫ X.π))
    have : IsIntegral Z.X := ‹_›
    have hdZ : Order.krullDim Z.X ≤ 1 :=
      (Order.krullDim_le_of_strictMono i i.strictMono_of_isPreimmersion).trans hd
    have hdeg : (i.lineMap L).degree Z.π = 0 := by
      have := (hL.pull j).degree_eq_zero hdZ
      rwa [Scheme.Hom.picMap_pic, Scheme.Pic.degree_pic] at this
    have hr : Set.range i = closure {x} := by
      refine (Scheme.IdealSheafData.range_subschemeι _).trans ?_
      rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]
    obtain ⟨a, ha⟩ : x ∈ Set.range i := hr ▸ subset_closure rfl
    obtain ⟨b, hb⟩ : y ∈ Set.range i := hr ▸ h.mem_closure
    have hu (z : Z.X) (hz : IsUnit (i.rawMap s z)) : IsUnit (i.rawMap s) := by
      refine (hs.pull i).unit_of_degree_nonpos Z.π hdZ
        ((hs.pull i).isRegular fun e ↦ ?_) hdeg.le
      rw [e] at hz
      exact not_isUnit_zero hz
    have hi (z : Z.X) : IsUnit (i.rawMap s z) ↔ IsUnit (s (i z)) := i.isUnit_rawMap s z
    rw [← ha, ← hb, ← hi, ← hi]
    exact propext ⟨fun h ↦ Pi.isUnit_iff.mp (hu a h) b, fun h ↦ Pi.isUnit_iff.mp (hu b h) a⟩
  by_contra hx
  refine h0 (eq_zero_of_forall_not_isUnit hs fun y hy ↦ hx ?_)
  rwa [eq_of_specializes (fun x ↦ IsUnit (s x)) key x y]

end SectionConjecture.AlgTrivialDegree
