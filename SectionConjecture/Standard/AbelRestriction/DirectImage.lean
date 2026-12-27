import SectionConjecture.Standard.AbelRestriction.BaseChange
import SectionConjecture.Standard.AbelRestriction.Exact
import SectionConjecture.Standard.AbelRestriction.Determinant
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-!
# The determinant of the space of sections

For a relatively acyclic line bundle, we compute the effect of base change, of twisting
by a line from the base, and of adding the divisor of a section. These are the three
operations needed for the determinant construction in `AbelRestriction.Construction`.
-/

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.JacobianExistence.AbelRestriction

variable {X S Z T : Scheme.{0}} {f : X ⟶ S} {g : Z ⟶ T}
  {i : Z ⟶ X} {u : T ⟶ S}

/-- The determinant class of the direct image. We evaluate it only when the direct
image is locally free of constant rank. -/
noncomputable def detPush (f : X ⟶ S) (c : X.Pic) : S.Pic :=
  (c.rep.toMod.fwd f).detPic

/-- Compute the determinant using any representative with locally free direct image. -/
lemma detPush_eq {L : X.Line} {c : X.Pic} (hc : X.pic L = c) {n : ℕ}
    (h : (L.toMod.fwd f).VBOfRank n) :
    detPush f c = (L.toMod.fwd f).detPic := by
  obtain ⟨e⟩ := LineBundle.isomorphic_iff_equiv.mp
    (X.pic_eq.mp (hc.trans (X.pic_rep c).symm))
  exact (h.detPic_equiv (e.fwd f)).symm

/-- The projection formula computes the contribution of a line from the base. -/
lemma detPush_twist {L : X.Line} {n : ℕ} (h : (L.toMod.fwd f).VBOfRank n) (R : S.Pic) :
    detPush f (X.pic L + f.picMap R) = detPush f (X.pic L) + n • R := by
  obtain ⟨N, rfl⟩ := S.pic_surjective R
  let e := L.toMod.fwdTwist f N
  have he : ((f.lineMap N * L).toMod.fwd f).VBOfRank n := (h.twist N).of_equiv e
  have ep : X.pic (f.lineMap N * L) = X.pic L + f.picMap (S.pic N) := by
    rw [Scheme.pic_mul, Scheme.Hom.picMap_pic, add_comm]
  rw [detPush_eq ep he, detPush_eq rfl h]
  exact ((h.twist N).detPic_equiv e).symm.trans (h.detPic_twist N)

/-- Relative acyclicity persists after a Cartesian change of base. -/
lemma acyclic_pull {L : X.Line} (h : RelativeAcyclic f L) (sq : IsPullback i g f u) :
    RelativeAcyclic g (i.lineMap L) := by
  intro R _ _ W j p v hv
  have a := h (hv.paste_horiz sq)
  rwa [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] at a

/-- Compatibility of the determinant with a change of parameter in an acyclic family. -/
lemma detPush_pull [IsProper f] [Flat f] [IsLocallyNoetherian S] [ConnectedSpace S]
    [IsLocallyNoetherian T] {L : X.Line} (h : RelativeAcyclic f L)
    (sq : IsPullback i g f u) :
    u.picMap (detPush f (X.pic L)) = detPush g (i.picMap (X.pic L)) := by
  obtain ⟨n, hn⟩ := h.vb_fwd
  let e := h.bc sq
  have he := (hn.pb u).of_equiv e
  rw [detPush_eq rfl hn, hn.detPic_pb, Scheme.Hom.picMap_pic, detPush_eq rfl he]
  exact (hn.pb u).detPic_equiv e

/-- Adding a section to a line with vanishing higher direct images adds the class
of the restriction of the new line to that section. -/
lemma detPush_cut [IsLocallyNoetherian S] {L G : X.Line} {s : X.Raw}
    (h : RelativeAcyclic f L) {n : ℕ} (hL : (L.toMod.fwd f).VBOfRank n)
    (z : S ⟶ X) (hz : z ≫ f = 𝟙 S)
    (hs : G.Reg s) (hr : ∀ x, IsRegular (s x)) (hG : z.IsHypersurface s) :
    ((G * L).toMod.fwd f).VBOfRank (n + 1) ∧
    detPush f (X.pic (G * L)) = detPush f (X.pic L) + z.picMap (X.pic (G * L)) := by
  let R := z.lineMap (G * L)
  have he := hG.shortExact_cut' (M := L.toMod) hs
    (fun x => L.vb.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mp (hr x)))
    (z.map𝒪.isBC_mapLine (G * L))
  have hp := he.fwd_of_acyclic f (fun {_} _ _ {_} {_} {_} {_} _ sq =>
    (h sq).of_equiv (ModSh.pbLine _ L).symm)
  have hR : ((R.toMod.fwd z).fwd f).VBOfRank 1 :=
    R.vbOfRank.of_equiv (ModSh.fwd_section_equiv f z hz R.toMod).symm
  have hM : ((G * L).toMod.fwd f).VBOfRank (n + 1) :=
    (PeriodRelations.CycleClass.SES.rank_middle
      ⟨hp.inj, hp.exact, hp.surj⟩ hL hR)
  refine ⟨hM, ?_⟩
  rw [detPush_eq rfl hM, detPush_eq rfl hL]
  exact (hp.detPic_add hL hR).trans (congrArg (_ + ·) (ModSh.detPic_fwd_section f z hz R))

end SectionConjecture.JacobianExistence.AbelRestriction
