import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData
import OAI.NumberTheory.Transcendence.Geo.Log.Comparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Charts
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Arithmetic naturality for an endomorphism of one marked fibre

Only the fibre needs to carry the endomorphism. Pass to its complex
base change, where a single étale endomorphism works for both complex
places. The marking law for a conjugacy and uniqueness of coordinates
then give the square in the original marking.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.LegendreBlock

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open _root_.AlgebraicGeometry CategoryTheory Cell Module Matrix

variable {p : ℕ} [Fact p.Prime] {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    {K : Type} [Field K] {Y : Cell (SchFT K)}

local notation "ι" => algebraMap ℚ ℚ_[p]

/-- Pullback by the endomorphism after base change is independent of
the complex place used to lift a Betti class. -/
private lemma endo_lift [ArtinKit] (d : Y ⟶ Y) (x : K →+* ℂ)
    {t : (Sp ℂ).pt ℂ} {s : (Sp K).pt ℂ} (h : (Sp.map x).pt t = s)
    (v : Y.HB s ℚ i) :
    pullETX (SFT.forget _) p i (bchMap (Sp.map x) d)
      ((Y.bc (Sp.map x)).etLift p i h v) =
    (Y.bc (Sp.map x)).etLift p i h (Cell.pullB s ℚ i d v) := by
  rw [← Along.etLift_lcomp, Along.bc_naturality, Along.etLift_rcomp]

private lemma endo_square [ArtinKit] (d : Y ⟶ Y) (x : K →+* ℂ)
    {z w : (Sp ℂ).pt ℂ} {s t : (Sp K).pt ℂ}
    (hz : (Sp.map x).pt z = s) (hw : (Sp.map x).pt w = t)
    (a : Basis n ℚ (Y.HB s ℚ i)) (b : Basis n ℚ (Y.HB t ℚ i))
    (A : Matrix n n ℚ_[p])
    (hA : Expresses A ((Y.bc (Sp.map x)).etLift p i hz ∘ a)
        ((Y.bc (Sp.map x)).etLift p i hw ∘ b)) :
    (LinearMap.toMatrix b b (Cell.pullB t ℚ i d)).map (ι) * A =
      A * (LinearMap.toMatrix a a (Cell.pullB s ℚ i d)).map (ι) := by
  let T := pullETX (SFT.forget _) p i (bchMap (Sp.map x) d)
  have left := (Expresses.toMatrix a a (Cell.pullB s ℚ i d)).mapₛₗ
    ((Y.bc (Sp.map x)).etLift p i hz)
  have right := (Expresses.toMatrix b b (Cell.pullB t ℚ i d)).mapₛₗ
    ((Y.bc (Sp.map x)).etLift p i hw)
  have act := hA.map T
  simp only [T, Function.comp_apply, endo_lift] at act
  exact (act.trans right).unique (left.trans hA)
    (b.formsBasis.map_bc ((Y.isCart_bc _).isBC_etLift p i hw)).linearIndependent

variable {H : Hall} {X : Cell (SchFT H.A)} {m : Marking H n X i}
    {R : ArithmeticSystem p H n} {f : H.A →+* K} {u : Along Y X (Sp.map f)}

/-- When the two marks come from places of the same fibre model, its
endomorphism acts in the two induced bases by intertwining matrices.
For a fixed place and a single mark this is a commutation relation. -/
theorem fibre_endo_via (hm : m.DefinesArithmeticTransport R)
    (hu : u.IsCart) (d : Y ⟶ Y) (s t : H.Mark)
    (σ : ℂ →+* ℂ) (c : ∀ r, σ (H.loc s r) = H.loc t r)
    {x y : K →+* ℂ} (hx : (Sp.map f).pt (Sp.pt x) = H.seat (H.loc s))
    (hy : (Sp.map f).pt (Sp.pt y) = H.seat (H.loc t)) (xy : ∀ r, σ (x r) = y r)
    (a : Basis n ℚ (Y.HB (Sp.pt x) ℚ i)) (b : Basis n ℚ (Y.HB (Sp.pt y) ℚ i))
    (ha : ∀ j, u.pullB ℚ i hx (m.b s j) = a j)
    (hb : ∀ j, u.pullB ℚ i hy (m.b t j) = b j) :
    (LinearMap.toMatrix b b (Cell.pullB (Sp.pt y) ℚ i d)).map (ι) *
        (R.tr s t (H.via σ c)).val =
      (R.tr s t (H.via σ c)).val *
        (LinearMap.toMatrix a a (Cell.pullB (Sp.pt x) ℚ i d)).map (ι) := by
  let := BettiMarkingLaws.holds
  let := ArtinKit.assembled
  have h₀ : (Sp.map x).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt x := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  have hσ : (Sp.map x).pt (Sp.pt σ) = Sp.pt y := by
    rw [Sp.map_pt, Sp.toRingHom_pt, show σ.comp x = y from RingHom.ext xy]
  have e : Sp.map x ≫ Sp.map f = Sp.map (x.comp f) := (Sp.map_comp ..).symm
  let g := Y.bc (Sp.map x)
  have hg := (Y.isCart_bc (Sp.map x)).comp' hu _ e
  have hA := BettiMarkingLaws.conj hm hg s t σ c
    (x := RingHom.id ℂ) (y := σ) (Along.pt_comp' h₀ hx e) (Along.pt_comp' hσ hy e)
    (fun _ => rfl)
  refine endo_square d x h₀ hσ a b _ (hA.congr (fun j => ?_) (fun j => ?_))
  · exact (Along.etLift_comp' g u e p i h₀ hx (m.b s j)).trans
      (congrArg (g.etLift p i h₀) (ha j))
  · exact (Along.etLift_comp' g u e p i hσ hy (m.b t j)).trans
      (congrArg (g.etLift p i hσ) (hb j))

/-- The canonical Betti matrix of a fibre endomorphism in the marking.
The point of the base must factor through the field of the fibre. -/
def fibre_endo_matrix (m : Marking H n X i) (hu : u.IsCart) (d : Y ⟶ Y)
    (s : H.Mark) {x : K →+* ℂ} (hx : (Sp.map f).pt (Sp.pt x) = H.seat (H.loc s)) :
    Matrix n n ℚ :=
  let b := (m.b s).map (hu.pullBEquiv ℚ i hx)
  LinearMap.toMatrix b b (Cell.pullB (Sp.pt x) ℚ i d)

/-- An embedding fixing the field of definition commutes with the rational
matrix of the geometric endomorphism. -/
theorem fibre_endo_fixed (hm : m.DefinesArithmeticTransport R)
    (hu : u.IsCart) (d : Y ⟶ Y) (s : H.Mark) (σ : ℂ →+* ℂ)
    (c : ∀ r, σ (H.loc s r) = H.loc s r) {x : K →+* ℂ}
    (hx : (Sp.map f).pt (Sp.pt x) = H.seat (H.loc s)) (fix : ∀ r, σ (x r) = x r) :
    (fibre_endo_matrix m hu d s hx).map (ι) * (R.tr s s (H.via σ c)).val =
      (R.tr s s (H.via σ c)).val * (fibre_endo_matrix m hu d s hx).map (ι) := by
  let b := (m.b s).map (hu.pullBEquiv ℚ i hx)
  have hb (j : n) : u.pullB ℚ i hx (m.b s j) = b j :=
    ((m.b s).map_apply (hu.pullBEquiv ℚ i hx) j).symm
  exact fibre_endo_via hm hu d s s σ c hx hx fix b b hb hb

section Sheet

variable {B : Type} [CommRing B] {Z : Cell (SchFT B)}
    {d : B →+* H.A} {z : B →+* K} {x : K →+* ℂ}
    {U : Along X Z (Sp.map d)} {V : Along Y Z (Sp.map z)}

/-- A fibre of an auxiliary family Z may carry the endomorphism even
when the marked points of the pullback X are not rational over K.
Only the image of the point on the base of Z must descend. -/
theorem sheet_endo_via (hm : m.DefinesArithmeticTransport R)
    (hU : U.IsCart) (hV : V.IsCart) (D : Y ⟶ Y) (s t : H.Mark)
    (σ : ℂ →+* ℂ) (c : ∀ r, σ (H.loc s r) = H.loc t r)
    (factor : (H.eval s).comp d = x.comp z) (fix : ∀ r, σ (x r) = x r)
    {a b : (Sp B).pt ℂ}
    (ea : (Sp.map d).pt (H.seat (H.loc s)) = a)
    (eb : (Sp.map d).pt (H.seat (H.loc t)) = b)
    (ha : (Sp.map z).pt (Sp.pt x) = a) (hb : (Sp.map z).pt (Sp.pt x) = b)
    (A : Basis n ℚ (Z.HB a ℚ i)) (B' : Basis n ℚ (Z.HB b ℚ i))
    (hs : ∀ j, U.pullB ℚ i ea (A j) = m.b s j)
    (ht : ∀ j, U.pullB ℚ i eb (B' j) = m.b t j) :
    let l := A.map (hV.pullBEquiv ℚ i ha)
    let r := B'.map (hV.pullBEquiv ℚ i hb)
    (LinearMap.toMatrix r r (Cell.pullB (Sp.pt x) ℚ i D)).map (ι) *
        (R.tr s t (H.via σ c)).val =
      (R.tr s t (H.via σ c)).val *
        (LinearMap.toMatrix l l (Cell.pullB (Sp.pt x) ℚ i D)).map (ι) := by
  let := BettiMarkingLaws.holds
  let := ArtinKit.assembled
  have e : Sp.map (H.eval s) ≫ Sp.map d = Sp.map x ≫ Sp.map z := by
    rw [← Sp.map_comp, ← Sp.map_comp, factor]
  have h₀ : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = H.seat (H.loc s) :=
    Geo.hol_pt_comp rfl
  have hσ : (Sp.map (H.eval s)).pt (Sp.pt σ) = H.seat (H.loc t) :=
    Geo.hol_pt_comp (show σ.comp (H.eval s) = H.eval t from RingHom.ext c)
  have k₀ : (Sp.map x).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt x := Geo.hol_pt_comp rfl
  have kσ : (Sp.map x).pt (Sp.pt σ) = Sp.pt x :=
    Geo.hol_pt_comp (show σ.comp x = x from RingHom.ext fix)
  let g := Y.bc (Sp.map x)
  let F := hU.lift (g.comp V) _ e
  have hF : F.IsCart := hU.isCart_lift ((Y.isCart_bc (Sp.map x)).comp hV) _ e
  have eq : F.comp' U _ e = g.comp V := hU.lift_comp' (g.comp V) _ e
  have tr := BettiMarkingLaws.conj hm hF s t σ c h₀ hσ (fun _ => rfl)
  refine endo_square D x k₀ kσ (A.map (hV.pullBEquiv ℚ i ha))
    (B'.map (hV.pullBEquiv ℚ i hb)) _ (tr.congr (fun j => ?_) (fun j => ?_))
  · rw [Function.comp_apply, Function.comp_apply, Basis.map_apply,
      Along.IsCart.pullBEquiv_apply, ← hs, ← Along.etLift_comp' F U e p i h₀ ea, eq]
    exact Along.etLift_comp' g V rfl p i k₀ ha _
  · rw [Function.comp_apply, Function.comp_apply, Basis.map_apply,
      Along.IsCart.pullBEquiv_apply, ← ht, ← Along.etLift_comp' F U e p i hσ eb, eq]
    exact Along.etLift_comp' g V rfl p i kσ hb _

end Sheet

section Legendre

open IteratedPeriods.Legendre
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {d : Geometry.R →+* (line E).H.A} {z : Geometry.R →+* K} {x : K →+* ℂ}
    {V : Along Y Geometry.F.cell (Sp.map z)}

/-- The two actual induced bases in the calibrated Legendre sheet.
The chosen model can be any cartesian model of the fibre at -1. -/
theorem legendre_endo_via
    {m : Marking (line E).H Ix (Geometry.F.cell.bch (Sp.map d)) Geometry.F.d}
    {R : ArithmeticSystem 2 (line E).H Ix}
    (hm : m.DefinesArithmeticTransport R) (hd : d Geometry.t = (line E).X () ^ 2)
    {u : C((line E).H.Mark, Geometry.line.domain)} (b : Geometry.F.Sheet Ix u)
    (hu : ∀ s, (Sp.map d).pt ((line E).H.seat ((line E).H.loc s)) =
      Geometry.line.toPoint (u s))
    (hb : ∀ s j, (Geometry.F.cell.bc (Sp.map d)).pullB ℚ Geometry.F.d (hu s)
      (b.b s j) = m.b s j)
    (hV : V.IsCart) (hz : z Geometry.t = -1) (D : Y ⟶ Y)
    (s t : (line E).H.Mark) (hs : coord s ^ 2 = -1)
    (σ : ℂ →+* ℂ) (c : ∀ r, σ ((line E).H.loc s r) = (line E).H.loc t r)
    (fix : ∀ r, σ (x r) = x r) :
    ∃ (ws : (Sp.map z).pt (Sp.pt x) = Geometry.line.toPoint (u s))
      (wt : (Sp.map z).pt (Sp.pt x) = Geometry.line.toPoint (u t)),
    let l := (b.b s).map (hV.pullBEquiv ℚ Geometry.F.d ws)
    let r := (b.b t).map (hV.pullBEquiv ℚ Geometry.F.d wt)
    let T := (R.tr s t ((line E).H.via σ c)).val
    (LinearMap.toMatrix r r (Cell.pullB (Sp.pt x) ℚ Geometry.F.d D)).map (algebraMap ℚ ℚ_[2]) *
      T = T *
      (LinearMap.toMatrix l l (Cell.pullB (Sp.pt x) ℚ Geometry.F.d D)).map
        (algebraMap ℚ ℚ_[2]) := by
  have factor : ((line E).H.eval s).comp d = x.comp z := by
    apply Geometry.line.hom_ext
    rintro ⟨⟩
    change (line E).H.eval s (d Geometry.t) = x (z Geometry.t)
    rw [hd, map_pow, hz, map_neg, map_one]
    exact hs
  have factor' : ((line E).H.eval t).comp d = x.comp z := by
    have hop : σ.comp ((line E).H.eval s) = (line E).H.eval t := RingHom.ext c
    rw [← hop, RingHom.comp_assoc, factor, ← RingHom.comp_assoc,
      show σ.comp x = x from RingHom.ext fix]
  have w (a : (line E).H.Mark) (ha : ((line E).H.eval a).comp d = x.comp z) :
      (Sp.map z).pt (Sp.pt x) = Geometry.line.toPoint (u a) := by
    rw [← hu a]
    change (Sp.map z).pt (Sp.pt x) = (Sp.map d).pt (Sp.pt ((line E).H.eval a))
    rw [Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt, ha]
  exact ⟨w s factor, w t factor', sheet_endo_via hm (Geometry.F.cell.isCart_bc _)
    hV D s t σ c factor fix (hu s) (hu t) (w s factor) (w t factor') (b.b s) (b.b t)
    (hb s) (hb t)⟩

end Legendre

end SectionConjecture.LogBound.LegendreBlock
end
