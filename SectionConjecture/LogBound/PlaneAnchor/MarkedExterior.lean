import SectionConjecture.LogBound.PlaneAnchor.MarkedProduct
import SectionConjecture.LogBound.PlaneAnchor.ReadingExterior
import SectionConjecture.LogBound.PlaneAnchor.WorkingBase

/-!
# One exterior for all the marks of a logarithmic chart

For trperiod, Lemma `lem:gen`, C2.12–15. At either choice of the free
coefficients keep the original central fibre, with its labelled rims,
when passing to an open on which the marked placements can be compared.
The loop basis may be chosen after this open and its initial lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems GeometricFamilies Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open Node Chart.Cuts.Product Smoothing.Exterior
open SectionConjecture.LogBound.PlaneAnchor.Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {k : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ k] {J : AffineChart k} {z : ι → J.A}
    {f : MvPolynomial (Option (Terms d)) J.A} (L : PlaneChart J z f)
    (a b : Terms d → J.A) (a' : Terms d → L.star.U.H.A)
    {E n : Type} [Finite E] [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    (e : (ι → ℂ) → J.H.Pt) {x : ι → ℂ} {g : Terms d → ℂ}
    {A : Option E → Node.Chart (ι → ℂ) (Terms d → ℂ)}
    {u v c : Option E → ℂ} {ρ : ℝ}
    {N : n → ((ι → ℂ) × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ}

local notation "F" => (analyticPencil (fun s => Sol.toRingHom (e s)) a b)
local notation "coeff" => (localForm (fun s => Sol.toRingHom (e s)) a b)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)
local notation "centre" => (x, g, (0 : ℂ))

variable {W : Node.Chart.SeamWindow (analyticPencil (fun s => (e s).toRingHom) a b) A x g}
    (D : CutReading (analyticPencil (fun s => (e s).toRingHom) a b) A x g N W ρ u v c)
    (m : ((ι → ℂ) × (Terms d → ℂ) × ℂ) → ℂ → L.star.U.H.Mark)

local notation "π" => (fun y : total (Chart.SeamWindow.U W) coeff => Prod.fst (Subtype.val y))

/-- The placements, the positive turn and the paths from the initial
mark use a single inverse on the punctured family. The exterior at the
centre is the one defined by the same cuts. -/
structure MarkedExterior where
  K : Set par
  H : Chart.Cuts F A W.U K W.radius u v
  C₀ : Completion F W.U coeff
  compact : IsCompact (fibreAt π (H.exterior π C₀.j) centre)
  V : Set par
  nh : V ∈ 𝓝 centre
  T : H.Product π C₀.j V (fibreAt π (H.exterior π C₀.j) centre)
  central : ∀ (s : ↥V) o, s.val = centre → T.map (s, o) = Subtype.val o
  rim : ∀ i q, (T.label i q).val = H.rim C₀.j i centre q
  loc : C(↥(sheetDomain V), L.star.U.H.Pt)
  Z : Node.Chart.Cuts.Product.Sheets F D.read π V (model a').sft loc
  w₀ : ↥(sheetDomain V)
  paths : ∀ w : ↥(sheetDomain V), ∃ α : Path w₀ w,
    ∃ δ : Path (m w₀.val.1 w₀.val.2) (m w.val.1 w.val.2),
    ∀ t, L.star.U.H.loc (δ t) = loc (α t)
  placements : ∀ w : ↥(sheetDomain V), Nonempty (Z.Placement T w (m w.val.1 w.val.2))
  projective : ∀ w : ↥(sheetDomain V),
    let s := m w.val.1 w.val.2
    ∃ i : C((model a').sft.pt (L.star.U.H.seat (L.star.U.H.loc s)), total W.U coeff),
      (∀ y, (i y).val = (w.val.1, (model a').j.pt y.val)) ∧
      ∀ y h, Z.map ⟨i y, h⟩ = y.val
  turns : ∀ᶠ y in 𝓝 centre, ∀ t, Puiseux.q t = y.2.2 →
    ∃ hw : (y, t) ∈ sheetDomain V, Z.TurnAt T ⟨(y, t), hw⟩ (m y t) (m y (t + 1))

set_option maxHeartbeats 400000 in
/-- Choose a common neighbourhood for the full marked exterior and all
its logarithmic lifts, after fixing the cuts and the local readings. -/
theorem marked_exterior [TracePurity] [Smooth (model a').sft.π]
    [GeometricallyConnected (model a').sft.π]
    (q : SFT.Cart (Sp.map L.star.loc.ψ) (model a').sft (model (pencil L a b)).sft)
    (dim : ∀ t, (model a').sft.π.rdim t = 1)
    (image : ∀ t : (model a').X.pt ℂ,
      (model (pencil L a b)).j.pt (q.hom.pt t) = (model a').j.pt t)
    (hf : IsUnit (aeval (R := J.A) (splice (X (σ := Terms d) (R := J.A)) 0) f))
    (he : HolAt e x) (hm : L.LogSheet e x g m)
    {points : Option E → (ι → ℂ) → ℂ × ℂ}
    (nodes : NodalForm (e x ∘ a) (fun i => triple false (points i x)))
    (hd : 0 < d) (ha : ∀ i, (A i).At F x (points i) g) :
    Nonempty (MarkedExterior L a b a' e D m) := by
  obtain ⟨U, hu, good⟩ := PlaneChart.working_base hf x g e he
  have an : ∀ r, AnalyticAt ℂ (fun t => (e t).toRingHom r) x :=
    fun r => ((Sol.regAt_apply _ r).comp he).analyticAt
  obtain ⟨K, H, C₀, -, -, comp, V, hv, -, sub, P, cen, rim, logs, valid⟩ :=
    reading_exterior an nodes hd ha D hu
  obtain ⟨B, hb, h, loc, Z, w, paths, places, proj, turns⟩ :=
    marked_product L a b q e dim image C₀ P D.read m hm hv (good V sub).1
      (good V sub).2 logs valid
  exact ⟨⟨K, H, C₀, comp, B, hb, P.smaller h, fun s o => cen (Set.inclusion h s) o,
    rim, loc, Z, w, paths, places, proj, turns⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
