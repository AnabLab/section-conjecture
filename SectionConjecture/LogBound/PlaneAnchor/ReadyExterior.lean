import SectionConjecture.LogBound.PlaneAnchor.PreparedExterior
import SectionConjecture.LogBound.PlaneAnchor.CutSheet
import SectionConjecture.LogBound.PlaneAnchor.FaceLocation

/-!
# Simultaneous logarithmic readings on a prepared exterior

Keep the axes and the normalized representatives from the original exterior.
Choose the branch radius and the parameter neighborhood again so that every
lift of every nonzero time gives actual cylinders. The ambient comparison is
defined on the entire new window.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.PreparedExterior

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J}
    {ι : Type} [Fintype ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} {L : PencilFamily y b q}
    {B : Type} [Fintype B] [DecidableEq B] {x : J.Pt} {M : RayBasis r B x}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)
local notation "e" => (fun _ : ι → ℂ => x.toRingHom)
local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "fam" => localForm e (r.p.ψ ∘ W.a) b
local notation "originParam" => ((0 : ι → ℂ), (0 : Terms d → ℂ), (0 : ℂ))
local notation "numerators" => (fun _ : Empty => (0 : par × ℂ × ℂ → ℂ))

/-- For a geometric sweep only the logarithm of each smoothing unit is needed.
The index type of the period numerators can therefore be empty. -/
structure Ready (P : PreparedExterior r L M) where
  c : Option G → ℂ
  read : ∀ i, Node.Reading ((P.axes.chart i).chart 0) 0 0 numerators P.radius P.radius (c i)
  regular : ∀ i, ContinuousOn (read i).log P.V
  valid : ∀ t ∈ P.V, ∀ τ, Puiseux.q τ = t.2.2 → ∀ i, Nonempty ((read i).Realization F t τ)
  away : ∀ t : P.window.U, MvPolynomial.eval₂ x.toRingHom
    (splice t.val.2.1 t.val.2.2) L.F ≠ 0

private theorem away_nhds (L : PencilFamily y b q) (x : J.Pt) :
    {t : par | MvPolynomial.eval₂ x.toRingHom (splice t.2.1 t.2.2) L.F ≠ 0} ∈ 𝓝 originParam := by
  have hc : Continuous fun t : par =>
      MvPolynomial.eval₂Hom x.toRingHom (splice t.2.1 t.2.2) L.F := by
    refine FaceLocation.continuous_eval (S := asAffine J) (b := fun _ : par => x)
      (v := fun t => splice t.2.1 t.2.2) continuous_const (fun i => ?_) L.F
    cases i with
    | none => exact continuous_snd.snd
    | some j => exact (continuous_apply j).comp continuous_snd.fst
  apply (isOpen_ne_fun hc continuous_const).mem_nhds
  change MvPolynomial.eval₂Hom x.toRingHom (splice (0 : Terms d → ℂ) 0) L.F ≠ 0
  rw [FaceLocation.eval_zero (S := asAffine J)]
  exact (L.face.map _).ne_zero

set_option maxHeartbeats 400000 in
/-- Choose the logarithmic readings before the final radius. The two plane
comparisons on the supplied central slice identify the replacement slice
with the same marked curve. -/
theorem exists_ready [Cell.HBFinite] [BettiMarkingLaws] [TracePurity]
    (P : PreparedExterior r L M) :
    ∃ P' : PreparedExterior r L M, Nonempty (Ready P') := by
  have : IsProper r.I.C.π := IsProjective.isProper _
  have : Smooth r.I.J.π := r.l.smooth_π
  have : IsProjective r.I.J.π := IsProjective.of_isPullback r.l.pb inferInstance
  have : IsProper r.I.J.π := IsProjective.isProper _
  have : T2Space (r.I.Z.pt (J.seat x)) :=
    T2Space.of_injective_continuous (r.planeView_injective x) (r.planeView x).continuous
  obtain ⟨pc, dc⟩ := r.component_dimension x
  obtain ⟨pj, dj, _⟩ := r.joining_dimension x
  have := pc
  have := pj
  have hol (a : J.A) : AnalyticAt ℂ (fun _ : ι → ℂ => x.toRingHom a) 0 :=
    analyticAt_const
  obtain ⟨ρ, hρ, outer, _, _, _, below, -, -, pick⟩ :=
    Node.Charts.paired_readings (B := numerators) P.axes.chart P.axes.nodal P.axes.inj 0
      (fun _ _ j => Empty.elim j) (fun _ j => Empty.elim j)
  have bound : ∀ᶠ u : ℝ in 𝓝[>] 0, u < ρ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)
  obtain ⟨u, ⟨paths⟩, reads, small⟩ :=
    ((P.domains.normalized_paths M.M dc dj).and ((P.domains.reads 0).and bound)).exists
  have norm : ‖(u : ℂ)‖ < ρ := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg paths.positive.le] using small
  have nonzero : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr paths.positive.ne'
  obtain ⟨c, -, Q, _, -, -⟩ := pick (fun _ => u) (fun _ => u)
    (fun _ => nonzero) (fun _ => nonzero) (fun _ => norm) (fun _ => norm)
  obtain ⟨U, hU, op, sub, reg, valid⟩ :=
    Q.sheet (inter_mem (outer.isOpen.mem_nhds outer.centre) (away_nhds L x))
  have inc : U ⊆ outer.U := fun _ h => (sub h).1.1
  let window : Node.Chart.SeamWindow F (fun i : Option G => (P.axes.chart i).chart 0) 0 0 :=
    { radius := outer.radius
      U := U
      isOpen := op
      centre := mem_of_mem_nhds hU
      windows := ⟨outer.windows.pos, fun i t h => outer.windows.window i t (inc h),
        fun i t h => outer.windows.germs i t (inc h),
        fun i t h => outer.windows.analytic i t (inc h),
        fun i t h => outer.windows.nonzero i t (inc h),
        fun t h => outer.windows.apart t (inc h)⟩
      directions := fun i t h => outer.directions i t (inc h) }
  obtain ⟨K, nh, cuts⟩ := window.cuts (r := ρ) below
    (u := fun _ => (u : ℂ)) (v := fun _ => (u : ℂ))
    (fun _ => nonzero) (fun _ => nonzero) (fun _ => norm) (fun _ => norm)
  obtain ⟨K', cuts', completion, _, _, compact, V, openV, contains, product, _, _⟩ :=
    local_exterior hol (ordered_nodal r e 0) (lt_of_lt_of_le (by decide : 0 < 3) W.hd)
      (fun i => (P.axes.chart i).valid 0) window nh cuts
  let : CompactSpace (Smoothing.Exterior.fibreAt
      (fun t : total window.U fam => t.val.1)
      (cuts'.exterior (fun t : total window.U fam => t.val.1) completion.j) originParam) :=
    isCompact_iff_compactSpace.mp (compact.inter_right
      (isClosed_eq continuous_subtype_val.fst continuous_const))
  obtain ⟨central, emb, im, -, comp⟩ :=
    L.central_slice e x rfl (cuts'.sub (product.sub contains))
  obtain ⟨slice⟩ := product.slice completion.embed.injective completion.base
    ⟨originParam, contains⟩ central emb im
  have image (z) : (central z).val = (originParam, r.planeView x z) := by
    rw [comp]
    exact congrArg (Prod.mk originParam)
      ((P.comparison z).symm.trans (congrArg Prod.snd (P.image z)))
  obtain ⟨exteriors⟩ := P.domains.exteriors slice image paths.positive reads
  let P' : PreparedExterior r L M := {
    axes := P.axes
    domains := P.domains
    radius := u
    paths := paths
    reads := reads
    window := window
    K := K'
    cuts := cuts'
    completion := completion
    V := V
    isOpen := openV
    contains := contains
    O := _
    product := product
    central := central
    slice := slice
    image := image
    comparison := fun z => congrArg Prod.snd (comp z)
    exteriors := exteriors }
  have vu : V ⊆ U := product.sub.trans cuts'.sub
  exact ⟨P', ⟨⟨c, Q.read, fun i => (reg i).mono vu,
    fun t ht => valid t (vu ht), fun t => (sub t.property).1.2⟩⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.PreparedExterior
