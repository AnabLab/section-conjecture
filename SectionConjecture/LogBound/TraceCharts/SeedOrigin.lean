import SectionConjecture.LogBound.TraceCharts.SeedAtoms
import SectionConjecture.LogBound.TraceCharts.ArcScale

/-!
# A finite-place cutoff for the lead letters of the seeds

The per-seed form of `BlockModel.origin_fares`. The cutoff `c₀` is chosen once for all
seeds, before the levels, the joint root order `e₀` and the leaf. It holds for every joint
root order that divides `C₀ * 2 ^ n` for some `n`, where the bound `C₀` on the odd part is
fixed before the cutoff (`OverSpread.arc_scale_of_dvd`). The quantifiers cover every
scalar embedding and lift, independently of the common centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open PriceRows FullRows Schanuel.Presentation
open Schanuel.ThermalPrice Groups FourierGates Arith
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux OperandSheets
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Algebra.IsAlgebraic ℚ k] {A₁ : Type} [CommRing A₁] [Algebra k A₁]
  (m : Localization.Away C.P.d →+* A₁) {Z : Type} [Fintype Z]
  (a₁ : Z → A₁) (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {p₁ : Nat.Primes}

local notation "N₁" => C.P.Cover B.ring

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
set_option maxHeartbeats 400000 in
/-- Take the maximum of this cutoff and the one from the grid readings. The cutoff depends
only on the seeds, the bottom level `b₀`, the prime and the odd bound `C₀`. In particular,
a discarded label still has an algebraic moving budget. -/
theorem origin_fares (b₀ : ℕ) (hp : p₁.val ≠ 2) (C₀ : ℕ) (hC : 0 < C₀) :
    let := Pullback.coordinates (k := k) m N₁ a₁
    have := C.P.etale B.ring
    have := Pullback.cover_etale m N₁ a₁ he
    ∃ c₀ : ℕ, ∀ c' ≥ c₀, ∀ (χ : k →+* qbar) (z : Sol C.P.zeroPoint N₁)
      (levels : S → ℕ) (e₀ : ℕ+)
      (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val),
      (∃ n : ℕ, e₀.val ∣ C₀ * 2 ^ n) →
      ∀ {N₀ d₀ : ℕ} {Port : Type} (x : a.SheetLeaf F levels b₀ N₀ d₀ Port)
        (h₀ : 1 ≤ b₀) (u : AtOrder.joint a F levels e₀ he₀ →+* qbar),
      AtOrder.base a F levels e₀ he₀ u = χ.comp z.toRingHom →
      let W := (a.line x.moving.i).seedCoords (F x.moving.i) b₀
      let q₀ := Pullback.origin m p₀ χ ((Pullback.fibre m p₀ hm).symm z)
      ∃ w : Ink W.Var, x.LitAt e₀ he₀ u h₀ w ∧
        ∀ l : LocalSplitting.Receiver.Lift k q₀ (some : Z → Option Z),
        ∀ v : Emb qbar, v.base = some p₁ →
          (l.feasible W ((Pullback.fromCover m N₁).comp (a.coverBase x.moving.i))).lowest v +
            w.s v ≤ c' * Real.log p₁.val := by
  intro alg het he'
  have key : ∀ i : {i // Nonempty (J i)}, ∃ (d : ℕ) (j : Fin (d + 1) → J i.1),
      ((a.line i.1).spread ((F i.1).level b₀)).OrderedArcScale (Z := Z) j
        (a.line i.1).cusp_mem ((Pullback.fromCover m N₁).comp (a.coverBase i.1))
        (fun x : Sol C.P.zeroPoint N₁ => ((Pullback.fibre m p₀ hm).symm x).toRingHom)
        p₁ 0 C₀ := by
    intro i
    have := i.2
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := J i.1)).ne'
    let j := (Fintype.equivFinOfCardEq hd).symm
    exact ⟨d, j, (((a.line i.1).spread ((F i.1).level b₀)).arc_scale_of_dvd j j.surjective
      (a.line i.1).cusp_mem m a₁ he p₀ hm hp (show (0 : ℝ) < 1 from zero_lt_one) C₀ hC).2.2⟩
  choose d j K F' D' R' r R₀ c₀ hs using key
  obtain ⟨c₁, hc₁⟩ := (Set.finite_range c₀).bddAbove
  refine ⟨c₁, ?_⟩
  intro c' hcc χ z levels e₀ he₀ hd N₀ d₀ Port x h₀ u hu W q₀
  let i : {i // Nonempty (J i)} := ⟨x.moving.i, ⟨x.moving.pr 0⟩⟩
  have hc : c₀ i ≤ c' := (hc₁ (Set.mem_range_self i)).trans hcc
  obtain ⟨w, _, hl, _, hb⟩ := ((hs i).2.2.2.2.2 c' hc).2 χ z
    ((F i.1).level (levels i.1)) ((F i.1).reduces h₀ x.moving.hi) e₀ (he₀ i.1) hd
  refine ⟨w, ?_, fun l v hv => ?_⟩
  · unfold SheetLeaf.LitAt
    rw [hu]
    exact hl
  · obtain ⟨_, _, hb'⟩ := hb l
    exact (hb' v).2.2.2 hv

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
