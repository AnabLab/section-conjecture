import SectionConjecture.LogBound.JointPlan.Centres.Frame
import SectionConjecture.LogBound.ArcCharts.Split

/-!
# The ray sizes on the arc diagram and on the frame's presentation

Proof-PrescribedRows §5.1 and trmark.tex 68–83. The energy of a reference chain depends only
on the orders of its subgroups. The five reference chains of a presentation are built from the
registers by products, graphs and copies, so their orders depend only on the orders of the
registers, of the digit levels, of the hyperplane and of the digit blocks. On the presentation
of a central restriction these are fixed by the length of the band and the order of the
restriction. So the arc diagram `ArcCharts.diagram R n` and the frame's presentation have the same
energies once the bands have the same length, `n` is the number of digit intervals and the two
restrictions have the same order ("equal cardinalities for both centres", Proof-PrescribedRows).
-/

namespace SectionConjecture.LogBound

noncomputable section

open Flags

namespace Flags.Registers

/-- Two registers whose subgroups used by the reference chains have the same orders. -/
structure SameOrders (r r' : Registers) : Prop where
  s : r.s = r'.s
  A : Nat.card r.A = Nat.card r'.A
  C : Nat.card r.C = Nat.card r'.C
  X : Nat.card r.X = Nat.card r'.X
  O : Nat.card r.O = Nat.card r'.O
  Q : Nat.card r.Q = Nat.card r'.Q
  level : ∀ j, Nat.card (r.level j) = Nat.card (r'.level j)
  ph : Nat.card r.ph = Nat.card r'.ph
  digit : ∀ j, Nat.card ((r.ph ⊓ r.level j) ⊔ r.level (j + 1) : AddSubgroup r.Q) =
    Nat.card ((r'.ph ⊓ r'.level j) ⊔ r'.level (j + 1) : AddSubgroup r'.Q)

/-- The order of a product of subgroups (§16, `sec:merge`). -/
theorem card_prod {G H : Type} [AddCommGroup G] [AddCommGroup H] (U : AddSubgroup G)
    (V : AddSubgroup H) : Nat.card (U.prod V) = Nat.card U * Nat.card V := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (AddSubgroup.prodEquiv U V).toEquiv

variable (r : Registers)

/-- The shear of §16 (`sec:merge`) is injective. -/
theorem shear_injective : Function.Injective r.shear := by
  intro x y hxy
  have e : (x.1 + r.f x.2, x.2) = (y.1 + r.f y.2, y.2) := hxy
  obtain ⟨h1, h2⟩ := Prod.mk.inj e
  rw [h2] at h1
  exact Prod.ext (add_right_cancel h1) h2

/-- The order of a presented subgroup (§16, `sec:merge`): `inc` is injective. -/
theorem card_present (U : AddSubgroup r.Q) (V : AddSubgroup r.B) :
    Nat.card (r.present U V) = Nat.card U * Nat.card V := by
  rw [present, AddSubgroup.card_map_of_injective r.inj, card_prod]

/-- The order of a graph subgroup (§16, `sec:merge`): the shear is injective. -/
theorem card_pair (U : AddSubgroup r.A) (V : AddSubgroup r.B) :
    Nat.card (r.pair U V) = Nat.card U * Nat.card V := by
  rw [pair, AddSubgroup.card_map_of_injective r.shear_injective, card_prod]

/-- The order of a copied subgroup (§16, `sec:merge`). -/
theorem card_copy (U : AddSubgroup r.A) : Nat.card (r.copy U) = Nat.card U := by
  rw [copy, card_prod, AddSubgroup.card_bot, mul_one]

/-- The opposite copy of `X` in `B` has the order of `X` (§16, `sec:merge`). -/
theorem card_opposite_range : Nat.card r.opposite.range = Nat.card r.X := by
  refine (Nat.card_congr (AddMonoidHom.ofInjective (f := r.opposite) ?_).toEquiv).symm
  intro x y hxy
  exact congrArg (fun z : r.B => z.2.1) hxy

/-- Equal orders give equal subgroup orders along every reference chain. -/
theorem SameOrders.card_reference {r r' : Registers} (h : SameOrders r r') (a : Test) (l : ℕ) :
    Nat.card (r.reference a l) = Nat.card (r'.reference a l) := by
  have hB : Nat.card r.B = Nat.card r'.B := by
    simp only [B, Scalar, Nat.card_prod, h.C, h.X, h.O]
  have hAB : Nat.card r.AB = Nat.card r'.AB := by
    simp only [AB, Nat.card_prod, h.A, hB]
  have htop : Nat.card (⊤ : AddSubgroup r.AB) = Nat.card (⊤ : AddSubgroup r'.AB) := by
    rw [AddSubgroup.card_top, AddSubgroup.card_top, hAB]
  have hbot : Nat.card (⊥ : AddSubgroup r.AB) = Nat.card (⊥ : AddSubgroup r'.AB) := by
    rw [AddSubgroup.card_bot, AddSubgroup.card_bot]
  have hc : Nat.card r.c = Nat.card r'.c := by
    simp only [c, card_prod, AddSubgroup.card_top, AddSubgroup.card_bot, h.C]
  have hcx : Nat.card r.cx = Nat.card r'.cx := by
    simp only [cx, card_prod, AddSubgroup.card_top, AddSubgroup.card_bot, h.C, h.X]
  have hcn : Nat.card r.cn = Nat.card r'.cn := by
    simp only [cn, card_prod, AddSubgroup.card_top, AddSubgroup.card_bot, h.C, h.X]
  have hcxo : Nat.card r.cxo = Nat.card r'.cxo := by
    simp only [cxo, card_prod, AddSubgroup.card_top, AddSubgroup.card_bot, h.C, h.X, h.O]
  have hplus : Nat.card r.plus = Nat.card r'.plus := by
    rw [plus, plus, card_present, card_present, AddSubgroup.card_top, AddSubgroup.card_top, h.Q,
      hc]
  have hfull : Nat.card r.full = Nat.card r'.full := by
    rw [full, full, card_present, card_present, AddSubgroup.card_top, AddSubgroup.card_top,
      AddSubgroup.card_top, AddSubgroup.card_top, h.Q, hB]
  have hU (j : ℕ) : Nat.card (r.U j) = Nat.card (r'.U j) := by
    rw [U, U, card_present, card_present, h.level, AddSubgroup.card_bot, AddSubgroup.card_bot]
  have hD (j : ℕ) : Nat.card (r.D j) = Nat.card (r'.D j) := by
    rw [D, D, card_present, card_present, h.digit, AddSubgroup.card_bot, AddSubgroup.card_bot]
  have hG : Nat.card r.G = Nat.card r'.G := by
    rw [G, G, card_present, card_present, h.ph, card_opposite_range, card_opposite_range, h.X]
  have hH : Nat.card r.H = Nat.card r'.H := by
    rw [H, H, card_pair, card_pair, hG, hcn]
  have hE : Nat.card r.E = Nat.card r'.E := by
    rw [E, E, card_copy, card_copy, AddSubgroup.card_top, AddSubgroup.card_top, h.A]
  have hgraph : Nat.card r.graph = Nat.card r'.graph := by
    rw [graph, graph, card_pair, card_pair, AddSubgroup.card_bot, AddSubgroup.card_bot,
      AddSubgroup.card_top, AddSubgroup.card_top, hB]
  have hsingle {Y : AddSubgroup r.AB} {Y' : AddSubgroup r'.AB} (hY : Nat.card Y = Nat.card Y')
      (l : ℕ) : Nat.card (single Y l) = Nat.card (single Y' l) := by
    rcases l with _ | _ | l
    · exact htop
    · exact hY
    · exact hbot
  cases a with
  | H => exact hsingle hH l
  | E => exact hsingle hE l
  | graph => exact hsingle hgraph l
  | F =>
    rcases l with _ | _ | _ | l
    · exact htop
    · change Nat.card (r.plus.prod ⊤) = Nat.card (r'.plus.prod ⊤)
      rw [card_prod, card_prod, hplus, AddSubgroup.card_top, AddSubgroup.card_top, hB]
    · change Nat.card (r.plus.prod r.cxo) = Nat.card (r'.plus.prod r'.cxo)
      rw [card_prod, card_prod, hplus, hcxo]
    · change Nat.card ((if l < r.s then r.copy (r.U (l + 1)) else ⊥ : AddSubgroup r.AB)) =
        Nat.card ((if l < r'.s then r'.copy (r'.U (l + 1)) else ⊥ : AddSubgroup r'.AB))
      rw [h.s]
      split_ifs
      · rw [card_copy, card_copy, hU]
      · exact hbot
  | V =>
    rcases l with _ | _ | _ | _ | _ | l
    · exact htop
    · exact htop
    · change Nat.card (r.full.prod ⊤) = Nat.card (r'.full.prod ⊤)
      rw [card_prod, card_prod, hfull, AddSubgroup.card_top, AddSubgroup.card_top, hB]
    · change Nat.card (r.pair r.plus r.cx) = Nat.card (r'.pair r'.plus r'.cx)
      rw [card_pair, card_pair, hplus, hcx]
    · change Nat.card (r.pair (r.D 0) r.c) = Nat.card (r'.pair (r'.D 0) r'.c)
      rw [card_pair, card_pair, hD, hc]
    · change Nat.card ((if l < r.s then r.copy (r.D (l + 1)) else ⊥ : AddSubgroup r.AB)) =
        Nat.card ((if l < r'.s then r'.copy (r'.D (l + 1)) else ⊥ : AddSubgroup r'.AB))
      rw [h.s]
      split_ifs
      · rw [card_copy, card_copy, hD]
      · exact hbot

/-- Equal orders give equal energies (`RaySizes.energy`). -/
theorem SameOrders.energy_eq {r r' : Registers} (h : SameOrders r r') (a : Test) (cap : ℕ) :
    RaySizes.energy (r.reference a) cap = RaySizes.energy (r'.reference a) cap := by
  unfold RaySizes.energy
  simp_rw [h.card_reference a]

end Flags.Registers

namespace DigitBlocks.Coefficients

open Ranks

variable {h d : ℕ}

/-- Preimages, under surjections from groups of the same order, of subgroups of the same index
have the same order (used for the digit filtration of Lemma 16.1, `lem:slot`). -/
theorem card_comap_eq {Q Q' T T' : Type} [AddCommGroup Q] [AddCommGroup Q'] [AddCommGroup T]
    [AddCommGroup T'] {f : Q →+ T} {f' : Q' →+ T'} (hf : Function.Surjective f)
    (hf' : Function.Surjective f') (hQ : Nat.card Q = Nat.card Q') {K : AddSubgroup T}
    {K' : AddSubgroup T'} (hK : K.index = K'.index) (h0 : K.index ≠ 0) :
    Nat.card (K.comap f) = Nat.card (K'.comap f') := by
  have h1 := (K.comap f).card_mul_index
  have h2 := (K'.comap f').card_mul_index
  rw [AddSubgroup.index_comap_of_surjective K hf] at h1
  rw [AddSubgroup.index_comap_of_surjective K' hf', ← hK] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) (h1.trans (hQ.trans h2.symm))

/-- Two coefficient data with the same number of bits and registers of the same orders give
presentations whose reference chains have the same subgroup orders, at every number of digit
intervals and every request. Every subgroup of the kernel in the presentation is the preimage,
under the surjection `poly`, of a subgroup of `Block h d bits` depending only on `s`, `bits`
and `ν`. -/
theorem sameOrders (p p' : Coefficients h d) (hb : p.bits = p'.bits)
    (hA : Nat.card p.A = Nat.card p'.A) (hC : Nat.card p.C = Nat.card p'.C)
    (hX : Nat.card p.X = Nat.card p'.X) (hO : Nat.card p.O = Nat.card p'.O)
    (hQ : Nat.card p.project.ker = Nat.card p'.project.ker) (s : ℕ) (ν : Request h d) :
    Registers.SameOrders (p.presentation s ν).registers (p'.presentation s ν).registers := by
  have key (F : ∀ b, AddSubgroup (Block h d b)) :
      Nat.card ((F p.bits).comap p.poly) = Nat.card ((F p'.bits).comap p'.poly) := by
    refine card_comap_eq p.surj p'.surj hQ ?_ AddSubgroup.index_ne_zero_of_finite
    rw [hb]
  have hlevel (q : Coefficients h d) (j : ℕ) : (q.presentation s ν).registers.level j =
      (deep _ (Even.cut s q.bits j)).comap q.poly := rfl
  have hph (q : Coefficients h d) :
      (q.presentation s ν).registers.ph = (row ν q.bits).ker.comap q.poly :=
    (AddMonoidHom.comap_ker (row ν q.bits) q.poly).symm
  refine ⟨rfl, hA, hC, hX, hO, hQ, fun j => ?_, ?_, fun j => ?_⟩
  · rw [hlevel, hlevel]
    exact key fun b => deep _ (Even.cut s b j)
  · rw [hph, hph]
    exact key fun b => (row ν b).ker
  · change Nat.card ((((row ν p.bits).ker.comap p.poly ⊓
        (deep _ (Even.cut s p.bits j)).comap p.poly) ⊔
        (deep _ (Even.cut s p.bits (j + 1))).comap p.poly : AddSubgroup p.project.ker)) =
      Nat.card ((((row ν p'.bits).ker.comap p'.poly ⊓
        (deep _ (Even.cut s p'.bits j)).comap p'.poly) ⊔
        (deep _ (Even.cut s p'.bits (j + 1))).comap p'.poly : AddSubgroup p'.project.ker))
    rw [← AddSubgroup.comap_inf, ← AddSubgroup.comap_inf,
      AddSubgroup.comap_sup_eq p.poly _ _ p.surj, AddSubgroup.comap_sup_eq p'.poly _ _ p'.surj]
    exact key fun b => ((row ν b).ker ⊓ deep _ (Even.cut s b j)) ⊔ deep _ (Even.cut s b (j + 1))

end DigitBlocks.Coefficients

namespace MarkedWires

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups

variable {S : Shape} {K K' : Region} {h d : ℕ}

namespace Central

/-- On the kernel of the scalar projection, the source and equation coordinates determine
the point (§16, `sec:merge`). -/
theorem rawValues_injective (a : Central S K h d) : Function.Injective a.rawValues := by
  intro x y hxy
  have h1 := congrArg (fun z => (z.1 : Columns S.source.α K)) hxy
  have h2 := congrArg Prod.snd hxy
  have hx : x.val.val.2 = 0 := AddMonoidHom.mem_ker.mp x.property
  have hy : y.val.val.2 = 0 := AddMonoidHom.mem_ker.mp y.property
  exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext h1 h2) (hx.trans hy.symm)))

/-- The kernel of the scalar projection is the restriction times the equation columns
(§16, `sec:merge`). -/
theorem card_ker (a : Central S K h d) :
    Nat.card a.project.ker = Nat.card a.raw * Nat.card (Columns S.equations.α K) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (AddEquiv.ofBijective a.rawValues ⟨a.rawValues_injective, a.surj⟩).toEquiv

end Central

/-- The digit ring of a band depends only on its length (§20). -/
theorem word_eq (hK : K.len = K'.len) : Word K = Word K' := by
  unfold Word
  rw [hK]

end MarkedWires

namespace JointPlan.Frame

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open MarkedWires

variable {Z : Systems} {K : Region} {h d : ℕ}

/-- **The ray sizes at `t₀` on the frame's presentation** (Proof-PrescribedRows §5.1,
trmark.tex 68–83). The energies of the reference chains of the arc diagram `ArcCharts.diagram R n`
(the form in `MarkedWindows.relReceive`) and of the frame's presentation agree if the arc band
has the length of the common band, `n` is the number of digit intervals, and the arc ingress has
the order of the common central restriction. -/
theorem energy_diagram (f : Frame Z.shape h d) (R : Ingress Z K h d) (n : ℕ) (w : ℕ → ℕ)
    (width ε : ℝ) (i : ℕ) (hn : n = (Z.shape.format width).levels ε)
    (hK : K.len = (f.common.band (w i)).len)
    (hR : Nat.card R.allowed = Nat.card (f.common.view (w i)).raw) (a : Test) :
    RaySizes.energy ((ArcCharts.diagram R n).registers.reference a) (2 * (n + 4)) =
      RaySizes.energy ((f.presentation w width ε i).registers.reference a)
        (2 * ((f.presentation w width ε i).s + 4)) := by
  subst hn
  have hW := word_eq hK
  have hcol (I : Type) : Nat.card (Columns I K) = Nat.card (Columns I (f.common.band (w i))) := by
    unfold Columns
    rw [hW]
  have hraw : Nat.card R.central.raw = Nat.card R.allowed :=
    (Nat.card_congr R.graph.toEquiv).symm
  refine Registers.SameOrders.energy_eq ?_ a _
  refine DigitBlocks.Coefficients.sameOrders R.central.coefficients (f.common.data (w i)) hK
    ?_ ?_ (hcol _) (hcol _) ?_ _ _
  · change Nat.card (Z.shape.long K) = Nat.card (Z.shape.long (f.common.band (w i)))
    simp only [Shape.long, Shape.short, Scalar, Nat.card_prod, hcol, hW]
  · change Nat.card (Word K) = Nat.card (Word (f.common.band (w i)))
    rw [hW]
  · change Nat.card R.central.project.ker = Nat.card (f.common.view (w i)).project.ker
    rw [Central.card_ker, Central.card_ker, hcol, hraw, hR]

end JointPlan.Frame

end
end SectionConjecture.LogBound
