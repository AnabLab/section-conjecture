import SectionConjecture.LogBound.PassiveWindows.SourceReferences

/-!
# The centres installed on the base registers

In the physical sampling of #2721 both seed outputs are installed by
the base inclusion. Use exactly these inclusions on the moving and scalar
stocks. The scalar output is the split centre. Its Taylor transport is
charged separately (Proof-ScalarJunction).

The finite reference can already occupy passive slots. Keep it unchanged
while approximating the two centres, as in trcal 153–189.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks FinitePanels
open scoped Classical

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {F : Pod ι} {c : Pitch F} {s : c.Stock} {X : Safe F.C.mood}

/-- The base inclusion used by both installations of the physical
chart. Compare on a prescribed tray with origins on the unused slots. -/
theorem dist_base_place (x : AuxiliaryCompletion F.C c.m X)
    (t : s.Tray) (y : Hall F.C (X ◇ t.reg)) :
    dist ((table F.C c.l).base s.I x) (s.place t y) =
      dist (x ⊠ AuxiliaryCompletion.o F.C c.m t.reg) (AuxiliaryCompletion.put c.m y) := by
  rw [← Whole.pack_o F.C c.l t x]
  exact ((table F.C c.l).put_iso t).dist_eq _ _

variable {P d m : ℕ} {r : Regime} {k ε δ : ℝ} {v : ProductDisks.Chart r k P d}

namespace SourceReference

/-- Recentered finite comparison of the base inputs with an arbitrary
old reference. In particular the two base embeddings are made with
disjoint auxiliary slots. -/
theorem tensor_base_dist (x : AuxiliaryCompletion v.F.C v.c.m v.X)
    (y : AuxiliaryCompletion v.F.C v.c.m v.Y)
    (T : v.u.Tray) (w : Hall v.F.C ((v.X ◇ v.Y) ◇ T.reg)) :
    dist (v.join.tensor ((table v.F.C v.c.l).base v.s.I x)
        ((table v.F.C v.c.l).base v.v.I y)) (v.u.place T w) =
      dist ((x ⊠ y) ⊠ AuxiliaryCompletion.o v.F.C v.c.m T.reg) (AuxiliaryCompletion.put v.c.m w) := by
  unfold Pitch.Stock.Couple.tensor
  rw [(table v.F.C v.c.l).tensor_base]
  exact dist_base_place (s := v.u) _ _ _

/-- Approximate the two prescribed centres independently, retaining
the placements of all the old reference states. The same choice works
for every test on these old trays. This includes joint references that
mix the summands. -/
theorem exists_centres (x : AuxiliaryCompletion v.F.C v.c.m v.X)
    (y z : AuxiliaryCompletion v.F.C v.c.m v.Y)
    (hx : v.target = (table v.F.C v.c.l).base v.s.I x)
    (hz : v.split = (table v.F.C v.c.l).base v.v.I z)
    (t₀ : v.s.Tray) (q₀ : v.v.Tray) (hδ : 0 < δ) :
    ∃ (t : v.s.Tray) (q : v.v.Tray) (a : Hall v.F.C (v.X ◇ t.reg))
      (b : Hall v.F.C (v.Y ◇ q.reg)) (h : v.join.tray t₀ q₀ ≤ v.join.tray t q),
      t₀ ≤ t ∧ q₀ ≤ q ∧
      dist v.target (v.s.place t a) < δ ∧
      dist v.split (v.v.place q b) < dist z y + δ ∧
      ∀ w : Hall v.F.C ((v.X ◇ v.Y) ◇ (v.join.tray t₀ q₀).reg),
        |dist (centre v.join t q a b) (thru h w) -
          dist ((x ⊠ y) ⊠ AuxiliaryCompletion.o v.F.C v.c.m (v.join.tray t₀ q₀).reg)
            (AuxiliaryCompletion.put v.c.m w)| < 2 * δ := by
  let T := table v.F.C v.c.l
  let Y := T.base v.v.I y
  obtain ⟨t, ht, a, ha⟩ := approximate (s := v.s) (Z := fun _ : Unit => v.X)
    (fun _ => v.target) t₀ hδ
  obtain ⟨q, hq, b, hb⟩ := approximate (s := v.v) (Z := fun _ : Unit => v.Y)
    (fun _ => Y) q₀ hδ
  have h : v.join.tray t₀ q₀ ≤ v.join.tray t q := by
    unfold Pitch.Stock.Couple.tray
    rw [Supply.Tray.le_def, Supply.Tray.slots_pair, Supply.Tray.slots_pair]
    exact add_le_add (Supply.Tray.map_le v.join.f ht) (Supply.Tray.map_le v.join.g hq)
  refine ⟨t, q, a (), b (), h, ht, hq, ?_, ?_, ?_⟩
  · rw [dist_comm]
    exact (ha ()).1
  · refine (dist_triangle _ Y _).trans_lt (add_lt_add_of_le_of_lt ?_ ?_)
    · rw [hz]
      exact ((T.base_iso (I := v.v.I)).dist_eq z y).le
    · rw [dist_comm]
      exact (hb ()).1
  intro w
  let R : SourceReference v := ⟨t, q, a (), b (), thru h w⟩
  change |R.reading - _| < _
  rw [R.reading_place, ← tensor_base_dist x y (v.join.tray t₀ q₀) w]
  have he : v.u.place (v.join.tray R.t R.q) R.w = v.u.place (v.join.tray t₀ q₀) w :=
    place_thru h w
  rw [he, ← hx, two_mul]
  exact (abs_dist_sub_le _ _ _).trans_lt
    ((addCost _ _ _ _ _).trans_lt (add_lt_add (ha ()).1 (hb ()).1))

private theorem rms_of_allowance {n : ℕ} (hn : 0 < n)
    {x y : Fin n → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ j, |x j| ≤ |y j| + b) :
    Flags.rms x ≤ Flags.rms y + b := by
  let a j := |y j|
  let c (_ : Fin n) := b
  have ha : Flags.rms a = Flags.rms y := by simp only [Flags.rms, meanSq, a, sq_abs]
  have hc : Flags.rms c ≤ b := rms_le_uniform hn (fun _ => hb) (fun _ => le_rfl)
  refine le_trans ?_ ((Flags.rms_add a c).trans (add_le_add ha.le hc))
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact sq_le_sq.mpr ((h j).trans (le_abs_self _))

/-- Completed measurement on the two installed base registers with a
finite reference occupying the old passive slots. -/
def baseReading (x : AuxiliaryCompletion v.F.C v.c.m v.X)
    (y : AuxiliaryCompletion v.F.C v.c.m v.Y) (t : v.s.Tray) (q : v.v.Tray)
    (w : Hall v.F.C ((v.X ◇ v.Y) ◇ (v.join.tray t q).reg)) : ℝ :=
  dist ((x ⊠ y) ⊠ AuxiliaryCompletion.o v.F.C v.c.m (v.join.tray t q).reg)
    (AuxiliaryCompletion.put v.c.m w)

/-- Pass from the two comparisons before finite approximation to the
three RMS bounds of `exists_costs`. The inputs are the split-to-transported
error of the scalar and the distance comparison on the joint base.
The repetitions of the group play no role in these bounds. -/
theorem exists_references {Γ : Type} (g : Grouped r k d)
    (x : ∀ j, AuxiliaryCompletion (g.v j).F.C (g.v j).c.m (g.v j).X)
    (y z : ∀ j, AuxiliaryCompletion (g.v j).F.C (g.v j).c.m (g.v j).Y)
    (hx : ∀ j, (g.v j).target = (table (g.v j).F.C (g.v j).c.l).base (g.v j).s.I (x j))
    (hz : ∀ j, (g.v j).split = (table (g.v j).F.C (g.v j).c.l).base (g.v j).v.I (z j))
    (t₀ : ∀ j, (g.v j).s.Tray) (q₀ : ∀ j, (g.v j).v.Tray)
    (w : ∀ j, Hall (g.v j).F.C (((g.v j).X ◇ (g.v j).Y) ◇
      ((g.v j).join.tray (t₀ j) (q₀ j)).reg))
    (lift : Fin g.m → Γ) (X : Γ → ℝ) (hε : 0 < ε) (hs : 0 < signal k m)
    (hb : Flags.rms (fun j => dist (z j) (y j)) ≤ ε / 16 * signal k m)
    (hw : Flags.rms (fun j => baseReading (v := g.v j) (x j) (y j) (t₀ j) (q₀ j) (w j) -
      X (lift j) * signal k m) ≤ ε / 64 * signal k m) :
    ∃ R : ∀ j, SourceReference (g.v j),
      (∀ j, t₀ j ≤ (R j).t ∧ q₀ j ≤ (R j).q ∧
        ∃ h : (g.v j).join.tray (t₀ j) (q₀ j) ≤ (g.v j).join.tray (R j).t (R j).q,
          (R j).w = thru h (w j)) ∧
      Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (R j).q (R j).b)) ≤
        (3 * ε / 32) * signal k m ∧
      Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (R j).t (R j).y)) ≤
        ε / 32 * signal k m ∧
      Flags.rms (fun j => (R j).reading - X (lift j) * signal k m) ≤ ε / 32 * signal k m := by
  let e := ε / 128 * signal k m
  have he : 0 < e := by unfold e; positivity
  choose t q a b h ht hq ha hby hbr using fun j =>
    exists_centres (v := g.v j) (x j) (y j) (z j) (hx j) (hz j) (t₀ j) (q₀ j) he
  let R (j) : SourceReference (g.v j) :=
    ⟨t j, q j, a j, b j, thru (h j) (w j)⟩
  refine ⟨R, fun j => ⟨ht j, hq j, h j, rfl⟩, ?_, ?_, ?_⟩
  · refine le_trans (rms_of_allowance g.pos he.le ?_) ((add_le_add_left hb _).trans ?_)
    · intro j
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
      exact (hby j).le
    · change ε / 16 * signal k m + e ≤ _
      unfold e
      nlinarith
  · refine (rms_le_uniform g.pos (fun _ => dist_nonneg) (fun j => (ha j).le)).trans ?_
    unfold e
    nlinarith
  · refine le_trans (rms_of_allowance g.pos (show 0 ≤ 2 * e by positivity) ?_)
      ((add_le_add_left hw _).trans_eq ?_)
    · intro j
      rw [add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add (hbr j (w j)).le le_rfl)
    · unfold e
      ring

end SourceReference

end
end SectionConjecture.LogBound.PassiveWindows
