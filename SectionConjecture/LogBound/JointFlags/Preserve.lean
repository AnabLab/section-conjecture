import SectionConjecture.LogBound.JointFlags.Joint

/-!
# Four invariant reference flags

This is the group calculation for Lemma 21.5 (`lem:fixD`). The graph
condition in each sheared pair uses the same map f. The test H would
require extra invariance of the condition N = −X with O = 0.
-/

namespace SectionConjecture.LogBound.JointFlags

noncomputable section

open Flags

variable {r : Registers}

namespace Projection

variable (a : Projection r) {g : AddAut r.B} {U : AddSubgroup r.A}
  {V : AddSubgroup r.B}

/-- The constrained part of the first register may be any subgroup of Q. -/
theorem present (D : AddSubgroup r.Q) (hv : Stable g V) :
    Stable (a.extend g) (r.present D V) := by
  rintro _ ⟨⟨q,b⟩,hb,rfl⟩
  rw [a.presented, r.mem_present]
  exact ⟨hb.1, hv b hb.2⟩

/-- The shear defining a pair commutes with the joint action. In particular
the entire graph is stable even when N and O are both free. -/
theorem pair (hu : Stable (a.extend g) U) (hv : Stable g V) :
    Stable (a.joint g) (r.pair U V) := by
  rintro ⟨x,b⟩ h
  obtain ⟨hx,hb⟩ := r.mem_pair.mp h
  apply r.mem_pair.mpr
  refine ⟨?_,hv _ hb⟩
  change a.extend g x - r.f (g b) ∈ U
  rw [← a.intertwine, ← map_sub]
  exact hu _ hx

end Projection

namespace Move

variable (m : Move r)

private theorem c : Stable m.act r.c := by
  rintro ⟨c,x,n,o⟩ h
  simp [Registers.c, AddSubgroup.mem_prod] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  simp [Registers.c, AddSubgroup.mem_prod, act]

private theorem cx : Stable m.act r.cx := by
  rintro ⟨c,x,n,o⟩ h
  simp [Registers.cx, AddSubgroup.mem_prod] at h
  obtain ⟨rfl,rfl⟩ := h
  simp [Registers.cx, AddSubgroup.mem_prod, act]

private theorem cxo : Stable m.act r.cxo := by
  rintro ⟨c,x,n,o⟩ h
  simpa [Registers.cxo, AddSubgroup.mem_prod, act] using h

variable (a : Projection r)

private theorem plus : Stable (a.extend m.act) r.plus :=
  a.present ⊤ m.c

private theorem F (i : ℕ) : Stable (a.joint m.act) (r.F i) := by
  match i with
  | 0 => exact Stable.top _
  | 1 => exact (m.plus a).prod (Stable.top m.act)
  | 2 => exact (m.plus a).prod m.cxo
  | j+3 =>
    rw [Registers.F]
    split
    · exact (a.present _ (Stable.bot m.act)).prod (Stable.bot m.act)
    · exact Stable.bot _

private theorem V (i : ℕ) : Stable (a.joint m.act) (r.V i) := by
  match i with
  | 0 | 1 => exact Stable.top _
  | 2 => exact (a.present _ (Stable.top m.act)).prod (Stable.top m.act)
  | 3 => exact a.pair (m.plus a) m.cx
  | 4 => exact a.pair (a.present _ (Stable.bot m.act)) m.c
  | j+5 =>
    rw [Registers.V]
    split
    · exact (a.present _ (Stable.bot m.act)).prod (Stable.bot m.act)
    · exact Stable.bot _

/-- One generator preserves every level of all four common references. -/
theorem invariant (j : Test) (hj : j ≠ .H) (i : ℕ) :
    Stable (a.joint m.act) (r.reference j i) := by
  cases j with
  | H => exact (hj rfl).elim
  | F => exact m.F a i
  | V => exact m.V a i
  | E =>
    match i with
    | 0 => exact Stable.top _
    | 1 => exact (Stable.top (a.extend m.act)).prod (Stable.bot m.act)
    | _+2 => exact Stable.bot _
  | graph =>
    match i with
    | 0 => exact Stable.top _
    | 1 => exact a.pair (Stable.bot _) (Stable.top m.act)
    | _+2 => exact Stable.bot _

end Move

/-- Synchronizing the exponents in the two projectors matters. The graph
is invariant under separate changes exactly when they intertwine. -/
theorem graph_iff (l : AddAut r.A) (g : AddAut r.B) :
    Stable (l.prodCongr g) r.graph ↔ ∀ b, l (r.f b) = r.f (g b) := by
  constructor
  · intro h b
    have hb : (r.f b,b) ∈ r.graph :=
      r.mem_pair.mpr ⟨AddSubgroup.mem_bot.mpr (sub_self _), AddSubgroup.mem_top _⟩
    exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp (r.mem_pair.mp (h _ hb)).1)
  · rintro h ⟨x,b⟩ hx
    have e : x = r.f b := sub_eq_zero.mp (AddSubgroup.mem_bot.mp (r.mem_pair.mp hx).1)
    subst x
    exact r.mem_pair.mpr ⟨AddSubgroup.mem_bot.mpr (sub_eq_zero.mpr (h b)), AddSubgroup.mem_top _⟩

/-- The arc test H is invariant precisely for the changes with zero
shear. Its second register contains all N variables with O zero. -/
theorem arc_iff (a : Projection r) (m : Move r) :
    Stable (a.joint m.act) r.H ↔ m.shear = 0 := by
  constructor
  · intro h
    ext n
    let b : r.B := (0,0,n,0)
    have hb : (r.f b,b) ∈ r.H := by
      rw [Registers.H, r.mem_pair, sub_self]
      exact ⟨r.G.zero_mem, by simp [b, Registers.cn, AddSubgroup.mem_prod]⟩
    have hc : m.act b ∈ r.cn := (r.mem_pair.mp (h _ hb)).2
    simpa [Registers.cn, AddSubgroup.mem_prod, Move.act, b] using hc
  · intro h
    apply a.pair
    · apply a.present
      rintro _ ⟨x,rfl⟩
      exact ⟨x, by simp [Move.act, Registers.opposite, h]⟩
    · rintro ⟨c,x,n,o⟩ hb
      simpa [Registers.cn, AddSubgroup.mem_prod, Move.act, h] using hb

end
end SectionConjecture.LogBound.JointFlags
