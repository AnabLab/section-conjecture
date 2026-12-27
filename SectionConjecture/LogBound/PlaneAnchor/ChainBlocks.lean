import SectionConjecture.LogBound.PlaneAnchor.ArcNumbering
import SectionConjecture.LogBound.PlaneAnchor.FlattenChain

/-!
# Closing rows of chains

Number all pieces using only the lengths of the successive chains. The same
numbering can then be used for the densities, finite parts and slopes on
both sides of a comparison. Choose the actual vertices in the given fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti

variable {Y : SchFT ℂ} {J T : Type} [TopologicalSpace T]
    {X Y' P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)} {n : ℕ}

/-- One closed nonempty row, with its prescribed readings after projection. -/
def RealizesRow (X Y' P Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤))
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) (F : J → Fin n → ℝ → ℂ)
    (value : (cochain ℚ T).E 1 → ℚ) : Prop :=
  0 < n ∧ ∃ R : Chain (Y := Y) X Y' P Q A F,
    R.vertex 0 = R.vertex (Fin.last n) ∧
      ∀ w : (cochain ℚ T).E 1, (cochain ℚ T).Cycle w → R.reading f w = value w

/-- Keep the length, integrands and actual vertices of one part of the row. -/
structure Block (X Y' P Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤)) where
  size : ℕ
  form : J → Fin size → ℝ → ℂ
  chain : Chain (Y := Y) X Y' P Q A form

namespace Block

def start (D : Block (Y := Y) X Y' P Q A) := D.chain.vertex 0

def stop (D : Block (Y := Y) X Y' P Q A) := D.chain.vertex (Fin.last D.size)

/-- This enumeration is independent of the fibre, the columns and the paths. -/
def numbering (m : Fin n → ℕ) : (Σ i, Fin (m i)) ≃ Fin (∑ i, m i) :=
  (arc_numbering m).choose

variable (D : Fin n → Block (Y := Y) X Y' P Q A)

/-- Flatten just the integrands in the order of the successive blocks. -/
def forms : J → Fin (∑ i, (D i).size) → ℝ → ℂ :=
  let e := (numbering (fun i => (D i).size)).symm
  fun j l => (D (e l).1).form j (e l).2

/-- Glue consecutive blocks. Only one of them needs to contain an edge. -/
theorem close (p : Fin (n + 1) → Y.pt (Sp.pt (RingHom.id ℂ)))
    (i₀ : Fin n) (hn : 0 < (D i₀).size)
    (hs : ∀ i, (D i).start = p i.castSucc)
    (ht : ∀ i, (D i).stop = p i.succ)
    (hp : p 0 = p (Fin.last n))
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) (value : (cochain ℚ T).E 1 → ℚ)
    (hread : ∀ w : (cochain ℚ T).E 1, (cochain ℚ T).Cycle w →
      (∑ i, (D i).chain.reading f w) = value w) :
    RealizesRow (Y := Y) X Y' P Q A f (forms D) value := by
  let m : Fin n → ℕ := fun i => (D i).size
  let e := numbering m
  obtain ⟨v, hv₀, hv₁, hv⟩ := (arc_numbering m).choose_spec.2 _ p
    (fun i => (D i).chain.vertex) hs ht
  have edge (l : Fin (∑ i, m i)) :
      v l.castSucc = (D (e.symm l).1).chain.vertex (e.symm l).2.castSucc ∧
      v l.succ = (D (e.symm l).1).chain.vertex (e.symm l).2.succ := by
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective l
    rw [e.symm_apply_apply]
    exact hv i j
  have pos : 0 < ∑ i, m i :=
    hn.trans_le (Finset.single_le_sum (f := m) (fun i _ => Nat.zero_le _) (Finset.mem_univ i₀))
  refine ⟨pos, Chain.flatten (Y := Y) (m := m) (fun i => (D i).form) (fun i => (D i).chain)
    e.symm v (fun l => (edge l).1) (fun l => (edge l).2), hv₀.trans (hp.trans hv₁.symm), ?_⟩
  intro w hw
  exact (Chain.reading_flatten (Y := Y) (m := m) (fun i => (D i).form) (fun i => (D i).chain)
    e.symm v (fun l => (edge l).1) (fun l => (edge l).2) f w).trans (hread w hw)

end Block

end SectionConjecture.LogBound.PlaneAnchor.Clock
