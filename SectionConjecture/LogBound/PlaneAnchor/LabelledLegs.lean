import SectionConjecture.LogBound.PlaneAnchor.CutTraces
import SectionConjecture.LogBound.PlaneAnchor.ResetGraph

/-!
# Match the two orientations in the adapted marking

At each joining edge, including Q, traverse the tree neck backwards.
The self-edges do not meet the tree neck. This is the sign convention
of trperiod, Lemma `lem:gen`, for the graph rows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Smoothing Smoothing.Necks
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {x : J.Pt} {B Y O U V : Type} [TopologicalSpace Y]
    [TopologicalSpace O] [TopologicalSpace U] [TopologicalSpace V]

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x
local notation "src" => SFT.basePt pt

/-- The non-tree edge at an ordinary attachment or at Q. -/
def attachment (S : PlaneSpread H.A (H.loc s₀).toRingHom) :
    S.a ⊕ Unit → (S.o ⊕ S.a) ⊕ Unit :=
  Sum.elim (fun k => .inl (.inr k)) .inr

/-- Place the projected graph loops with the sign that occurs in
the integral monodromy, before taking any analytic periods. -/
theorem labelled_returns
    [instTop : TopologicalSpace (Option G)]
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {c : C(U, O)} {j : C(V, O)} {f : C(Y, r.I.Z.pt pt)}
    {t : I} {lo : Path ((0 : I), (1 : Circle)) (t, 1)}
    {hi : Path (t, (1 : Circle)) ((1 : I), 1)}
    (self : ∀ i : S.o, ∃ l : Leg near c (Necks.collar neck (some (.inl (.inl i))) (1, 1))
        (Necks.collar neck (some (.inl (.inl i))) (0, 1)),
      Nonempty (AffineArc f ((r.I.c ≫ r.I.π).an pt) (atInfinity r x)
        (((hi.map (Necks.collar neck (some (.inl (.inl i)))).continuous).trans l.path).trans
          (lo.map (Necks.collar neck (some (.inl (.inl i)))).continuous))
        ((r.eo i ≫ r.I.r true).an pt src) ((r.eo i ≫ r.I.r false).an pt src)))
    (curve : ∀ i : S.a ⊕ Unit, ∃ l : Leg near c (Necks.collar neck (some (attachment S i)) (1, 1))
        (Necks.collar neck none (1, 1)),
      Nonempty (AffineArc f ((r.I.c ≫ r.I.π).an pt) (atInfinity r x)
        (((hi.map (Necks.collar neck (some (attachment S i))).continuous).trans l.path).trans
          (hi.map (Necks.collar neck none).continuous).symm)
        ((i.elim (fun e => r.ea e ≫ r.I.b) (fun _ => r.I.Q)).an pt src) (r.I.P.an pt src)))
    (line : ∀ i : S.a ⊕ Unit, ∃ l : Leg near j (Necks.collar neck none (0, 1))
        (Necks.collar neck (some (attachment S i)) (0, 1)),
      Nonempty (TraceArc f ((r.I.l ≫ r.I.π).an pt)
        (((lo.map (Necks.collar neck none).continuous).symm.trans l.path).trans
          (lo.map (Necks.collar neck (some (attachment S i))).continuous))
        (r.I.jP.an pt src) ((i.elim (fun e => r.ea e ≫ r.I.k) (fun _ => r.I.jQ)).an pt src)))
    (i : G) :
    ∃ l : ReturnLegs near neck c j (fun e => pencilSigns S e = 1) i 1 1 1 1,
      Projects (B := B) r x (.inr i) ((l.cutGraph lo hi).map f.continuous) := by
  have a (k : S.a ⊕ Unit) : pencilSigns S (attachment S k) = 1 := by cases k <;> rfl
  have join (k : S.a ⊕ Unit) :
      ∃ l : ReturnLegs near neck c j (fun e => pencilSigns S e = 1) (attachment S k) 1 1 1 1,
        Projects (B := B) r x (.inr (attachment S k)) ((l.cutGraph lo hi).map f.continuous) := by
    obtain ⟨c₁, ⟨hc⟩⟩ := curve k
    obtain ⟨j₁, ⟨hj⟩⟩ := line k
    exact ⟨.joining (a k) c₁ j₁, cut_joining r k hc hj⟩
  rcases i with (i | i) | i
  · have h : pencilSigns S (.inl (.inl i)) ≠ 1 := zero_ne_one
    obtain ⟨l, ⟨hl⟩⟩ := self i
    exact ⟨.self h l, cut_self r i hl⟩
  · exact join (.inl i)
  · exact join (.inr i)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
