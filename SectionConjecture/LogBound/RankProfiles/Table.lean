import SectionConjecture.LogBound.RankProfiles.Local
import SectionConjecture.LogBound.RankTests.Table

/-!
# Simultaneous limits for the ten tests

Lemma 17.1 (`lem:table`). Bounded stage means suffice. Take all six
limits in a single box and reuse the active coordinate in each row.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankProfiles

noncomputable section

open ScalarCopy Ranks Flags DigitBlocks
open Active Stage MeasuredFlags
variable {u v w : ℕ → ℕ} {c R h d : ℕ} {U : Ultrafilter (Stage u v c)}
variable {I J L M : OAI.NumberTheory.Transcendence.Groups.FI}
variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {b : Labels (fun j => (p.r (w j)).f) I J} {e : Labels (fun j => (a (w j)).f) L M}
variable {P : States p.r w u v c} {Q : States a w u v c}
variable {H : Ranks.Hodge h d R} {band : Scales.Band} {y : Stage u v c → Data}

/-- The ten column calculations on finite batches with common means. -/
structure Entries (band : Scales.Band) (H : Ranks.Hodge h d R)
    (U : Ultrafilter (Stage u v c)) (y : Stage u v c → Data) (p : Diagram h d)
    [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
    (b : Labels (fun j => (p.r (w j)).f) I J) (e : Labels (fun j => (a (w j)).f) L M)
    (P : States p.r w u v c) (Q : States a w u v c) : Prop where
  bounded : ∃ B : ℝ, ∀ᶠ q in U.toFilter, ∀ i, y q i ∈ Set.Icc (-B) B
  PI : First .lower .PI band H U y b P (fun k => (p.r k).U 0)
  equations : First .upper .equations band H U y b P (fun k => (p.r k).U (p.s + 1))
  pc : First .upper .pc band H U y b P (fun k => (p.r k).present (p.layout k).pc ⊥)
  pcC : First .lower .pcC band H U y b P (fun k => (p.r k).present (p.layout k).pc (p.r k).c)
  top : First .upper .top band H U y b P (fun k => (p.r k).full)
  G : First .lower .G band H U y e Q (fun k => (a k).G)
  CX : Second .upper .CX band H U y b P (fun k => (p.r k).cx)
  C : Second .upper .C band H U y b P (fun k => (p.r k).c)
  CXO : Second .lower .CXO band H U y b P (fun k => (p.r k).cxo)
  CN : Second .lower .CN band H U y e Q (fun k => (a k).cn)

/-- All bounds use the same limit. The floor is the one for the
original sampling band, independent of the two orders. -/
theorem Entries.tests (t : Entries band H U y p b e P Q) :
    ∃ z : Data, z .eta ∈ Set.Icc (Active.floor band) 1 ∧
      RankTests.Tests U p b e P Q (model H z).costs (z .eta) := by
  obtain ⟨B, hb⟩ := t.bounded
  let box (_ : Slot) := Set.Icc (-B) B
  have hc : IsCompact (Set.univ.pi box) := isCompact_univ_pi fun _ => isCompact_Icc
  have h : ∀ᶠ q in U.toFilter, y q ∈ Set.univ.pi box := hb.mono fun _ hq i _ => hq i
  obtain ⟨z, -, hz⟩ := hc.ultrafilter_le_nhds' (U.map y) h
  have he : Tendsto y U.toFilter (𝓝 z) := hz
  exact ⟨z, t.PI.interval he, t.PI.result he, t.equations.result he, t.pc.result he,
    t.pcC.result he, t.top.result he, t.G.result he, t.CX.result he, t.C.result he,
    t.CXO.result he, t.CN.result he⟩

end
end SectionConjecture.LogBound.RankProfiles
