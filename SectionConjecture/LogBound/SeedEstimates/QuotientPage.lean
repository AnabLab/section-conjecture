import SectionConjecture.LogBound.SeedEstimates.ReservedPages
import SectionConjecture.LogBound.SeedEstimates.EmitsSource
import SectionConjecture.LogBound.SeedEstimates.AssignedSeats

/-!
# Repeated quotient on the supplied seats

The two actual leaf choices are fixed before the world.
Use the injection and reset supplied by M5.seat_blocks on this very page.
Both centres use these same seats. Each centre may have its own pattern,
fixed across its labels. The last row is tested separately from the sample.
The input readings of the two leaves and any analytic interpretation of
the resulting lattice objects are separate obligations.

Keep the separate grade certificate `∀ j, M5.Copied (p π) (idx π j) (v j)`
from the same seating. The reset equation alone does not determine the
selected grades on bands of length zero.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.RepeatedCut

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Wire Wire.Register ValuedLattice
open Schanuel Circuit HodgeBounds DiagramBounds Arena DigitWindows
open OrdinaryTree (LeafSeat)
open OrdinaryTree.LeafSeat (cols)
open scoped Alphabet

universe w

variable [Tangent.Current] {H : Hall} (z : Data H)
    {B₀ : Type} [Fintype B₀] {I : B₀ → FI} {R : B₀ → ℕ → Type}
    {P : Type w} [Core.Fits.{w}] {band : P → Region}
    (x y : LeafSeat I R band z.s.n)

abbrev shape : BlockShape :=
  let q := (LeafSeat.shape z.s.n).join (.single z.j)
  (q.join q).join (.single z.t.n)

/-- The page in Pages with the actual two fuel occurrences. -/
def issuedPage (π : P) :=
  let inner := BlockPage.anchor (Ib := cols I) (Rb := R) false (band π) z.j
  (((x.page π).join inner).join ((y.page π).join inner)).join
    (.anchor false (band π) z.t.n)

/-- The reset is the original one returned with the plan. In particular we
do not choose a new plan after either the centres or the patterns are known. -/
def QuotientPage {N : ℕ} (k : P → ℝ) (p : P → Seating.Plan R N)
    (idx : P → (shape z).J ↪ Fin N)
    (reset : ∀ π, ((p π).src (cols I)).Z ≃+
      (SamplePages.sources (issuedPage z x y π).blocks).Z) : Prop :=
  (∀ π, let v := (issuedPage z x y π).blocks
    1 ≤ k π ∧ (SamplePages.sources v).Fits N (k π) ∧ (p π).Fits (k π) ∧
      M5.AssignedReset v (p π) (idx π) (reset π)) →
  ∀ᵂ M, ∀ [BandRules M] {ρ : ★ℝ} {a : ★ Arena} {t : Temp}
      (b : RegisterModel ρ a t) (π : ★ P), t.lo = 0 →
    let K := LeafSeat.cut band π
    let L := LeafSeat.wire K z.s.n
    let S := K.wire ☆z.s.n
    let J := K.wire ☆z.j
    let pair := FI.of (z.j.α ⊕ z.j.α)
    let A := K.wire ☆pair
    let B := K.wire ☆z.t.n
    let D := K.wire ☆(FI.of (pair.α ⊕ z.t.n.α))
    let W := L.prod J
    let U := (W.prod W).prod B
    let coldJ := Wire.Register.cold a t J
    let coldB := Wire.Register.cold a t B
    let left := fun s => (x.source π t s).pack coldJ
    let right := fun s => (y.source π t s).pack coldJ
    let g : Grid.Hom A B := K.mapZ ✧(z.integral)
    ∃ (Kr : ★((shape z).J → Region))
      (v : ★(∀ j, SamplePages.Block (cols I) R ((shape z).W j) (Kr j)))
      (e : ★((∀ j, panel ((shape z).W j) (Kr j)) ≃+ U.X)),
      IsPage (issuedPage z x y) π v e ∧
      ☆(let i : (shape z).J := .inl (.inl (.inr ()))
        let j : (shape z).J := .inl (.inr (.inr ()))
        let l : (shape z).J := .inr ()
        (v i).feed.color = .inr false ∧ (v j).feed.color = .inr false ∧
        (v l).feed.color = .inr false ∧
        [idx π i, idx π j, idx π l].Nodup ∧
        ∃ d, HEq d (reset π) ∧ M5.AssignedReset v (p π) (idx π) d) ∧
      (∀ s, inputs v e t.width s = ((left s).pack (right s)).pack coldB) ∧
      ∃ (m : Grid.Hom (J.prod J) A) (n : Grid.Hom (A.prod B) D)
        (μ : Relabel (J.prod J) A) (ν : Relabel (A.prod B) D),
        HEq m (K.merge ☆z.j ☆z.j) ∧ HEq n (K.merge ☆pair ☆z.t.n) ∧
        μ.Mirrors m ∧ ν.Mirrors n ∧
        ∀ (u : z.s.n.α ≃ Ix.E ☆z.s.n) (q : z.j.α ≃ Ix.E ☆z.j),
        Coordinates z.s.n u → Coordinates z.j q →
        let F := (z.f.betti.submatrix q.symm u.symm).map (Rat.castHom (★ℚ_[2]))
        let f : Grid.Hom S J := K.pMap (numerator F)
        ∀ {Γ : Type} (song : Bool → Γ → ★(BlockStates (cols I) R a))
          (X Y : Bool → Γ → b.Obj S),
        (∀ c, Reads b (fun γ => x.source π t (song c γ)) (X c)) →
        (∀ c, Reads b (fun γ => y.source π t (song c γ)) (Y c)) →
        ∀ c, ∃ (r s : Grid.Pattern W J) (φ : Grid.Pattern U D),
          ☆(Ready (k π) (SamplePages.sample v (φ.pre e)) (p π)) ∧
          ∀ γ, let h := song c γ
            let l := r.eval (left h)
            let r' := s.eval (right h)
            let live := μ.play (l.pack r')
            let V := push m (prod (push f (X c γ)) (push f (Y c γ)))
            let root := φ.eval (inputs v e t.width h)
            b.Rep l (push f (X c γ)) ∧ b.Rep r' (push f (Y c γ)) ∧
            b.Rep live V ∧ b.Rep root (push n (prod V ⊥)) ∧
            Near ρ root (ν.play (live.pack coldB)) ∧
            residue (.row g) (b.obj (live.pack coldB)) = push g V

omit [Tangent.Current] [Core.Fits.{w}] in
private theorem merge_relabel (i j : FI) :
    ∀ᵂ M, ∀ [BandRules M] (K : Band),
      let X := (K.wire ☆i).prod (K.wire ☆j)
      let Y := K.wire ☆(FI.of (i.α ⊕ j.α))
      ∃ (m : Grid.Hom X Y) (μ : Relabel X Y),
        HEq m (K.merge ☆i ☆j) ∧ μ.Mirrors m := by
  eventually M =>
  intro _ K X Y
  have eq : Ix.sum ☆i ☆j = ☆(FI.of (i.α ⊕ j.α)) := by
    unfold Ix.sum
    transfer
    rfl
  unfold Y
  rw [← eq]
  obtain ⟨μ, hμ⟩ := (Band.merge_bij K ☆i ☆j).mirror
  exact ⟨_, μ, HEq.rfl, hμ⟩

omit [Tangent.Current] [Core.Fits.{w}] in
private theorem join_reads [M : World] [Arith M] [BandRules M]
    {ρ : ★ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
    {V W J B D : Wire} {Γ : Type}
    {l : Γ → V.Register a} {r : Γ → W.Register a}
    {X : Γ → b.Obj J} {Y : Γ → b.Obj B}
    (hl : Reads b l X) (hr : Reads b r Y) {m : Grid.Hom (J.prod B) D}
    {μ : Relabel (J.prod B) D} (mirror : μ.Mirrors m) :
    Reads b (fun j => (l j).pack (r j)) (fun j => push m (prod (X j) (Y j))) := by
  exact ((hl.pack hr).post (.ofSurj m mirror.bij.surj)).congr fun _ => residue_ofSurj ..

variable {N : ℕ} (k : P → ℝ) (p : P → Seating.Plan R N)
    (idx : P → (shape z).J ↪ Fin N)
    (reset : ∀ π, ((p π).src (cols I)).Z ≃+
      (SamplePages.sources (issuedPage z x y π).blocks).Z)

private theorem transfer_seats :
  (∀ π, let v := (issuedPage z x y π).blocks
    1 ≤ k π ∧ (SamplePages.sources v).Fits N (k π) ∧ (p π).Fits (k π) ∧
      M5.AssignedReset v (p π) (idx π) (reset π)) →
  ∀ᵂ M, ∀ (π : ★ P) {U : Wire} {Kr : ★((shape z).J → Region)}
      (v : ★(∀ j, SamplePages.Block (cols I) R ((shape z).W j) (Kr j)))
      (e : ★((∀ j, panel ((shape z).W j) (Kr j)) ≃+ U.X)),
      IsPage (issuedPage z x y) π v e →
      ☆(let i : (shape z).J := .inl (.inl (.inr ()))
        let j : (shape z).J := .inl (.inr (.inr ()))
        let l : (shape z).J := .inr ()
        (v i).feed.color = .inr false ∧ (v j).feed.color = .inr false ∧
        (v l).feed.color = .inr false ∧
        [idx π i, idx π j, idx π l].Nodup ∧
        ∃ d, HEq d (reset π) ∧ M5.AssignedReset v (p π) (idx π) d) ∧
      ∀ {D : Wire} (φ : Grid.Pattern U D),
        ☆(Ready (k π) (SamplePages.sample v (φ.pre e)) (p π)) := by
  intro seats
  eventually M =>
  intro π U Kr v e hp
  constructor
  · unfold IsPage at hp
    transfer +merge [hp]
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj hp
    obtain ⟨rfl, rfl, rfl⟩ := BlockPage.mk.inj (eq_of_heq hp)
    intro i j l
    refine ⟨rfl, rfl, rfl, ?_, reset π, HEq.rfl, (seats π).2.2.2⟩
    simp [i, j, l]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    all_goals exact (idx π).injective.ne (fun h => nomatch h)
  · intro D φ
    unfold IsPage at hp
    transfer +merge [hp]
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj hp
    obtain ⟨rfl, rfl, rfl⟩ := BlockPage.mk.inj (eq_of_heq hp)
    obtain ⟨one, fit, plan, assigned⟩ := seats π
    exact ⟨one, fit, plan, reset π, assigned.1⟩

set_option maxHeartbeats 600000 in
/-- Transfer the actual page and use the same assignment for the two
centres. The two quotient patterns are chosen before the label. The
flattened pattern represents the full sum before the final row. -/
theorem quotientPage : QuotientPage z x y k p idx reset := by
  intro seats
  have xl := x.emitsSource
  have yl := y.emitsSource
  unfold LeafSeat.EmitsSource at xl yl
  let inner := fun π => BlockPage.anchor (Ib := cols I) (Rb := R) false (band π) z.j
  let outer := fun π => BlockPage.anchor (Ib := cols I) (Rb := R) false (band π) z.t.n
  let lx := fun π => (x.page π).join (inner π)
  let ly := fun π => (y.page π).join (inner π)
  eventually M =>
  intro _ ρ a t b π lo K L S J pair A B D W U coldJ coldB left right g
  have ic := (‡(emits_anchor (Ib := cols I) (Rb := R) band z.j) lo rfl
    (a := a) (π := π) (K := K) rfl).1
  have oc := (‡(emits_anchor (Ib := cols I) (Rb := R) band z.t.n) lo rfl
    (a := a) (π := π) (K := K) rfl).1
  have ex := ‡(emits_pack x.page inner) (‡xl (a := a) π t lo) ic
  have ey := ‡(emits_pack y.page inner) (‡yl (a := a) π t lo) ic
  have both := ‡(emits_pack lx ly) ex ey
  have all := ‡(emits_pack (fun π => (lx π).join (ly π)) outer) both oc
  obtain ⟨Kr, v, e, page, source⟩ := all
  have hp : IsPage (issuedPage z x y) π v e := page
  obtain ⟨anchors, ready⟩ := ‡(transfer_seats z x y k p idx reset seats) π v e hp
  refine ⟨Kr, v, e, hp, anchors, fun s => (source s).symm, ?_⟩
  obtain ⟨m, μ, hm, hμ⟩ := ‡(merge_relabel z.j z.j) K
  obtain ⟨n, ν, hn, hν⟩ := ‡(merge_relabel pair z.t.n) K
  refine ⟨m, n, μ, ν, hm, hn, hμ, hν, ?_⟩
  intro u q _ _ F f Γ song X Y hx hy c
  have rx := (hx c).image f
  have ry := (hy c).image f
  obtain ⟨r, hr⟩ := rx.pattern
  obtain ⟨s, hs⟩ := ry.pattern
  have pairRead := join_reads rx ry hμ
  have rootRead := join_reads pairRead (Reads.single (fun _ => b.rep_cold B)) hν
  obtain ⟨φ, hφ⟩ := rootRead.pattern
  refine ⟨r, s, φ, ready φ, ?_⟩
  intro γ h l r' live V root
  have liveRep : b.Rep live V := ((hr γ).pack (hs γ)).play hμ
  have withCold := liveRep.pack (b.rep_cold B)
  have rootRep : b.Rep root (push n (prod V ⊥)) := by
    unfold root
    rw [← source]
    exact hφ γ
  refine ⟨hr γ, hs γ, liveRep, rootRep, rootRep.near (withCold.play hν), ?_⟩
  rw [withCold.obj, residue_row, sup_bot_eq]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.RepeatedCut
