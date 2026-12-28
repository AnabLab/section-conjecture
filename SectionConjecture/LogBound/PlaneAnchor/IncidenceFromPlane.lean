import SectionConjecture.LogBound.PlaneAnchor.IncidenceSpread
import SectionConjecture.LogBound.PlaneAnchor.ShrinkBranches
import Mathlib.Algebra.MvPolynomial.Cardinal

/-!
# The labelled incidence spread from the plane configuration at one generic point

Step I.2 of piece I of input 1 (`Prefix`, #2920; C2.16 of the plan on #2721), the half that does
not depend on how the configuration was spread. `PlaneSpread R x` is the plane configuration of
the pointed curve over a ring `R`. It consists of:

* the curve `C`, the joining line `L` and the plane image `Z`, with the maps `φ`, `ℓ` to `Z`;
* the two branch sections at every self-node (labels `o`) and the curve and line sections at
  every other attachment (labels `a`) and at the attachments `Q` and `P`;
* the fibre tests at the single complex point `Sp.pt x`, for an injective `x : R →+* ℂ`.

Over the chart `H` it is taken at `x := (H.loc s).toRingHom` for the generic mark `s`; over the
node field `E` of the field-level configuration at `x := E.val`. The base mark `H.zero` of the
chart may lie outside the open where the tests hold (it is the centre of the Kummer chart). So the
conclusion of `PlaneSpread.incidence` is stated on every Hall `J` with a ring map `g : R →+* J.A`
sending `x` to the base mark of `J` and inverting one function `r`. `incidence_pass` is the case of
a pass `p` to `H` sending `J.zero` to `s`; such a `J` is given by OAI's `Pass.inlet_mark`.

`avoid_generic` is the shrinking lemma for constructible sets that `shrink_branches` takes as its
hypothesis `avoid`. It is true at a complex point whose support is the generic point, and in
general only there.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- **Shrinking around the generic point.** Let `A` be a countable Noetherian domain and `φ` an
injective complex point of `Sp A`, so its support is the generic point. If a constructible set of
a separated scheme of finite type over `Sp A` contains no complex point over `φ`, then it contains
no complex point over any complex point of a neighbourhood of the generic point.

Proof: every point of the generic fibre has a residue field finitely generated over `Frac A`, which
embeds into `ℂ` over `φ` because `Frac A` is countable. So the set misses the generic fibre, and its
image is constructible (Chevalley) and misses the generic point. Its closure is then a proper closed
set, and its complement is the neighbourhood. This is the `avoid` hypothesis of `shrink_branches`
(C2.16 of #2721) at the generic complex point: trmark 95–107 removes the bad loci of the
generic configuration before choosing the point. -/
theorem avoid_generic {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Countable A]
    (φ : A →+* ℂ) (hφ : Function.Injective φ) (X : SFT (Sp A)) (B : Set X.X)
    (hB : IsConstructible B) (h : ∀ x : X.pt (Sp.pt φ), x.val.support ∉ B) :
    ∃ U : (Sp A).Opens, (Sp.pt φ).support ∈ U ∧
      ∀ t : (Sp A).pt ℂ, t.support ∈ U → ∀ y : X.pt t, y.val.support ∉ B := by
  sorry

section Points

variable {R : Type} [CommRing R] {x : (Sp R).pt ℂ} {C L Z : SchFT R} {o a : Type}

/-- The point of branch `z` at a label on the complex fibre at `x`: both branches of a self-node
are on the curve; at an attachment the true branch is on the curve and the false one on the
line. -/
def planeBranch (r : Bool → o → (SFT.base (Sp R) ⟶ C)) (b : a → (SFT.base (Sp R) ⟶ C))
    (k : a → (SFT.base (Sp R) ⟶ L)) (Q P : SFT.base (Sp R) ⟶ C)
    (jQ jP : SFT.base (Sp R) ⟶ L) (z : Bool) :
    ((o ⊕ a) ⊕ Unit) ⊕ Unit → (SFT.base (Sp R)).pt x → C.pt x ⊕ L.pt x
  | .inl (.inl (.inl e)), w => .inl ((r z e).an x w)
  | .inl (.inl (.inr e)), w => if z then .inl ((b e).an x w) else .inr ((k e).an x w)
  | .inl (.inr _), w => if z then .inl (Q.an x w) else .inr (jQ.an x w)
  | .inr _, w => if z then .inl (P.an x w) else .inr (jP.an x w)

/-- The node of a label on the complex fibre at `x`: the image of its true branch. -/
def planeNode (φ : C ⟶ Z) (ℓ : L ⟶ Z) (r : Bool → o → (SFT.base (Sp R) ⟶ C))
    (b : a → (SFT.base (Sp R) ⟶ C)) (k : a → (SFT.base (Sp R) ⟶ L))
    (Q P : SFT.base (Sp R) ⟶ C) (jQ jP : SFT.base (Sp R) ⟶ L)
    (e : ((o ⊕ a) ⊕ Unit) ⊕ Unit) (w : (SFT.base (Sp R)).pt x) : Z.pt x :=
  Sum.elim (φ.an x) (ℓ.an x) (planeBranch r b k Q P jQ jP true e w)

end Points

/-- **The plane configuration at one generic point.** Over the ring `R`:
* the curve `C`, the joining line `L` and the plane image `Z`, with the plane map `φ` and the
  line map `ℓ`;
* the two branches `r` of every self-node, and the curve and line points `b`, `k` of every other
  attachment;
* the curve points `Q`, `P` and their line points `jQ`, `jP`.

The two branches of each node have the same image. The fibre tests hold at the complex point
`Sp.pt x` of an injective `x : R →+* ℂ`:
* `off₀`: every point of `Z` that is not a node has exactly one preimage in `C ⊔ L`;
* `over₀`: the preimages of every node are exactly its two branches;
* `node₀`: distinct labels have distinct nodes.

These are the ordered fibre tests of `PlaneNodes` (`over`, `off`) and `NodeField.ordered_lifts`
on the generic fibre. The labels are `o` for self-nodes (`Double`) and `a` for attachments
(`Join`) other than `Q` and `P`. At an attachment the true branch is on the curve and the false
branch on the line, as in `PlaneNodes.branch`. -/
structure PlaneSpread (R : Type) [CommRing R] (x : R →+* ℂ) where
  /-- The curve, the joining line and the plane image. -/
  C : SchFT R
  L : SchFT R
  Z : SchFT R
  [smoothC : Smooth C.π]
  [projectiveC : IsProjective C.π]
  [smoothL : Smooth L.π]
  [projectiveL : IsProjective L.π]
  [connectedC : PathConnectedSpace (C.pt (Sp.pt x))]
  φ : C ⟶ Z
  ℓ : L ⟶ Z
  /-- The labels of the self-nodes and of the attachments other than `Q` and `P`. -/
  o : Type
  a : Type
  [fintypeO : Fintype o]
  [fintypeA : Fintype a]
  /-- The two branches of a self-node, and the curve and line points of an attachment. -/
  r : Bool → o → (SFT.base (Sp R) ⟶ C)
  b : a → (SFT.base (Sp R) ⟶ C)
  k : a → (SFT.base (Sp R) ⟶ L)
  Q : SFT.base (Sp R) ⟶ C
  P : SFT.base (Sp R) ⟶ C
  jQ : SFT.base (Sp R) ⟶ L
  jP : SFT.base (Sp R) ⟶ L
  hr : ∀ e, r true e ≫ φ = r false e ≫ φ
  hb : ∀ e, b e ≫ φ = k e ≫ ℓ
  hQ : Q ≫ φ = jQ ≫ ℓ
  hP : P ≫ φ = jP ≫ ℓ
  /-- The point `x` is injective. -/
  generic : Function.Injective x
  /-- The fibre tests at `x`. -/
  off₀ : ∀ z : Z.pt (Sp.pt x),
    (∀ (e : ((o ⊕ a) ⊕ Unit) ⊕ Unit) (w : (SFT.base (Sp R)).pt (Sp.pt x)),
      z ≠ planeNode φ ℓ r b k Q P jQ jP e w) →
    ∃! y : C.pt (Sp.pt x) ⊕ L.pt (Sp.pt x),
      Sum.elim (φ.an (Sp.pt x)) (ℓ.an (Sp.pt x)) y = z
  over₀ : ∀ (e : ((o ⊕ a) ⊕ Unit) ⊕ Unit) (w : (SFT.base (Sp R)).pt (Sp.pt x))
    (y : C.pt (Sp.pt x) ⊕ L.pt (Sp.pt x)),
    Sum.elim (φ.an (Sp.pt x)) (ℓ.an (Sp.pt x)) y =
      planeNode φ ℓ r b k Q P jQ jP e w →
    ∃! z : Bool, planeBranch r b k Q P jQ jP z e w = y
  node₀ : ∀ (e e' : ((o ⊕ a) ⊕ Unit) ⊕ Unit) (w : (SFT.base (Sp R)).pt (Sp.pt x)),
    planeNode φ ℓ r b k Q P jQ jP e w = planeNode φ ℓ r b k Q P jQ jP e' w → e = e'

namespace PlaneSpread

attribute [instance] smoothC projectiveC smoothL projectiveL connectedC fintypeO fintypeA

/-- **Step I.2, assembly.** The plane configuration at the injective complex point `x` of `R`
gives the labelled incidence spread on every Hall `J` with a ring map `g : R →+* J.A` that sends
`x` to the base mark of `J` and inverts one function `r` with `x r ≠ 0`:
* the normalization is `C ⊔ L`;
* the node scheme is one copy of the base for each label;
* `i` and `branch` are given by the node and branch sections.

The tests at `x` hold over a neighbourhood of the generic point (`shrink_branches` with
`avoid_generic`), and so does the disjointness of the node sections; `r` is a function with
nonempty principal open inside it. The curve, the line, the plane image with its two maps, the
sections `P`, `Q`, `jP`, `jQ`, and the labelled branch sections of the result are the base changes of
those of `S` along `g`; the self-nodes and other attachments of the result are one copy of the base
for each label of `S`. Trperiod 1098–1102 and 1145–1155 (the torus chart first, then the generic
configuration and a shrink), trmark 95–107; C2.16 of #2721. -/
theorem incidence {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Countable R]
    {x : R →+* ℂ} (S : PlaneSpread R x) :
    ∃ r : R, x r ≠ 0 ∧ ∀ (J : Hall) (g : R →+* J.A), (J.loc J.zero).toRingHom.comp g = x →
      IsUnit (g r) →
      ∃ (I : IncidenceSpread J) (c : SFT.Cart (Sp.map g) I.C S.C)
        (l : SFT.Cart (Sp.map g) I.J S.L) (z : SFT.Cart (Sp.map g) I.Z S.Z)
        (eo : S.o → (SFT.base (Sp J.A) ⟶ I.O)) (ea : S.a → (SFT.base (Sp J.A) ⟶ I.A)),
        (SFT.Cart.base (Sp.map g)).Comm c I.P S.P ∧
        (SFT.Cart.base (Sp.map g)).Comm c I.Q S.Q ∧
        (SFT.Cart.base (Sp.map g)).Comm l I.jP S.jP ∧
        (SFT.Cart.base (Sp.map g)).Comm l I.jQ S.jQ ∧
        c.Comm z (I.c ≫ I.π) S.φ ∧ l.Comm z (I.l ≫ I.π) S.ℓ ∧
        (∀ x : (Sp J.A).pt ℂ, Function.Bijective
          (fun q : Σ _ : S.o, (SFT.base (Sp J.A)).pt x => (eo q.1).an x q.2)) ∧
        (∀ x : (Sp J.A).pt ℂ, Function.Bijective
          (fun q : Σ _ : S.a, (SFT.base (Sp J.A)).pt x => (ea q.1).an x q.2)) ∧
        (∀ b e, (SFT.Cart.base (Sp.map g)).Comm c (eo e ≫ I.r b) (S.r b e)) ∧
        (∀ e, (SFT.Cart.base (Sp.map g)).Comm c (ea e ≫ I.b) (S.b e)) ∧
        (∀ e, (SFT.Cart.base (Sp.map g)).Comm l (ea e ≫ I.k) (S.k e)) := by
  sorry

/-- The ring of a Hall is countable: it is of finite type over a number field. -/
private lemma countable_hall (H : Hall) : Countable H.A := by
  have : Countable H.E := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℚ H.E
    exact hf.countable
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType H.E H.A)
  have : Countable (MvPolynomial (Fin n) H.E) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  exact hf.countable

/-- `incidence` at the generic mark `s` of a Hall `H`, for the Halls `J` with a pass to `H`
sending the base mark of `J` to `s` (such as those of `Pass.inlet_mark`). -/
theorem incidence_pass {H : Hall} {s : H.Mark} (S : PlaneSpread H.A (H.loc s).toRingHom) :
    ∃ r : H.A, H.loc s r ≠ 0 ∧ ∀ (J : Hall) (p : Pass J H), p.lift J.zero = s →
      IsUnit (p.ψ r) →
      ∃ (I : IncidenceSpread J) (c : SFT.Cart (Sp.map p.ψ) I.C S.C)
        (l : SFT.Cart (Sp.map p.ψ) I.J S.L) (z : SFT.Cart (Sp.map p.ψ) I.Z S.Z)
        (eo : S.o → (SFT.base (Sp J.A) ⟶ I.O)) (ea : S.a → (SFT.base (Sp J.A) ⟶ I.A)),
        (SFT.Cart.base (Sp.map p.ψ)).Comm c I.P S.P ∧
        (SFT.Cart.base (Sp.map p.ψ)).Comm c I.Q S.Q ∧
        (SFT.Cart.base (Sp.map p.ψ)).Comm l I.jP S.jP ∧
        (SFT.Cart.base (Sp.map p.ψ)).Comm l I.jQ S.jQ ∧
        c.Comm z (I.c ≫ I.π) S.φ ∧ l.Comm z (I.l ≫ I.π) S.ℓ ∧
        (∀ x : (Sp J.A).pt ℂ, Function.Bijective
          (fun q : Σ _ : S.o, (SFT.base (Sp J.A)).pt x => (eo q.1).an x q.2)) ∧
        (∀ x : (Sp J.A).pt ℂ, Function.Bijective
          (fun q : Σ _ : S.a, (SFT.base (Sp J.A)).pt x => (ea q.1).an x q.2)) ∧
        (∀ b e, (SFT.Cart.base (Sp.map p.ψ)).Comm c (eo e ≫ I.r b) (S.r b e)) ∧
        (∀ e, (SFT.Cart.base (Sp.map p.ψ)).Comm c (ea e ≫ I.b) (S.b e)) ∧
        (∀ e, (SFT.Cart.base (Sp.map p.ψ)).Comm l (ea e ≫ I.k) (S.k e)) := by
  have := countable_hall H
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  obtain ⟨r, hr, h⟩ := S.incidence
  refine ⟨r, hr, fun J p hp hu => h J p.ψ ?_ hu⟩
  ext a
  rw [← hp, p.loc_lift]
  rfl

end PlaneSpread

end SectionConjecture.LogBound.PlaneAnchor.Relative
