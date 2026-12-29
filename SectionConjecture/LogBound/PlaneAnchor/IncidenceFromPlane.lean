import SectionConjecture.LogBound.PlaneAnchor.IncidenceSpread
import SectionConjecture.LogBound.PlaneAnchor.ShrinkBranches
import SectionConjecture.LogBound.PlaneAnchor.ShrinkConstructible
import OAI.NumberTheory.Transcendence.Geo.Proj.Coprod
import OAI.NumberTheory.Transcendence.Geo.Along.An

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

The shrinking lemma for constructible sets is main's `shrink_constructible` (the hypothesis
`avoid` of `shrink_branches`); it applies at `Sp.pt x` because the support of an injective complex
point is the generic point (`isGenericPoint_support`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- The support of an injective complex point of `Sp R` is the generic point. -/
lemma isGenericPoint_support {R : Type} [CommRing R] {x : R →+* ℂ} (hx : Function.Injective x) :
    IsGenericPoint (Sp.pt x).support Set.univ := by
  have h : (Sp.pt x).support.asIdeal = ⊥ := by
    rw [Sp.support_asIdeal_field, Sp.toRingHom_pt]
    exact (RingHom.injective_iff_ker_eq_bot x).mp hx
  let p : PrimeSpectrum R := (Sp.pt x).support
  have hp : p.asIdeal = ⊥ := h
  exact (PrimeSpectrum.closure_singleton p).trans (by rw [hp]; exact PrimeSpectrum.zeroLocus_bot)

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

/-! ### The proof of `incidence`

`Spread.Nod` is a nodal configuration of sets with its fibre tests `Nod.Tests`; the tests are
transported along bijections. `Spread.Data` is a plane configuration over a ring without the
tests, `Data.nod t` its nodal configuration of sets on the fibre at `t`, and `Data.pull` its base
change. -/

namespace Spread

/-- The labels of the nodes: self-nodes, other attachments, `Q` and `P`. -/
abbrev Lab (o a : Type) := ((o ⊕ a) ⊕ Unit) ⊕ Unit

/-- A nodal configuration of sets: the normalization `N` of the curve `Z`, the nodes `E`, and the
two branches at every node. -/
structure Nod where
  N : Type
  E : Type
  Z : Type
  π : N → Z
  i : E → Z
  br : Bool → E → N

/-- The fibre tests: off the nodes `π` is bijective, above a node the preimages are its two
branches, and distinct nodes have distinct images. -/
def Nod.Tests (F : Nod) : Prop :=
  (∀ z, z ∉ Set.range F.i → ∃! y, F.π y = z) ∧
  (∀ e y, F.π y = F.i e → ∃! b : Bool, F.br b e = y) ∧
  Function.Injective F.i

lemma Nod.Tests.map {F G : Nod} (eN : F.N ≃ G.N) (eE : F.E ≃ G.E) (eZ : F.Z ≃ G.Z)
    (hπ : ∀ y, G.π (eN y) = eZ (F.π y)) (hi : ∀ e, G.i (eE e) = eZ (F.i e))
    (hbr : ∀ b e, G.br b (eE e) = eN (F.br b e)) (h : F.Tests) : G.Tests := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun z hz => ?_, fun e y hy => ?_, fun e e' he => ?_⟩
  · obtain ⟨z, rfl⟩ := eZ.surjective z
    have hz' : z ∉ Set.range F.i := by
      rintro ⟨e, rfl⟩
      exact hz ⟨eE e, hi e⟩
    obtain ⟨y, hy, hu⟩ := h₁ z hz'
    refine ⟨eN y, show G.π (eN y) = eZ z by rw [hπ, hy], fun y' hy' => ?_⟩
    obtain ⟨y', rfl⟩ := eN.surjective y'
    have hy'' : G.π (eN y') = eZ z := hy'
    rw [hπ, eZ.apply_eq_iff_eq] at hy''
    rw [hu y' hy'']
  · obtain ⟨e, rfl⟩ := eE.surjective e
    obtain ⟨y, rfl⟩ := eN.surjective y
    rw [hπ, hi, eZ.apply_eq_iff_eq] at hy
    obtain ⟨b, hb, hu⟩ := h₂ e y hy
    refine ⟨b, show G.br b (eE e) = eN y by rw [hbr, hb], fun b' hb' => hu b' ?_⟩
    have hb'' : G.br b' (eE e) = eN y := hb'
    rwa [hbr, eN.apply_eq_iff_eq] at hb''
  · obtain ⟨e, rfl⟩ := eE.surjective e
    obtain ⟨e', rfl⟩ := eE.surjective e'
    rw [hi, hi, eZ.apply_eq_iff_eq] at he
    rw [h₃ he]

lemma Nod.Tests.comap {F G : Nod} (eN : G.N ≃ F.N) (eE : G.E ≃ F.E) (eZ : G.Z ≃ F.Z)
    (hπ : ∀ y, F.π (eN y) = eZ (G.π y)) (hi : ∀ e, F.i (eE e) = eZ (G.i e))
    (hbr : ∀ b e, F.br b (eE e) = eN (G.br b e)) (h : F.Tests) : G.Tests :=
  h.map eN.symm eE.symm eZ.symm
    (fun y => by rw [eZ.eq_symm_apply, ← hπ, eN.apply_symm_apply])
    (fun e => by rw [eZ.eq_symm_apply, ← hi, eE.apply_symm_apply])
    (fun b e => by rw [eN.eq_symm_apply, ← hbr, eE.apply_symm_apply])

/-- A plane configuration over `R`, without the fibre tests. -/
structure Data (R : Type) [CommRing R] (o a : Type) where
  C : SchFT R
  L : SchFT R
  Z : SchFT R
  φ : C ⟶ Z
  ℓ : L ⟶ Z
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

variable {R : Type} [CommRing R] {o a : Type}

namespace Data

variable (D : Data R o a)

/-- The nodal configuration of sets of `D` on the fibre at `t`. -/
def nod (t : (Sp R).pt ℂ) : Nod where
  N := D.C.pt t ⊕ D.L.pt t
  E := Σ _ : Lab o a, (SFT.base (Sp R)).pt t
  Z := D.Z.pt t
  π := Sum.elim (D.φ.an t) (D.ℓ.an t)
  i q := planeNode D.φ D.ℓ D.r D.b D.k D.Q D.P D.jQ D.jP q.1 q.2
  br z q := planeBranch D.r D.b D.k D.Q D.P D.jQ D.jP z q.1 q.2

/-- The fibre tests of `D` at `t`. -/
def Good (t : (Sp R).pt ℂ) : Prop := (D.nod t).Tests

variable {R' : Type} [CommRing R']

/-- The base change of `D` along `f`. -/
def pull (f : R →+* R') : Data R' o a where
  C := D.C.baseChange (Sp.map f)
  L := D.L.baseChange (Sp.map f)
  Z := D.Z.baseChange (Sp.map f)
  φ := D.φ.baseChange (Sp.map f)
  ℓ := D.ℓ.baseChange (Sp.map f)
  r z e := (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) (D.r z e)
  b e := (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) (D.b e)
  k e := (SFT.Cart.base (Sp.map f)).liftMap (D.L.cart (Sp.map f)) (D.k e)
  Q := (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) D.Q
  P := (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) D.P
  jQ := (SFT.Cart.base (Sp.map f)).liftMap (D.L.cart (Sp.map f)) D.jQ
  jP := (SFT.Cart.base (Sp.map f)).liftMap (D.L.cart (Sp.map f)) D.jP
  hr e := (((SFT.Cart.base _).comm_liftMap _ _).comp (SFT.comm_baseChange D.φ _)).unique
    (by rw [D.hr e]; exact ((SFT.Cart.base _).comm_liftMap _ _).comp (SFT.comm_baseChange D.φ _))
  hb e := (((SFT.Cart.base _).comm_liftMap _ _).comp (SFT.comm_baseChange D.φ _)).unique
    (by rw [D.hb e]; exact ((SFT.Cart.base _).comm_liftMap _ _).comp (SFT.comm_baseChange D.ℓ _))
  hQ := (((SFT.Cart.base _).comm_liftMap _ _).comp (SFT.comm_baseChange D.φ _)).unique
    (by rw [D.hQ]; exact ((SFT.Cart.base _).comm_liftMap _ _).comp (SFT.comm_baseChange D.ℓ _))
  hP := (((SFT.Cart.base _).comm_liftMap _ _).comp (SFT.comm_baseChange D.φ _)).unique
    (by rw [D.hP]; exact ((SFT.Cart.base _).comm_liftMap _ _).comp (SFT.comm_baseChange D.ℓ _))

/-- The fibre tests pull back. -/
lemma good_pull (f : R →+* R') (t : (Sp R').pt ℂ) (h : D.Good ((Sp.map f).pt t)) :
    (D.pull f).Good t := by
  let eN : ((D.pull f).nod t).N ≃ (D.nod ((Sp.map f).pt t)).N :=
    Equiv.sumCongr ((D.C.cart (Sp.map f)).ptEquiv t) ((D.L.cart (Sp.map f)).ptEquiv t)
  let eE : ((D.pull f).nod t).E ≃ (D.nod ((Sp.map f).pt t)).E :=
    Equiv.sigmaCongrRight fun _ => (SFT.Cart.base (Sp.map f)).ptEquiv t
  let eZ : ((D.pull f).nod t).Z ≃ (D.nod ((Sp.map f).pt t)).Z :=
    (D.Z.cart (Sp.map f)).ptEquiv t
  have hπ : ∀ y, (D.nod ((Sp.map f).pt t)).π (eN y) = eZ (((D.pull f).nod t).π y) := by
    rintro (y | y)
    · exact ((SFT.comm_baseChange D.φ _).pt y).symm
    · exact ((SFT.comm_baseChange D.ℓ _).pt y).symm
  have hbr : ∀ z q, (D.nod ((Sp.map f).pt t)).br z (eE q) =
      eN (((D.pull f).nod t).br z q) := by
    rintro z ⟨((e | e) | e) | e, w⟩ <;> cases z
    all_goals first
      | exact congrArg Sum.inl
          (((SFT.Cart.base _).comm_liftMap (D.C.cart (Sp.map f)) (D.r _ e)).pt w).symm
      | exact congrArg Sum.inl
          (((SFT.Cart.base _).comm_liftMap (D.C.cart (Sp.map f)) (D.b e)).pt w).symm
      | exact congrArg Sum.inr
          (((SFT.Cart.base _).comm_liftMap (D.L.cart (Sp.map f)) (D.k e)).pt w).symm
      | exact congrArg Sum.inl
          (((SFT.Cart.base _).comm_liftMap (D.C.cart (Sp.map f)) D.Q).pt w).symm
      | exact congrArg Sum.inr
          (((SFT.Cart.base _).comm_liftMap (D.L.cart (Sp.map f)) D.jQ).pt w).symm
      | exact congrArg Sum.inl
          (((SFT.Cart.base _).comm_liftMap (D.C.cart (Sp.map f)) D.P).pt w).symm
      | exact congrArg Sum.inr
          (((SFT.Cart.base _).comm_liftMap (D.L.cart (Sp.map f)) D.jP).pt w).symm
  refine Nod.Tests.comap (F := D.nod ((Sp.map f).pt t)) (G := (D.pull f).nod t)
    eN eE eZ hπ (fun q => ?_) hbr h
  show (D.nod _).π ((D.nod _).br true (eE q)) =
    eZ (((D.pull f).nod t).π (((D.pull f).nod t).br true q))
  rw [hbr, hπ]

end Data

/-- The data of `S`. -/
def _root_.SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.toData {x : R →+* ℂ}
    (S : PlaneSpread R x) : Data R S.o S.a :=
  ⟨S.C, S.L, S.Z, S.φ, S.ℓ, S.r, S.b, S.k, S.Q, S.P, S.jQ, S.jP, S.hr, S.hb, S.hQ, S.hP⟩

lemma good {x : R →+* ℂ} (S : PlaneSpread R x) : S.toData.Good (Sp.pt x) := by
  refine ⟨fun z hz => S.off₀ z fun e w h => hz ⟨⟨e, w⟩, h.symm⟩,
    fun q y hy => S.over₀ q.1 q.2 y hy, ?_⟩
  rintro ⟨e, w⟩ ⟨e', w'⟩ h
  obtain rfl : w = w' := Subsingleton.elim _ _
  obtain rfl := S.node₀ e e' w h
  rfl

/-! #### The coproduct construction -/

namespace Data

variable [Finite o] [Finite a] (D : Data R o a)

local notation "T" => SFT.base (Sp R)

/-- The two components of the normalization: the curve and the line. -/
abbrev Nf (z : Bool) : SchFT R := bif z then D.C else D.L

/-- The normalization `C ⊔ L`. -/
abbrev N : SchFT R := ∐ D.Nf

/-- The node scheme: one copy of the base for each label. -/
abbrev E (_ : Data R o a) : SchFT R := ∐ fun _ : Lab o a => T

/-- The self-nodes: one copy of the base for each label. -/
abbrev O (_ : Data R o a) : SchFT R := ∐ fun _ : o => T

/-- The other attachments: one copy of the base for each label. -/
abbrev A (_ : Data R o a) : SchFT R := ∐ fun _ : a => T

/-- The curve in the normalization. -/
def c : D.C ⟶ D.N := Sigma.ι D.Nf true

/-- The line in the normalization. -/
def l : D.L ⟶ D.N := Sigma.ι D.Nf false

/-- The normalization map. -/
def π : D.N ⟶ D.Z :=
  Sigma.desc fun z => Bool.rec (motive := fun z => D.Nf z ⟶ D.Z) D.ℓ D.φ z

omit [Finite o] [Finite a] in
@[reassoc (attr := simp)] lemma c_π : D.c ≫ D.π = D.φ := by
  rw [c, π, Sigma.ι_comp_desc]

omit [Finite o] [Finite a] in
@[reassoc (attr := simp)] lemma l_π : D.l ≫ D.π = D.ℓ := by
  rw [l, π, Sigma.ι_comp_desc]

/-- The branch sections at the labels. -/
def brN (z : Bool) : Lab o a → (T ⟶ D.N)
  | .inl (.inl (.inl e)) => D.r z e ≫ D.c
  | .inl (.inl (.inr e)) => bif z then D.b e ≫ D.c else D.k e ≫ D.l
  | .inl (.inr _) => bif z then D.Q ≫ D.c else D.jQ ≫ D.l
  | .inr _ => bif z then D.P ≫ D.c else D.jP ≫ D.l

/-- The two branches. -/
def br (z : Bool) : D.E ⟶ D.N := Sigma.desc (D.brN z)

/-- The node map. -/
def i : D.E ⟶ D.Z := D.br true ≫ D.π

lemma br_π (z : Bool) : D.br z ≫ D.π = D.i := by
  cases z
  · refine Sigma.hom_ext _ _ fun e => ?_
    rcases e with ((e | e) | e) | e <;>
      simp [i, br, brN, D.hr, D.hb, D.hQ, D.hP]
  · rfl

/-- The self-nodes in the node scheme. -/
def oE : D.O ⟶ D.E :=
  Sigma.desc fun e => Sigma.ι (fun _ : Lab o a => T) (.inl (.inl (.inl e)))

/-- The other attachments in the node scheme. -/
def aE : D.A ⟶ D.E :=
  Sigma.desc fun e => Sigma.ι (fun _ : Lab o a => T) (.inl (.inl (.inr e)))

/-- The node at `Q`. -/
def eQ : T ⟶ D.E := Sigma.ι (fun _ : Lab o a => T) (.inl (.inr ()))

/-- The node at `P`. -/
def eP : T ⟶ D.E := Sigma.ι (fun _ : Lab o a => T) (.inr ())

/-- The branches of the self-nodes. -/
def rO (z : Bool) : D.O ⟶ D.C := Sigma.desc (D.r z)

/-- The curve points of the other attachments. -/
def bA : D.A ⟶ D.C := Sigma.desc D.b

/-- The line points of the other attachments. -/
def kA : D.A ⟶ D.L := Sigma.desc D.k

lemma ho (z : Bool) : D.oE ≫ D.br z = D.rO z ≫ D.c :=
  Sigma.hom_ext _ _ fun e => by simp [oE, br, brN, rO]

lemma haC : D.aE ≫ D.br true = D.bA ≫ D.c :=
  Sigma.hom_ext _ _ fun e => by simp [aE, br, brN, bA]

lemma haJ : D.aE ≫ D.br false = D.kA ≫ D.l :=
  Sigma.hom_ext _ _ fun e => by simp [aE, br, brN, kA]

lemma hQC : D.eQ ≫ D.br true = D.Q ≫ D.c := by simp [eQ, br, brN]

lemma hQJ : D.eQ ≫ D.br false = D.jQ ≫ D.l := by simp [eQ, br, brN]

lemma hPC : D.eP ≫ D.br true = D.P ≫ D.c := by simp [eP, br, brN]

lemma hPJ : D.eP ≫ D.br false = D.jP ≫ D.l := by simp [eP, br, brN]

variable {D}

/-- The points of `C ⊔ L` as a sigma type. -/
def sumSigma (t : (Sp R).pt ℂ) : D.C.pt t ⊕ D.L.pt t ≃ Σ z, (D.Nf z).pt t where
  toFun := Sum.elim (fun y => ⟨true, y⟩) (fun y => ⟨false, y⟩)
  invFun q := match q with
    | ⟨true, y⟩ => .inl y
    | ⟨false, y⟩ => .inr y
  left_inv := by rintro (y | y) <;> rfl
  right_inv := by rintro ⟨_ | _, y⟩ <;> rfl

variable (D)

/-- The points of the normalization. -/
def eN (t : (Sp R).pt ℂ) : D.C.pt t ⊕ D.L.pt t ≃ D.N.pt t :=
  sumSigma t |>.trans (SFT.sigmaPtHomeo D.Nf t).toEquiv

/-- The points of the node scheme. -/
def eE (t : (Sp R).pt ℂ) : (Σ _ : Lab o a, (T).pt t) ≃ D.E.pt t :=
  (SFT.sigmaPtHomeo (fun _ : Lab o a => T) t).toEquiv

omit [Finite o] [Finite a] in
lemma eN_inl {t : (Sp R).pt ℂ} (y : D.C.pt t) : D.eN t (.inl y) = D.c.pt y := rfl

omit [Finite o] [Finite a] in
lemma eN_inr {t : (Sp R).pt ℂ} (y : D.L.pt t) : D.eN t (.inr y) = D.l.pt y := rfl

lemma eE_mk {t : (Sp R).pt ℂ} (e : Lab o a) (w : (T).pt t) :
    D.eE t ⟨e, w⟩ = (Sigma.ι (fun _ : Lab o a => T) e).pt w := rfl

/-- The nodal configuration of sets of the construction on the fibre at `t`. -/
def cnod (t : (Sp R).pt ℂ) : Nod where
  N := D.N.pt t
  E := D.E.pt t
  Z := D.Z.pt t
  π := D.π.an t
  i := D.i.an t
  br z := (D.br z).an t

lemma good_iff (t : (Sp R).pt ℂ) : D.Good t ↔ (D.cnod t).Tests := by
  have hπ : ∀ y, D.π.pt (D.eN t y) = Sum.elim (D.φ.an t) (D.ℓ.an t) y := by
    rintro (y | y)
    · rw [eN_inl, ← SFT.pt_comp, c_π]; rfl
    · rw [eN_inr, ← SFT.pt_comp, l_π]; rfl
  have hbr : ∀ z q, (D.br z).pt (D.eE t q) = D.eN t ((D.nod t).br z q) := by
    rintro z ⟨e, w⟩
    rw [eE_mk, ← SFT.pt_comp, br, Sigma.ι_comp_desc]
    rcases e with ((e | e) | e) | e <;> cases z <;> exact SFT.pt_comp _ _ _
  have hi : ∀ q, D.i.pt (D.eE t q) = (D.nod t).i q := by
    intro q
    rw [i, SFT.pt_comp, hbr]
    exact hπ _
  exact ⟨Nod.Tests.map (F := D.nod t) (G := D.cnod t) (D.eN t) (D.eE t) (Equiv.refl _) hπ hi hbr,
    Nod.Tests.comap (F := D.cnod t) (G := D.nod t) (D.eN t) (D.eE t) (Equiv.refl _) hπ hi hbr⟩

end Data

/-! #### The incidence spread over a Hall -/

/-- A morphism from a finite coproduct is a closed immersion if it is one on every summand and
the summands have disjoint images. -/
lemma isClosedImmersion_of_sigma {S : Scheme.{0}} {ι : Type} [Finite ι] (B : ι → SFT S)
    {M : SFT S} (j : (∐ B) ⟶ M) [∀ b, IsClosedImmersion (Sigma.ι B b ≫ j).hom]
    (disj : ∀ b c, b ≠ c →
      Disjoint (Set.range (Sigma.ι B b ≫ j).hom) (Set.range (Sigma.ι B c ≫ j).hom)) :
    IsClosedImmersion j.hom := by
  have hp (b : ι) (x : (B b).X) : (Sigma.ι B b ≫ j).hom x = j.hom ((Sigma.ι B b).hom x) := by
    rw [SFT.comp_hom, Scheme.Hom.comp_apply]
  have hs : SurjectiveOnStalks j.hom := by
    apply (IsZariskiLocalAtSource.iff_of_openCover
      (P := @SurjectiveOnStalks) (SFT.sigmaCover B)).mpr
    change ∀ b, SurjectiveOnStalks ((Sigma.ι B b).hom ≫ j.hom)
    intro b
    rw [← SFT.comp_hom]
    infer_instance
  have hi : Function.Injective j.hom := by
    intro x y hxy
    obtain ⟨b, x, rfl⟩ := SFT.exists_sigmaι B x
    obtain ⟨c, y, rfl⟩ := SFT.exists_sigmaι B y
    have e : (Sigma.ι B b ≫ j).hom x = (Sigma.ι B c ≫ j).hom y := by rw [hp, hp]; exact hxy
    by_cases hbc : b = c
    · subst c
      exact congrArg (Sigma.ι B b).hom ((Sigma.ι B b ≫ j).hom.isClosedEmbedding.injective e)
    · exact (Set.disjoint_left.mp (disj b c hbc) ⟨x, rfl⟩ ⟨y, e.symm⟩).elim
  have hc : IsClosedMap j.hom := by
    intro F hF
    have e : j.hom '' F = ⋃ b, (Sigma.ι B b ≫ j).hom '' ((Sigma.ι B b).hom ⁻¹' F) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨b, x, rfl⟩ := SFT.exists_sigmaι B x
        exact Set.mem_iUnion.mpr ⟨b, x, hx, hp b x⟩
      · intro hy
        obtain ⟨b, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
        exact ⟨(Sigma.ι B b).hom x, hx, (hp b x).symm⟩
    rw [e]
    exact isClosed_iUnion_of_finite fun b =>
      (Sigma.ι B b ≫ j).hom.isClosedEmbedding.isClosedMap _
        (hF.preimage (Sigma.ι B b).hom.continuous)
  exact ⟨Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap j.hom.continuous hi hc⟩

/-- A section of a separated scheme over the base is a closed immersion. -/
lemma isClosedImmersion_section {S : Scheme.{0}} {M : SFT S} (n : SFT.base S ⟶ M) :
    IsClosedImmersion n.hom := by
  have : IsClosedImmersion (n.hom ≫ M.π) := by rw [n.over]; infer_instance
  exact IsClosedImmersion.of_comp n.hom M.π

/-- Reorder the labelled points. -/
def labSigma (o a W : Type) :
    (((Σ _ : o, W) ⊕ (Σ _ : a, W)) ⊕ W) ⊕ W ≃ Σ _ : Lab o a, W where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun q => ⟨.inl (.inl (.inl q.1)), q.2⟩)
    (fun q => ⟨.inl (.inl (.inr q.1)), q.2⟩)) (fun w => ⟨.inl (.inr ()), w⟩))
    (fun w => ⟨.inr (), w⟩)
  invFun q := match q with
    | ⟨.inl (.inl (.inl e)), w⟩ => .inl (.inl (.inl ⟨e, w⟩))
    | ⟨.inl (.inl (.inr e)), w⟩ => .inl (.inl (.inr ⟨e, w⟩))
    | ⟨.inl (.inr _), w⟩ => .inl (.inr w)
    | ⟨.inr _, w⟩ => .inr w
  left_inv := by rintro (((⟨e, w⟩ | ⟨e, w⟩) | w) | w) <;> rfl
  right_inv := by rintro ⟨((e | e) | ⟨⟩) | ⟨⟩, w⟩ <;> rfl

namespace Data

variable [Finite o] [Finite a] (D : Data R o a)

local notation "T" => SFT.base (Sp R)

omit [Finite o] [Finite a] in
lemma properπ [IsProjective D.C.π] [IsProjective D.L.π] : IsProper D.π.hom := by
  have : IsProjective D.N.π := (SFT.isProjective_sigma D.Nf).mpr fun z => by
    cases z
    · exact (inferInstance : IsProjective D.L.π)
    · exact (inferInstance : IsProjective D.C.π)
  have := IsProjective.isProper D.N.π
  have : IsProper (D.π.hom ≫ D.Z.π) := by rwa [D.π.over]
  exact IsProper.of_comp D.π.hom D.Z.π

omit [Finite o] [Finite a] in
lemma hN (t : (Sp R).pt ℂ) :
    IsHomeomorph (Sum.elim (fun z : D.C.pt t => D.c.an t z) (fun z : D.L.pt t => D.l.an t z)) := by
  have : IsOpenImmersion D.c.hom := inferInstanceAs (IsOpenImmersion (Sigma.ι D.Nf true).hom)
  have : IsOpenImmersion D.l.hom := inferInstanceAs (IsOpenImmersion (Sigma.ι D.Nf false).hom)
  refine ⟨(D.c.continuous_pt t).sumElim (D.l.continuous_pt t),
    (D.c.isOpenEmbedding_pt t).isOpenMap.sumElim (D.l.isOpenEmbedding_pt t).isOpenMap, ?_⟩
  convert (D.eN t).bijective using 1
  funext y
  rcases y with y | y <;> rfl

omit [Finite a] in
lemma discreteO (t : (Sp R).pt ℂ) : DiscreteTopology (D.O.pt t) :=
  (SFT.sigmaPtHomeo (fun _ : o => T) t).discreteTopology

omit [Finite o] in
lemma discreteA (t : (Sp R).pt ℂ) : DiscreteTopology (D.A.pt t) :=
  (SFT.sigmaPtHomeo (fun _ : a => T) t).discreteTopology

lemma discreteE (t : (Sp R).pt ℂ) : DiscreteTopology (D.E.pt t) :=
  (SFT.sigmaPtHomeo (fun _ : Lab o a => T) t).discreteTopology

lemma hE (t : (Sp R).pt ℂ) :
    IsHomeomorph (Sum.elim (Sum.elim (Sum.elim (fun z : D.O.pt t => D.oE.an t z)
      (fun z : D.A.pt t => D.aE.an t z)) (fun z : (T).pt t => D.eQ.an t z))
      (fun z : (T).pt t => D.eP.an t z)) := by
  have := D.discreteO t
  have := D.discreteA t
  have := D.discreteE t
  refine ⟨continuous_of_discreteTopology, fun _ _ => isOpen_discrete _, ?_⟩
  let m := Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr
    (SFT.sigmaPtHomeo (fun _ : o => T) t).toEquiv (SFT.sigmaPtHomeo (fun _ : a => T) t).toEquiv)
    (Equiv.refl ((T).pt t))) (Equiv.refl ((T).pt t))
  have key : (Sum.elim (Sum.elim (Sum.elim (fun z : D.O.pt t => D.oE.an t z)
      (fun z : D.A.pt t => D.aE.an t z)) (fun z : (T).pt t => D.eQ.an t z))
      (fun z : (T).pt t => D.eP.an t z)) ∘ m = D.eE t ∘ labSigma o a ((T).pt t) := by
    funext q
    rcases q with (((⟨e, w⟩ | ⟨e, w⟩) | w) | w)
    · change D.oE.pt ((Sigma.ι (fun _ : o => T) e).pt w) =
        (Sigma.ι (fun _ : Lab o a => T) (.inl (.inl (.inl e)))).pt w
      rw [← SFT.pt_comp, oE, Sigma.ι_comp_desc]
    · change D.aE.pt ((Sigma.ι (fun _ : a => T) e).pt w) =
        (Sigma.ι (fun _ : Lab o a => T) (.inl (.inl (.inr e)))).pt w
      rw [← SFT.pt_comp, aE, Sigma.ι_comp_desc]
    · rfl
    · rfl
  refine (Function.Bijective.of_comp_iff _ m.bijective).mp ?_
  rw [key]
  exact (D.eE t).bijective.comp (labSigma o a _).bijective

variable {J : Hall} (D : Data J.A o a)

lemma closedI (h : ∀ t, D.Good t) : IsClosedImmersion D.i.hom := by
  have : Algebra.FiniteType ℚ J.A :=
    Algebra.FiniteType.trans (S := J.E) inferInstance inferInstance
  have : LocallyOfFiniteType (Sp.map (algebraMap ℚ J.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have (e : Lab o a) :
      IsClosedImmersion (Sigma.ι (fun _ : Lab o a => SFT.base (Sp J.A)) e ≫ D.i).hom :=
    isClosedImmersion_section _
  refine isClosedImmersion_of_sigma _ D.i fun e e' hne =>
    Set.disjoint_left.mpr fun z hz hz' => hne ?_
  obtain ⟨v, hv⟩ := (D.Z.π ≫ Sp.map (algebraMap ℚ J.A)).complex_point z
  let v' : D.Z.pt (D.Z.π.pt v) := ⟨v, rfl⟩
  obtain ⟨w, hw⟩ :=
    ((Sigma.ι (fun _ : Lab o a => SFT.base (Sp J.A)) e ≫ D.i).ac_mem_range v').mpr
      (by show v.support ∈ _; rw [hv]; exact hz)
  obtain ⟨w', hw'⟩ :=
    ((Sigma.ι (fun _ : Lab o a => SFT.base (Sp J.A)) e' ≫ D.i).ac_mem_range v').mpr
      (by show v.support ∈ _; rw [hv]; exact hz')
  have key : D.eE _ ⟨e, w⟩ = D.eE _ ⟨e', w'⟩ :=
    ((D.good_iff (D.Z.π.pt v)).mp (h _)).2.2 (by
      change D.i.pt ((Sigma.ι (fun _ : Lab o a => SFT.base (Sp J.A)) e).pt w) =
        D.i.pt ((Sigma.ι (fun _ : Lab o a => SFT.base (Sp J.A)) e').pt w')
      rw [← SFT.pt_comp, ← SFT.pt_comp, hw, hw'])
  exact congrArg Sigma.fst ((D.eE _).injective key)

/-- The labelled incidence spread of `D` over `J`, when the tests hold at every complex point. -/
def toIncidence [Smooth D.C.π] [IsProjective D.C.π] [IsProjective D.L.π]
    [PathConnectedSpace (D.C.pt (J.seat (J.loc J.zero)))] (h : ∀ t, D.Good t) :
    IncidenceSpread J :=
  have := D.closedI h
  have := D.properπ
  have := D.discreteO (J.seat (J.loc J.zero))
  have := D.discreteA (J.seat (J.loc J.zero))
  have : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have : Smooth D.O.π := (SFT.sigma_local_iff (P := @Smooth) _).mpr fun _ => inferInstance
  have : Smooth D.A.π := (SFT.sigma_local_iff (P := @Smooth) _).mpr fun _ => inferInstance
  { C := D.C, J := D.L, O := D.O, A := D.A, N := D.N, E := D.E, Z := D.Z
    projectiveO := (SFT.isProjective_sigma _).mpr fun _ => inferInstance
    projectiveA := (SFT.isProjective_sigma _).mpr fun _ => inferInstance
    i := D.i, π := D.π, branch := D.br, branch_π := D.br_π
    offNodes := fun s => ((D.good_iff s).mp (h s)).1
    onNodes := fun s => ((D.good_iff s).mp (h s)).2.1
    c := D.c, l := D.l, o := D.oE, attach := D.aE, eQ := D.eQ, eP := D.eP
    hN := D.hN, hE := D.hE
    r := D.rO, b := D.bA, k := D.kA, Q := D.Q, P := D.P, jQ := D.jQ, jP := D.jP
    t := D.L.toBase, htQ := Subsingleton.elim _ _, htP := Subsingleton.elim _ _
    ho := D.ho, haC := D.haC, haJ := D.haJ, hQC := D.hQC, hQJ := D.hQJ, hPC := D.hPC,
    hPJ := D.hPJ }

end Data

/-! #### Shrinking around the generic point -/

section Shrink

open ShrinkBranches

variable {S : Scheme.{0}} {Z N E : SFT S} {t : S.pt ℂ}

/-- The points of `E ×_Z E` off the diagonal. -/
def offDiag (i : E ⟶ Z) : Set (pullback i i).X := (Set.range (diag i).hom)ᶜ

lemma isConstructible_offDiag [AlgebraicGeometry.IsNoetherian S] (i : E ⟶ Z) :
    IsConstructible (offDiag i) :=
  (isConstructible_range _).compl

lemma injective_iff (i : E ⟶ Z) :
    Function.Injective (i.pt (s := t)) ↔
      ∀ p : (pullback i i).pt t, p.val.support ∉ offDiag i := by
  constructor
  · intro h p hp
    apply hp
    refine ((diag i).ac_mem_range p).mp ((mem_range_diag i p).mpr (h ?_))
    rw [← SFT.pt_comp, ← SFT.pt_comp, pullback.condition]
  · intro h e e' he
    obtain ⟨p, rfl, rfl⟩ := exists_pullback_pt he
    exact (mem_range_diag i p).mp (((diag i).ac_mem_range p).mpr (not_not.mp (h p)))

/-- `over_iff` with the injectivity of `i` at `t` in place of `Mono i`. -/
lemma over_iff' (i : E ⟶ Z) (π : N ⟶ Z) (a : Bool → (E ⟶ N)) (ha : ∀ b, a b ≫ π = i)
    (hi : Function.Injective (i.pt (s := t))) :
    (∀ (e : E.pt t) (y : N.pt t), π.pt y = i.pt e → ∃! b : Bool, (a b).pt e = y) ↔
      (∀ y : N.pt t, y.val.support ∉ unlabelled i π a) ∧
        ∀ y : N.pt t, y.val.support ∉ crossed a := by
  simp only [notMem_unlabelled, notMem_crossed]
  have hπ (b : Bool) (e : E.pt t) : π.pt ((a b).pt e) = i.pt e := by rw [← SFT.pt_comp, ha]
  have label {b : Bool} {e e' : E.pt t} (h : π.pt ((a b).pt e') = i.pt e) : e' = e :=
    hi ((hπ b e').symm.trans h)
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro y ⟨e, he⟩
      obtain ⟨b, hb⟩ := (h e y he.symm).exists
      exact ⟨b, e, hb⟩
    · rintro y ⟨⟨e, rfl⟩, e', he'⟩
      obtain rfl : e' = e := label (he' ▸ hπ false e)
      exact Bool.false_ne_true ((h e' _ (hπ false e')).unique rfl he')
  · rintro ⟨h₁, h₂⟩ e y hy
    obtain ⟨b, e', rfl⟩ := h₁ y ⟨e, hy.symm⟩
    obtain rfl := label hy
    refine ⟨b, rfl, fun c hc => ?_⟩
    by_contra hne
    cases b <;> cases c
    · exact hne rfl
    · exact h₂ _ ⟨⟨e', rfl⟩, e', hc⟩
    · exact h₂ _ ⟨⟨e', hc⟩, e', rfl⟩
    · exact hne rfl

end Shrink

/-- The tests at the generic point `Sp.pt x` hold at every complex point where one function `r`
with `x r ≠ 0` does not vanish: the proof of `shrink_branches`, with `shrink_constructible` for
`avoid`, and the same for the injectivity of the node map. -/
lemma Data.exists_good [IsNoetherianRing R] [Finite o] [Finite a]
    (D : Data R o a) (x : R →+* ℂ) (hx : Function.Injective x) (h : D.Good (Sp.pt x)) :
    ∃ r : R, x r ≠ 0 ∧ ∀ t : (Sp R).pt ℂ, t.toRingHom r ≠ 0 → D.Good t := by
  obtain ⟨h₁, h₂, h₃⟩ := (D.good_iff _).mp h
  obtain ⟨m₁, m₂⟩ := (ShrinkBranches.off_iff D.i D.π).mp h₁
  obtain ⟨m₃, m₄⟩ := (over_iff' D.i D.π D.br D.br_π h₃).mp h₂
  have m₅ := (injective_iff D.i).mp h₃
  have avoid := shrink_constructible (Sp.pt x) (isGenericPoint_support hx)
  obtain ⟨U₁, hx₁, hU₁⟩ :=
    avoid D.Z _ (ShrinkBranches.isConstructible_missed D.i D.π) m₁
  obtain ⟨U₂, hx₂, hU₂⟩ :=
    avoid _ _ (ShrinkBranches.isConstructible_doubled D.i D.π) m₂
  obtain ⟨U₃, hx₃, hU₃⟩ :=
    avoid D.N _ (ShrinkBranches.isConstructible_unlabelled D.i D.π D.br) m₃
  obtain ⟨U₄, hx₄, hU₄⟩ :=
    avoid D.N _ (ShrinkBranches.isConstructible_crossed D.br) m₄
  obtain ⟨U₅, hx₅, hU₅⟩ := avoid _ _ (isConstructible_offDiag D.i) m₅
  have hxU : (Sp.pt x).support ∈ U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ⊓ U₅ := ⟨⟨⟨⟨hx₁, hx₂⟩, hx₃⟩, hx₄⟩, hx₅⟩
  obtain ⟨_, ⟨r, rfl⟩, hxr, hrU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hxU
      (U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ⊓ U₅).isOpen
  refine ⟨r, ?_, fun t ht => ?_⟩
  · have := (Sp.complex_support_mem (Sp.pt x) r).mp hxr
    rwa [Sp.toRingHom_pt] at this
  · obtain ⟨⟨⟨⟨ht₁, ht₂⟩, ht₃⟩, ht₄⟩, ht₅⟩ := hrU ((Sp.complex_support_mem t r).mpr ht)
    have hinj := (injective_iff D.i).mpr (hU₅ t ht₅)
    exact (D.good_iff t).mpr ⟨(ShrinkBranches.off_iff D.i D.π).mpr ⟨hU₁ t ht₁, hU₂ t ht₂⟩,
      (over_iff' D.i D.π D.br D.br_π hinj).mpr ⟨hU₃ t ht₃, hU₄ t ht₄⟩, hinj⟩

end Spread

/-- **Step I.2, assembly.** The plane configuration at the injective complex point `x` of `R`
gives the labelled incidence spread on every Hall `J` with a ring map `g : R →+* J.A` that sends
`x` to the base mark of `J` and inverts one function `r` with `x r ≠ 0`:
* the normalization is `C ⊔ L`;
* the node scheme is one copy of the base for each label;
* `i` and `branch` are given by the node and branch sections.

The tests at `x` hold over a neighbourhood of the generic point (`shrink_branches` with
`shrink_constructible`), and so does the disjointness of the node sections; `r` is a function with
nonempty principal open inside it. The curve, the line, the plane image with its two maps, the
sections `P`, `Q`, `jP`, `jQ`, and the labelled branch sections of the result are the base changes
of those of `S` along `g`; the self-nodes and other attachments of the result are one copy of the
base for each label of `S`. Trperiod 1098–1102 and 1145–1155 (the torus chart first, then the
generic configuration and a shrink), trmark 95–107; C2.16 of #2721. -/
theorem incidence {R : Type} [CommRing R] [IsNoetherianRing R]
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
  obtain ⟨r, hr, hgood⟩ := S.toData.exists_good x S.generic (Spread.good S)
  refine ⟨r, hr, fun J g hg hu => ?_⟩
  have hD : ∀ t, (S.toData.pull g).Good t := fun t => S.toData.good_pull g t (hgood _ (by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply]
    exact (hu.map t.toRingHom).ne_zero))
  have hseat : (Sp.map g).pt (J.seat (J.loc J.zero)) = Sp.pt x := by
    change (Sp.map g).pt (Sp.pt (J.loc J.zero).toRingHom) = _
    rw [Sp.map_pt, Sp.toRingHom_pt, hg]
  have : PathConnectedSpace ((S.toData.pull g).C.pt (J.seat (J.loc J.zero))) :=
    ((S.C.cart (Sp.map g)).ptHomeo hseat).symm.pathConnectedSpace
  have : Smooth (S.toData.pull g).C.π := (S.C.cart (Sp.map g)).smooth_π
  have : IsProjective (S.toData.pull g).C.π :=
    IsProjective.of_isPullback (S.C.cart (Sp.map g)).pb inferInstance
  have : IsProjective (S.toData.pull g).L.π :=
    IsProjective.of_isPullback (S.L.cart (Sp.map g)).pb inferInstance
  refine ⟨(S.toData.pull g).toIncidence hD, S.C.cart (Sp.map g), S.L.cart (Sp.map g),
    S.Z.cart (Sp.map g), Sigma.ι (fun _ : S.o => SFT.base (Sp J.A)),
    Sigma.ι (fun _ : S.a => SFT.base (Sp J.A)), (SFT.Cart.base _).comm_liftMap _ _,
    (SFT.Cart.base _).comm_liftMap _ _, (SFT.Cart.base _).comm_liftMap _ _,
    (SFT.Cart.base _).comm_liftMap _ _, ?_, ?_, fun x => (SFT.sigmaPtHomeo _ x).bijective,
    fun x => (SFT.sigmaPtHomeo _ x).bijective, fun b e => ?_, fun e => ?_, fun e => ?_⟩
  · exact (congrArg (fun X => (S.C.cart (Sp.map g)).Comm (S.Z.cart (Sp.map g)) X S.φ)
      (Spread.Data.c_π (S.toData.pull g))).mpr (SFT.comm_baseChange S.φ _)
  · exact (congrArg (fun X => (S.L.cart (Sp.map g)).Comm (S.Z.cart (Sp.map g)) X S.ℓ)
      (Spread.Data.l_π (S.toData.pull g))).mpr (SFT.comm_baseChange S.ℓ _)
  · exact (congrArg (fun X => (SFT.Cart.base (Sp.map g)).Comm (S.C.cart (Sp.map g)) X (S.r b e))
      (Sigma.ι_comp_desc ((S.toData.pull g).r b) e)).mpr ((SFT.Cart.base _).comm_liftMap _ _)
  · exact (congrArg (fun X => (SFT.Cart.base (Sp.map g)).Comm (S.C.cart (Sp.map g)) X (S.b e))
      (Sigma.ι_comp_desc (S.toData.pull g).b e)).mpr ((SFT.Cart.base _).comm_liftMap _ _)
  · exact (congrArg (fun X => (SFT.Cart.base (Sp.map g)).Comm (S.L.cart (Sp.map g)) X (S.k e))
      (Sigma.ι_comp_desc (S.toData.pull g).k e)).mpr ((SFT.Cart.base _).comm_liftMap _ _)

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
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  obtain ⟨r, hr, h⟩ := S.incidence
  refine ⟨r, hr, fun J p hp hu => h J p.ψ ?_ hu⟩
  ext a
  rw [← hp, p.loc_lift]
  rfl

end PlaneSpread

end SectionConjecture.LogBound.PlaneAnchor.Relative
