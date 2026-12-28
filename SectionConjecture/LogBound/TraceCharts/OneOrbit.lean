import SectionConjecture.LogBound.TraceCharts.RoomIncidences

/-!
# One orbit by continuation over the spread

Trmark 189–220, item (c) of the H instruction (#2120, #3672 comment 8157434443). The frames of
the finite diagram are taken over the connected spread `U′`. The finite étale set of markings
`𝒯_k → U′` has, over one point of `U′`, one orbit of the frame changes. Every other marking is
carried into that fibre by an étale path in `U′`, and the coordinates do not change along it. So
some frame change carries the coordinates of each raw joint ticket to the coordinates `D_*` of a
fixed one.

The joint algebra `AtOrder.joint` itself lives over the translated cover `C.P.Cover B.ring`. That
cover is the pullback of the spread with all its components (`ScalarChart.Pullback.Cover`), so it
need not be connected, and the frame changes act only within one of its fibres. Therefore the
continuation does not run in the joint algebra. It runs in a finite étale algebra `T` over a
connected base `W`, a localization of the spread, through which every incidence factors
(`SeedLines.JointSpread`).

* `RoomPoints.coordOf`, `RoomPoints.coordOf_trSol`: the coordinate of a geometric solution over
  any base point, constant along étale paths;
* `RoomPoints.coordAt_trSol`: the coordinate of a point read through a map `P → T` over a map of
  bases `R₀ → W` does not change when the point of `T` moves along an étale path of `W`;
* `SeedLines.JointSpread`: the connected base `W`, the algebra `T` of all frames over it, its
  map into the joint algebra, and the rooms of the vertices on `T`;
* `SeedLines.SpreadIncidence`: an incidence read through `T`. Incidences in the frame of one
  vertex are of this form by construction (`SpreadIncidence.ofRoom`);
* `SeedLines.JointSpread.FibreOrbit`: over one point of `W`, one frame change relates the
  coordinates of any two points of `T`. On the actual cover this is the torsor property of the
  frames at each vertex together with the change of each coordinate under the frames;
* `SeedLines.JointDiagram.oneOrbit_ofIncidences`: the diagram of the incidences is in one orbit.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors
open OAI.NumberTheory.Transcendence.OverPoint AlgebraicGeometry

/-! ### Coordinates along étale paths -/

namespace RoomPoints

variable {R A : Type} [CommRing R] [CommRing A] [ConnectedSpace (PrimeSpectrum R)]
  [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
  {x : (EtSite (Sp R)).pt} {V : Type}

variable (x) in
/-- The coordinate of a geometric solution over any base point `y`: transport it to `x` along a
chosen étale path. -/
def coordOf (c : Sol x.rv A → V) (y : (EtSite (Sp R)).pt) (p : Sol y.rv A) : V :=
  c ((Classical.choice (EtSite.path_nonempty x y)).trSol.symm p)

/-- The coordinate of a map to an algebraically closed field is the coordinate of its point. -/
theorem coordAt_eq_coordOf (c : Sol x.rv A → V) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (t : A →+* Ω) : coordAt x c t = coordOf x c _ (point t) := rfl

/-- **A loop-invariant coordinate is constant along étale paths.** -/
theorem coordOf_trSol {c : Sol x.rv A → V}
    (hc : ∀ (g : EtPath x x) p, c (g.trSol p) = c p) {y y' : (EtSite (Sp R)).pt}
    (g : EtPath y y') (p : Sol y.rv A) : coordOf x c y' (g.trSol p) = coordOf x c y p := by
  unfold coordOf
  generalize Classical.choice (EtSite.path_nonempty x y) = q
  generalize Classical.choice (EtSite.path_nonempty x y') = q'
  have h := hc (q.trans (g.trans q'.symm)) (q.trSol.symm p)
  simp only [Site.FPath.trSol_trans, Site.FPath.trSol_symm, Equiv.trans_apply,
    Equiv.apply_symm_apply] at h
  exact h

/-- Solutions identified by an embedding of geometric points have the same coordinate. -/
theorem coordOf_embedding {c : Sol x.rv A → V}
    (hc : ∀ (g : EtPath x x) p, c (g.trSol p) = c p) {y y' : (EtSite (Sp R)).pt}
    (e : EtEmbedding y y') (p : Sol y.rv A) (p' : Sol y'.rv A) (h : ∀ a, e.hom (p a) = p' a) :
    coordOf x c y' p' = coordOf x c y p := by
  have hp : e.path.trSol p = p' := Sol.ext fun a => (e.path_trSol p a).trans (h a)
  rw [← hp, coordOf_trSol hc]

variable {W T : Type} [CommRing W] [CommRing T] [ConnectedSpace (PrimeSpectrum W)]
  [Algebra W T] [Algebra.Etale W T] [Module.Finite W T]

/-- **Continuation over a second connected base.** Read a point of `T` through a map `θ : A → T`
over a map of bases `τ : R → W`. Moving the point along an étale path of `W` does not change
its coordinate: the path pushes forward to an étale path of `R` that moves the read point
(`trSol_res` of openai/math). -/
theorem coordAt_trSol {c : Sol x.rv A → V}
    (hc : ∀ (g : EtPath x x) p, c (g.trSol p) = c p) (θ : A →+* T) (τ : R →+* W)
    (hθ : ∀ r, θ (algebraMap R A r) = algebraMap W T (τ r)) {w₀ w : (EtSite (Sp W)).pt}
    (γ : EtPath w₀ w) (p : Sol w₀.rv T) :
    coordAt x c ((γ.trSol p).toRingHom.comp θ) = coordAt x c (p.toRingHom.comp θ) := by
  let f : Sol ((algebraMap W T).comp τ) A := ⟨θ, fun r => hθ r⟩
  have bridge (v : (EtSite (Sp W)).pt) (t : Sol v.rv T) :
      coordAt x c (t.toRingHom.comp θ) = coordOf x c _ (EtSite.res f v t) := by
    have he : (RingHom.id v.Ω).comp ((EtSite.spMap τ).pt v).rv =
        (ofRing ((t.toRingHom.comp θ).comp (algebraMap R A))).rv := by
      rw [RingHom.id_comp, rv_ofRing]
      refine (v.rv_push τ).trans (RingHom.ext fun r => ?_)
      simp [hθ]
    exact coordOf_embedding hc (EtEmbedding.ofRing (RingHom.id v.Ω) he) (EtSite.res f v t)
      (point (t.toRingHom.comp θ)) fun a => rfl
  rw [bridge, bridge, ← Site.FPath.trSol_res γ p f, coordOf_trSol hc]

end RoomPoints

/-! ### The joint algebra over the spread -/

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- **The frames over the spread.** A connected base `W` and a finite étale algebra `T` over it,
with a map into the joint algebra. The room of each vertex maps into `T`, over a map of its base
into `W`, and then into the joint algebra as the room functions do. On the actual cover `W` is
the spread `B.ring` localized at the vertex conditions, and `T` is the product over the vertices
of the rooms pulled back to `W` by their central maps. The joint algebra itself is not used for
the continuation: it lives over the translated cover, which need not be connected. -/
structure JointSpread where
  /-- The connected base of the continuation. -/
  W : Type
  [ringW : CommRing W]
  [connW : ConnectedSpace (PrimeSpectrum W)]
  /-- The finite étale algebra of all frames over the base. -/
  T : Type
  [ringT : CommRing T]
  [algT : Algebra W T]
  [etaleT : Algebra.Etale W T]
  [finiteT : Module.Finite W T]
  /-- Its map into the joint algebra. -/
  φ : T →+* AtOrder.joint a F levels e₀ he₀
  /-- The central map of the base of each room into `W`. -/
  centre : ∀ v : Σ t, J t, (AtOrder.room a F levels e₀ he₀ v).D →+* W
  /-- The functions of each room, on `T`. -/
  frame : ∀ v : Σ t, J t, (AtOrder.room a F levels e₀ he₀ v).E →+* T
  frame_base : ∀ v d, frame v (algebraMap _ (AtOrder.room a F levels e₀ he₀ v).E d) =
    algebraMap W T (centre v d)
  /-- On the joint algebra they are the room functions. -/
  frame_joint : ∀ v, φ.comp (frame v) = a.roomMap F levels e₀ he₀ v

attribute [instance] JointSpread.ringW JointSpread.connW JointSpread.ringT
  JointSpread.algT JointSpread.etaleT JointSpread.finiteT

variable {a F levels e₀ he₀}

/-- **An incidence read through the spread.** An incidence whose descent maps into `T`, over a
map of its descent base into `W`, compatibly with its map into the joint algebra. -/
structure SpreadIncidence (Js : a.JointSpread F levels e₀ he₀) where
  /-- The incidence. -/
  inc : a.ReadIncidence F levels e₀ he₀
  /-- Its descent base maps into the base of the spread. -/
  τ : inc.R₀ →+* Js.W
  /-- Its descent algebra maps into `T`. -/
  θ : inc.P →+* Js.T
  θ_base : ∀ r, θ (algebraMap inc.R₀ inc.P r) = algebraMap Js.W Js.T (τ r)
  /-- Its map into the joint algebra goes through `T`. -/
  ψ_eq : inc.ψ = Js.φ.comp θ

namespace SpreadIncidence

variable {Js : a.JointSpread F levels e₀ he₀}

/-- **An incidence in the frame of one vertex**, read on its room, through the spread. -/
def ofRoom (Js : a.JointSpread F levels e₀ he₀) (v : Σ t, J t) (kind : DiagramKind)
    [ConnectedSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D)] {Value : Type}
    [Finite Value] (base : (EtSite (Sp (AtOrder.room a F levels e₀ he₀ v).D)).pt)
    (coord : Sol base.rv (AtOrder.room a F levels e₀ he₀ v).E → Value)
    (invariant : ∀ (g : EtPath base base) p, coord (g.trSol p) = coord p)
    (act : GL (F v.1).I (ZMod (2 ^ levels v.1)) → Value → Value) : SpreadIncidence Js where
  inc := ReadIncidence.ofRoom a F levels e₀ he₀ v kind base coord invariant act
  τ := Js.centre v
  θ := Js.frame v
  θ_base := Js.frame_base v
  ψ_eq := (Js.frame_joint v).symm

/-- The coordinate of the incidence at a point of `T`. -/
def readT (x : SpreadIncidence Js) (t : Js.T →+* qbar) : x.inc.Value :=
  RoomPoints.coordAt x.inc.base x.inc.coord (t.comp x.θ)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The coordinate of a raw joint ticket is read through `T`. -/
theorem read_eq (x : SpreadIncidence Js) (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    x.inc.read u = x.readT (u.comp Js.φ) := by
  unfold ReadIncidence.read readT
  rw [x.ψ_eq]
  rfl

end SpreadIncidence

/-- **One orbit in a fibre of the spread.** Over one point of `W`, one frame change relates the
coordinates of any two points of `T`, for all the incidences at once. On the actual cover the
fibre of `T` is the product of the fibres of the rooms, each a torsor under the frame changes
at its vertex, so this is the change of each coordinate under the frames. -/
def JointSpread.FibreOrbit (Js : a.JointSpread F levels e₀ he₀) {Λ : Type}
    (inc : Λ → SpreadIncidence Js) : Prop :=
  ∀ t t' : Js.T →+* qbar, t.comp (algebraMap Js.W Js.T) = t'.comp (algebraMap Js.W Js.T) →
    ∃ g : a.VertexChanges F levels, ∀ α, (inc α).inc.act g ((inc α).readT t) = (inc α).readT t'

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **One orbit (item (c) of the H instruction).** Incidences read through the spread, with one
orbit of the frame changes in each fibre of the spread, form a diagram in one orbit: for a fixed
raw joint ticket `u₀`, some frame change carries the coordinates of every raw joint ticket to
those of `u₀`. Move the point of `u₀` in `T` along an étale path of `W` into the fibre of the
given ticket. Its coordinates do not change (`RoomPoints.coordAt_trSol`), and in that fibre one
frame change relates the two. -/
theorem JointDiagram.oneOrbit_ofIncidences {Js : a.JointSpread F levels e₀ he₀} {Λ : Type}
    [Fintype Λ] (inc : Λ → SpreadIncidence Js) (ho : Js.FibreOrbit inc)
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    (JointDiagram.ofIncidences a F levels e₀ he₀ fun α => (inc α).inc).OneOrbit
      fun α => (inc α).inc.read u₀ := by
  intro u
  obtain ⟨γ⟩ := EtSite.path_nonempty
    (ofRing ((u₀.comp Js.φ).comp (algebraMap Js.W Js.T)))
    (ofRing ((u.comp Js.φ).comp (algebraMap Js.W Js.T)))
  let t₁ := γ.trSol (RoomPoints.point (u₀.comp Js.φ))
  have hw : (u.comp Js.φ).comp (algebraMap Js.W Js.T) =
      (t₁.toRingHom : Js.T →+* qbar).comp (algebraMap Js.W Js.T) := by
    refine RingHom.ext fun r => ?_
    have h := t₁.commutes r
    have h' := RingHom.congr_fun (rv_ofRing ((u.comp Js.φ).comp (algebraMap Js.W Js.T))) r
    exact (h.trans h').symm
  obtain ⟨g, hg⟩ := ho _ _ hw
  refine ⟨g, fun α => ?_⟩
  change (inc α).inc.act g ((inc α).inc.read u) = (inc α).inc.read u₀
  rw [(inc α).read_eq u, hg α, (inc α).read_eq u₀]
  exact RoomPoints.coordAt_trSol (inc α).inc.invariant (inc α).θ (inc α).τ (inc α).θ_base γ
    (RoomPoints.point (u₀.comp Js.φ))

end SeedLines

end SectionConjecture.LogBound.TraceCharts
