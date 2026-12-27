import SectionConjecture.LogBound.PlaneAnchor.AdaptedLoops

/-!
# The adapted paths on the central fibre

Keep the original angles and the actual reference arcs. Each path is
mapped by the pinch, including its basing paths. The joining return
still traverses the tree crossing in reverse.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open scoped unitInterval

variable {G B X Y O OC OJ : Type} [TopologicalSpace (Option G)] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y}

/-- Retain the reference arc and change its endpoint equations by the pinch. -/
def Leg.onCone {U : Type} [TopologicalSpace U] {ι : C(U, O)}
    {e d : Option G} {r s : I × Circle}
    (l : Leg near ι (collar neck e r) (collar neck d s))
    (P : Pinch old near cone neck node t) :
    Leg old ι (collar cone e r) (collar cone d s) where
  arc := l.arc
  start := (P.outside (ι (l.arc 0))).symm.trans
    ((congrArg P.f l.start).trans (P.inside (e, r)))
  stop := (P.outside (ι (l.arc 1))).symm.trans
    ((congrArg P.f l.stop).trans (P.inside (d, s)))

variable {i : G} {u v a b : Circle}

/-- Joining and self-node returns keep precisely their original legs. -/
def ReturnLegs.onCone (D : ReturnLegs near neck c j join i u v a b)
    (P : Pinch old near cone neck node t) : ReturnLegs old cone c j join i u v a b :=
  match D with
  | .self h l => .self h (l.onCone P)
  | .joining h l k => .joining h (l.onCone P) (k.onCone P)

private theorem image_trans {f : C(Y, X)} {a b d : Y} {a' b' d' : X}
    {p : Path a b} {q : Path b d} {p' : Path a' b'} {q' : Path b' d'}
    (hp : ∀ r, f (p r) = p' r) (hq : ∀ r, f (q r) = q' r) :
    ∀ r, f (p.trans q r) = p'.trans q' r := by
  intro r
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- Both crossings pass through the specified cone. The return on a
joining edge uses the reverse of the second crossing. -/
theorem ReturnLegs.image_graph (D : ReturnLegs near neck c j join i u v a b)
    (P : Pinch old near cone neck node t)
    (p : Path ((0 : I), u) ((1 : I), v)) (r : Path ((0 : I), a) ((1 : I), b)) :
    ∀ s, P.f (D.graph p r s) = (D.onCone P).graph p r s := by
  unfold ReturnLegs.graph
  refine image_trans (f := P.f) ?_ ?_
  · exact fun s => P.inside (some i, p s)
  cases D with
  | self _ l => exact fun s => P.outside (c (l.arc s))
  | joining _ l k =>
    simp only [ReturnLegs.onCone, ReturnLegs.back]
    refine image_trans (f := P.f) (image_trans (f := P.f) ?_ ?_) ?_
    · exact fun s => P.outside (c (l.arc s))
    · exact fun s => P.inside (none, r (unitInterval.symm s))
    · exact fun s => P.outside (j (k.arc s))

private theorem image_based (f : C(Y, X)) {y : Y} {z : X}
    (p : Path x y) (p' : Path (f x) z) (q : Path y y) (q' : Path z z)
    (hp : ∀ r, f (p r) = p' r) (hq : ∀ r, f (q r) = q' r) :
    ((p.trans q).trans p.symm).map f.continuous = (p'.trans q').trans p'.symm := by
  apply Path.ext
  apply funext
  change ∀ r, f ((p.trans q).trans p.symm r) = (p'.trans q').trans p'.symm r
  refine image_trans (f := f) (image_trans (f := f) hp hq) ?_
  exact fun r => hp (unitInterval.symm r)

namespace Loops

variable (L : Loops B near neck t c j join x) (P : Pinch old near cone neck node t)

/-- Central representatives using the same exterior arcs, cone crossings
and images of the original basing paths. -/
def pushed : Loops B old cone t c j join (P.f x) where
  d := L.d
  y := L.y
  arc := L.arc
  z := L.z
  legs i := (L.legs i).onCone P
  aw i := ((L.aw i).map P.f.continuous).cast rfl (P.inside (some i, t, L.d (some i))).symm
  ac b := ((L.ac b).map P.f.continuous).cast rfl (P.outside (c (L.y b))).symm
  ag i := ((L.ag i).map P.f.continuous).cast rfl (P.inside (some i, 0, L.z (some i) 0)).symm

/-- Equality of the paths themselves, before passing to any coefficients. -/
theorem map_based (i : G ⊕ B ⊕ G) :
    (L.based i).map P.f.continuous = (L.pushed P).based i := by
  rcases i with i | (b | i)
  · exact image_based P.f (L.aw i) ((L.pushed P).aw i)
      (L.waist (some i)) ((L.pushed P).waist (some i))
      (fun _ => rfl) (fun r => P.inside (some i, t, positiveTurn (L.d (some i)) r))
  · exact image_based P.f (L.ac b) ((L.pushed P).ac b)
      (L.component b) ((L.pushed P).component b)
      (fun _ => rfl) (fun r => P.outside (c (L.arc b r)))
  · exact image_based P.f (L.ag i) ((L.pushed P).ag i)
      (L.graph i) ((L.pushed P).graph i)
      (fun _ => rfl) ((L.legs i).image_graph P (crossing (L.z (some i))) (crossing (L.z none)))

end Loops
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
