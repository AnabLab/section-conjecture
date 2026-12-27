import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell

/-!
# Changing a thermal price schedule off an ultrafilter

Representatives and their size bounds only use the underlying pace.
Eventual equality of prices preserves the trimmed volume of every
representative, including every merge. This gives a map on lattices
that preserves calls and hence the metric on cells.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel
open Presentation ShiftedLattice

variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y : Frame ι}

/-- Keep the temperature, pace and side, and replace the thermal prices. -/
abbrev modify (W : Env ι) (p' : ∀ i, ThermalPrice.Thermal (W.t i)) : Env ι :=
  { W with price := p' }

/-- The same finite presentations with their original size and radius bounds. -/
def rep (p' : ∀ i, ThermalPrice.Thermal (W.t i)) (r : Rep W d X) :
    Rep (modify W p') d X := ⟨r.pp, r.size, r.rad⟩

variable {p' : ∀ i, ThermalPrice.Thermal (W.t i)} (he : ∀ᶠ i in W.U, W.price i = p' i)

include he in
theorem rep_vol (r : Rep W d X) : (rep p' r).vol = r.vol := by
  apply trim_congr
  filter_upwards [he] with i hi
  change (r.pp i).total ⟨W.t i, p' i, W.side i⟩ / d i =
    (r.pp i).total ⟨W.t i, W.price i, W.side i⟩ / d i
  rw [hi]

include he in
theorem rep_arrow (r : Rep W d X) (s : Rep W d Y) (M : Mats Y X) :
    (rep p' r).Arrow (rep p' s) M ↔ r.Arrow s M := by
  change (rep p' (r.merge s M)).vol = (rep p' s).vol ↔ _
  rw [rep_vol he, rep_vol he]
  rfl

/-- Descent through localization using equality of merged volumes. -/
def lat : Lat W d X → Lat (modify W p') d X :=
  Quot.lift (fun r : Rep W d X => (rep p' r).lat) fun r s h =>
    Quot.sound ⟨(rep_arrow he r s 1).mpr h.1, (rep_arrow he s r 1).mpr h.2⟩

theorem lat_rep (r : Rep W d X) : lat he r.lat = (rep p' r).lat := rfl

theorem lat_origin (R : Reg ι) : lat he (origin W R) = origin (modify W p') R := rfl

theorem lat_small {x : Lat W d X} (h : x.Small) : (lat he x).Small := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨rep p' r, hr, rfl⟩

variable [Sound]

theorem lat_arrow (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    (lat he x).Arrow (lat he y) M ↔ x.Arrow y M := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [lat_rep, lat_rep, Rep.lat_arrow, Rep.lat_arrow, rep_arrow he]

theorem lat_le (x y : Lat W d X) : lat he x ≤ lat he y ↔ x ≤ y := lat_arrow he x y 1

theorem lat_push (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    lat he (x.push Y M hm) = (lat he x).push Y M hm := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [← Rep.push_lat, lat_rep, lat_rep, ← Rep.push_lat]
  rfl

theorem lat_rescale (x : Lat W d X) (s : W.Fits d e) :
    lat he (x.rescale s) = (lat he x).rescale s := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [← Rep.rescale_lat, lat_rep, lat_rep, ← Rep.rescale_lat]
  rfl

theorem lat_shift (x : Lat W d X) (s : ℝ) :
    lat he (shift x s) = shift (lat he x) s := by
  rw [Lat.shift_eq, Lat.shift_eq, lat_push]

theorem lat_sup (x y : Lat W d X) : lat he (x ⊔ y) = lat he x ⊔ lat he y := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [← Lat.merge_one, ← Rep.merge_lat, lat_rep, lat_rep, lat_rep,
    ← Lat.merge_one, ← Rep.merge_lat]
  rfl

theorem lat_vol (x : Lat W d X) : vol (lat he x) = vol x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [lat_rep, Rep.vol_lat, Rep.vol_lat, rep_vol he]

theorem lat_call (x y : Lat W d X) (s : ℝ) : call (lat he x) (lat he y) s = call x y s := by
  rw [call, call, gap, gap, ← lat_shift, ← lat_sup, lat_vol, lat_vol]

theorem lat_thin {x y : Lat W d X} (h : Thin x y) : Thin (lat he x) (lat he y) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [lat_call]
  exact h s hs

theorem lat_same {x y : Lat W d X} (h : Same x y) : Same (lat he x) (lat he y) :=
  ⟨lat_thin he h.1, lat_thin he h.2⟩

variable {R : ThermalReg W.thermalScale}

/-- Carry the original small witness and the origin component to the new prices. -/
def cell (x : Cell W R) : Cell (modify W p') R :=
  ⟨⟨lat he x.val, by
    rw [← lat_origin he R]
    exact lat_same he x.same⟩, lat_small he x.small⟩

theorem cell_val (x : Cell W R) : (cell he x).val = lat he x.val := rfl

theorem cell_origin (R : ThermalReg W.thermalScale) :
    cell he (cellO W R) = cellO (modify W p') R := Cell.ext (lat_origin he R)

theorem cell_le (x y : Cell W R) : cell he x ≤ cell he y ↔ x ≤ y := lat_le he x.val y.val

theorem cell_shift (x : Cell W R) (s : ℝ) : cell he (shift x s) = shift (cell he x) s :=
  Cell.ext (lat_shift he x.val s)

theorem cell_vol (x : Cell W R) : vol (cell he x) = vol x := by
  apply (liftH_inj (H := RealGerm W.U)).mp
  exact (cell he x).liftH_vol.trans ((lat_vol he x.val).trans x.liftH_vol.symm)

theorem cell_call (x y : Cell W R) (s : ℝ) :
    call (cell he x) (cell he y) s = call x y s := by
  apply (liftH_inj (H := RealGerm W.U)).mp
  exact ((cell he x).liftH_call (cell he y) s).trans
    ((lat_call he x.val y.val s).trans (x.liftH_call y s).symm)

theorem cell_dist (x y : Cell W R) : dist (cell he x) (cell he y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq]
  simp only [cell_call]

theorem cell_isometry (R : ThermalReg W.thermalScale) :
    Isometry (cell he (R := R)) := isometry_iff_dist_eq.mpr (cell_dist he)

/-- Reinstating the old prices on the same representatives inverts the isometry. -/
def equiv (R : ThermalReg W.thermalScale) : Cell W R ≃ᵢ Cell (modify W p') R where
  toFun := cell he
  invFun := cell (W := modify W p') (p' := W.price) (he.mono fun _ => Eq.symm)
  left_inv x := by
    apply Cell.ext
    rw [cell_val, cell_val]
    obtain ⟨r, hr⟩ := x.val.exists_rep
    rw [← hr]
    rfl
  right_inv x := by
    apply Cell.ext
    rw [cell_val, cell_val]
    obtain ⟨r, hr⟩ := x.val.exists_rep
    rw [← hr]
    rfl
  isometry_toFun := cell_isometry he R

end

end SectionConjecture.LogBound.PriceChange
