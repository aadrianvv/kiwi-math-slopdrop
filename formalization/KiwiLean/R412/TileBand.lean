import KiwiLean.R412.PlacedTiles

/-!
# R412: actual sample coordinates inside a measured tile

A vertex in the extended graph ball of an original seam is
an original sample. Its original position is strictly between
the two cuts adjacent to that seam (or a cut and an old end).
The new physical coordinate and the original coordinate
therefore compare with the seam in the same order.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram.Posts

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}
  {S : Finset E} {J : ℝ} {R : H.Readout O p F D}
  {h i : ℕ} {T : Host Z E} {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  {M : ∀ l : Long S, R.Marks l.val J}
  {W : Owners M B}
  {L : H.Fold O.length S h T (fun x => z (.inl x))}
  {hj : 10*((h:ℝ)+1)*D ≤ J}

namespace Placed

variable (P : Placed W L hj)

def localTime (l : Long S) (k : Fin 3) (x : X) :=
  R.pos x/((h:ℝ)+1) - (cuts M L hj).low (.inr (l,k))

theorem time_iff (l : Long S) (k : Fin 3) (x : X) :
    seamTime M L hj l k < localTime (M := M) (L := L) (hj := hj) l k x ↔
      R.pos ((M l).mark (throat k)) < R.pos x := by
  rw [localTime,seamTime,sub_lt_sub_iff_right,div_lt_div_iff_of_pos_right (by positivity)]

theorem in_tile (l : Long S) (k : Fin 3) (x : X)
    (hx : gd G ((M l).mark (throat k)) x ≤ 500*J) :
    localTime (M := M) (L := L) (hj := hj) l k x ∈
      Set.Ioo 0 (P.target.length (.inr (l,k))) := by
  have he := (M l).open_ball _ hx
  have hr' := R.distant_neighbor ((M l).remote _) hx
  have hu : R.Remote l.val x (2*D) :=
    fun u hu => lt_of_le_of_lt (by linarith [(M l).large,R.positive]) (hr' _ hu)
  have hpos := R.onEdge x
  have hi := R.image x
  rw [he] at hpos hi
  have hv := (R.lock hpos hu (by rw [hi,dist_self]; norm_num)).2.1
  obtain ⟨hl,hr⟩ := (M l).between _ hx
  rw [P.length]
  let C := cuts M L hj
  change _ ∈ Set.Ioo 0 (C.high (.inr (l,k))-C.low (.inr (l,k)))
  rw [Set.mem_Ioo,localTime,sub_pos,sub_lt_sub_iff_right]
  have hw : 0 < (h:ℝ)+1 := by positivity
  fin_cases k
  · exact ⟨div_pos hv.1 hw,div_lt_div_of_pos_right (hr 1 (by decide)) hw⟩
  · exact ⟨div_lt_div_of_pos_right (hl 1 (by decide)) hw,div_lt_div_of_pos_right (hr 3 (by decide)) hw⟩
  refine ⟨div_lt_div_of_pos_right (hl 3 (by decide)) hw,?_⟩
  change _ < T.length l.val
  rw [L.retained l.property]
  exact div_lt_div_of_pos_right hv.2 hw

theorem at_local (l : Long S) (k : Fin 3) (x : X)
    (hx : gd G ((M l).mark (throat k)) x ≤ 500*J) :
    W.embedding.send (.inl x) =
      P.target.atPos (.inr (l,k)) (localTime (M := M) (L := L) (hj := hj) l k x) := by
  have he := (M l).open_ball _ hx
  have hpos := R.onEdge x
  have hi := R.image x
  rw [he] at hpos hi
  rw [P.pos]
  change B.send (F.send x) = T.atPos l.val ((cuts M L hj).low (.inr (l,k)) + (_ - _))
  rw [add_comm,sub_add_cancel,hi]
  exact B.direct R.target l.property hpos

theorem raw_stamp (l : Long S) (k : Fin 3) (x : X)
    (hx : gd G ((M l).mark (throat k)) x ≤ 500*J) :
    (H.shades S).table M (.inl x) = P.stamps.stamp (W.embedding.send (.inl x)) := by
  rw [P.at_local l k x hx,P.stamps.stamp_at (Set.Ioo_subset_Icc_self (P.in_tile l k x hx)),
    P.stamp_side]
  change (H.shades S).raw M x = _
  obtain ⟨hl,hr⟩ := (M l).between _ hx
  rw [Shades.raw,(M l).open_ball _ hx,(H.shades S).side M l k (R.pos x) hl hr]
  simp only [time_iff]

end Placed
end Diagram.Posts
end KiwiLean.R412.Routing
