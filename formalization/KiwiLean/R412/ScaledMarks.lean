import KiwiLean.R412.SampledMarks
import KiwiLean.R412.ShortReduction

/-!
# R412: the marker positions survive the short-edge fold

The left point, five marks and right point are all separated
along this edge by more than ten units, after scaling. This
is a statement about arclength, not ambient distance: two
endpoints might themselves be identified by the original graph.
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

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {h i : ℕ} {S : Finset E} {T : Host Z E} {p' : V → Z}

theorem Bent.direct (B : H.Bent O S h T p') (A : H.Intrinsic O p) (he : e ∉ S)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (O.length e)) :
    B.send (O.atPos e s) = T.atPos e (s/((h:ℝ)+1)) := by
  obtain ⟨j,hj,_,hu⟩ := (B.clock e).sample A hs
  obtain ⟨hj',ht⟩ := (B.clock e).direct (s := s) A he hj
  rw [B.agree _ _ hs,hu,ht,hj']

namespace Readout.Marks

variable {R : H.Readout O p F D} {J : ℝ} (M : R.Marks e J)

theorem at_mark (k : Fin 5) : F.send (M.mark k) = O.atPos e (R.pos (M.mark k)) := by
  rw [R.image,M.onEdge]

theorem image (B : H.Bent O S h T p') (he : e ∉ S) (k : Fin 5) :
    (B.push F).send (M.mark k) = T.atPos e (R.pos (M.mark k)/((h:ℝ)+1)) := by
  change B.send (F.send _) = _
  rw [M.at_mark]
  exact B.direct R.target he ⟨(M.inside k).1.le,(M.inside k).2.le⟩

private theorem scale {d : ℝ} (hd : 1000*J < D*(2+d))
    (hj : 10*((h:ℝ)+1)*D ≤ J) (hp : 0 < D) : 10 < d/((h:ℝ)+1) := by
  rw [lt_div_iff₀ (by positivity : 0 < (h:ℝ)+1)]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith [show 0 ≤ (h:ℝ)*D by positivity]

variable (hj : 10*((h:ℝ)+1)*D ≤ J)
include hj

theorem left (k : Fin 5) : 10 < R.pos (M.mark k)/((h:ℝ)+1) := by
  have ht := R.near (H.src e)
  rw [← R.target.start e] at ht
  have hm := M.at_mark k
  have hh : dist (F.send (M.mark k)) (O.atPos e (R.pos (M.mark k))) ≤ 1 :=
    by rw [hm,dist_self]; norm_num
  have hl := R.spread ht hh (M.inside k).1.le
  rw [sub_zero] at hl
  exact scale ((M.remote k _ (.inl rfl)).trans_le hl) hj R.positive

theorem right (L : H.Fold O.length S h T p') (he : e ∉ S) (k : Fin 5) :
    R.pos (M.mark k)/((h:ℝ)+1) + 10 < T.length e := by
  have ht := R.near (H.dst e)
  rw [← R.target.finish e] at ht
  have hm : dist (F.send (M.mark k)) (O.atPos e (R.pos (M.mark k))) ≤ 1 :=
    by rw [M.at_mark,dist_self]; norm_num
  have hl := R.spread hm ht (M.inside k).2.le
  rw [gd_sym,add_sub_assoc] at hl
  have hu := scale ((M.remote k _ (.inr rfl)).trans_le hl) hj R.positive
  rw [sub_div] at hu
  rw [L.retained he]
  linarith

theorem spacing (j k : Fin 5) (hjk : j < k) :
    R.pos (M.mark j)/((h:ℝ)+1) + 10 < R.pos (M.mark k)/((h:ℝ)+1) := by
  have hm (l : Fin 5) : dist (F.send (M.mark l)) (O.atPos e (R.pos (M.mark l))) ≤ 1 :=
    by rw [M.at_mark,dist_self]; norm_num
  have hl := R.spread (hm j) (hm k) (M.mono hjk).le
  rw [add_sub_assoc] at hl
  have hu := scale ((M.apart j k hjk).trans_le hl) hj R.positive
  rw [sub_div] at hu
  linarith

end Readout.Marks

namespace Prepared
open Spread

variable [Fintype E] {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  (U : H.Prepared O F D h i S T z B) (R : H.Readout O p F D)

omit [Fintype E] in
include R in
theorem large (hh : 2 ≤ h) :
    10*((h:ℝ)+1)*D ≤ marker h (radix h^i*D) := by
  have hm : D ≤ radix h^i*D := le_mul_of_one_le_left R.positive.le (one_le_pow₀ (radix_one h))
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans (marker_min hh (R.positive.le.trans hm))

include U in
theorem marks (hh : 2 ≤ h) (he : e ∉ S) : Nonempty (R.Marks e (marker h (radix h^i*D))) := by
  have h₀ := large (i := i) R hh
  exact R.marks (by linarith [show 0 ≤ (h:ℝ)*D from mul_nonneg (by positivity) R.positive.le])
    (U.long e he).2

end Prepared
end Diagram
end KiwiLean.R412.Routing
