import KiwiLean.R404.RingAngularPitch
/-! Width, buffer, reserve and chart-cut estimates for each row follow from
a single macroscopic budget. The row can have arbitrarily many packets. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Real
theorem patch_numerics {a b u w c h θ:ℝ}
    (cp:1≤c)(wp:0<w)(hp:0<h)(hw:h≤w)(mark:θ∈Icc a (a+w))
    (thin:20*((c+1)*w)≤min (min (1/100) u) (min b (min a (2*π-a)))):
    c*(2*h)≤1/100 ∧ 10*(c*h)≤θ ∧ θ≤2*π-10*(c*h) ∧
    4*(c*h)+w<b ∧ w+10*(c*h)+w≤u:=by
  obtain ⟨⟨t1,tu⟩,tb,ta,tz⟩:=by simpa only [le_min_iff] using thin
  have large:0≤c:=by linarith only [cp]
  have hwc:=mul_le_mul_of_nonneg_left hw large
  have cw:0≤c*w:=mul_nonneg large wp.le
  have ch:0≤c*h:=mul_nonneg large hp.le
  constructor
  · nlinarith only [t1,hwc,cw,wp]
  constructor
  · nlinarith only [ta,mark.1,hwc,cw,wp]
  constructor
  · nlinarith only [tz,mark.2,hwc,cw,wp]
  constructor
  · nlinarith only [tb,hwc,cw,wp]
  nlinarith only [tu,hwc,cw,wp]
theorem positive_patch {a b u c:ℝ}(p:0<a)(up:a<2*π)(bp:0<b)(u0:0<u)(cp:1≤c):
    ∃w:ℝ,0<w ∧ 20*((c+1)*w)≤min (min (1/100) u) (min b (min a (2*π-a))):=by
  let m:=min (min (1/100:ℝ) u) (min b (min a (2*π-a)))
  have mp:0<m:=lt_min (lt_min (by norm_num) u0) (lt_min bp (lt_min p (sub_pos.mpr up)))
  have large:0<c+1:=by linarith only [cp]
  refine ⟨m/(20*(c+1)),div_pos mp (mul_pos (by norm_num) large),?_⟩
  have eq:20*((c+1)*(m/(20*(c+1))))=m:=by field_simp
  exact eq.le
#print axioms patch_numerics
#print axioms positive_patch
end KiwiLean.R404.RingTransfer
