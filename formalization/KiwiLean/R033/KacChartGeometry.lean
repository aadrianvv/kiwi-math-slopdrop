import KiwiLean.R033.HyperbolicGram
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! Geometry of the two direct and two reversed hyperbolic intervals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Real
def innerSet (T e:ℝ):Set ℝ:={x|∃t∈Icc 0 T,x=e*arg t}
def outerSet (T e:ℝ):Set ℝ:={x|∃t∈Icc 0 T,e*arg t≠0 ∧ x=(e*arg t)⁻¹}
def edgeSet (r : ℝ) : Set ℝ := { x : ℝ | |x - 1| ≤ r ∨ |x + 1| ≤ r }

def chartStop (r:ℝ):ℝ:=2*artanh ((1+r)⁻¹)
theorem chartStop_nonneg {r:ℝ} (hr:0<r):0≤chartStop r:=
  mul_nonneg (by norm_num) (artanh_nonneg (by positivity))

theorem chartStop_log {r:ℝ} (hr:0<r):chartStop r=log ((2+r)/r):=by
  have B:0<(1+r)⁻¹:=by positivity
  have C:(1+r)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).2 (by linarith)
  unfold chartStop
  rw [artanh_eq_half_log ⟨by linarith,C.le⟩]
  rw [←mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
  congr 1
  field_simp [hr.ne',show (1+r)≠0 by linarith,show 1-(1+r)⁻¹≠0 by linarith]
  ring

theorem represented_inner {r x:ℝ} (hr:0<r) (x0:0≤x) (xr:x≤(1+r)⁻¹):
    ∃t∈Icc 0 (chartStop r),arg t=x:=by
  have hu:(1+r)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).2 (by linarith)
  refine ⟨2*artanh x,⟨mul_nonneg (by norm_num) (artanh_nonneg x0),
    mul_le_mul_of_nonneg_left (artanh_le_artanh (by linarith) hu xr) (by norm_num)⟩,?_⟩
  unfold arg;rw [show 2*artanh x/2=artanh x by ring,tanh_artanh ⟨by linarith,lt_of_le_of_lt xr hu⟩]

theorem chart_cover {r:ℝ} (hr:0<r):
    innerSet (chartStop r) 1 ∪ innerSet (chartStop r) (-1) ∪
    outerSet (chartStop r) 1 ∪ outerSet (chartStop r) (-1) ∪ edgeSet r = univ := by
  ext x;simp only [mem_univ,iff_true,mem_union]
  let z:=|x|
  have Z:0≤z:=abs_nonneg _
  have sg:x=z ∨ x= -z:=by
    rcases le_total 0 x with h|h
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by dsimp [z];rw [abs_of_nonpos h,neg_neg])
  have Q:0<1+r:=by linarith
  by_cases a:z≤(1+r)⁻¹
  · obtain ⟨t,ht,eq⟩:=represented_inner hr Z a
    rcases sg with v|v
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨t,ht,by rw [one_mul,eq,v]⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t,ht,by rw [neg_one_mul,eq,v]⟩)))
  · by_cases b:1+r≤z
    · have h:0<z:=lt_of_lt_of_le Q b
      have j:z⁻¹≤(1+r)⁻¹:=inv_anti₀ Q b
      obtain ⟨t,ht,eq⟩:=represented_inner hr (inv_pos.mpr h).le j
      rcases sg with v|v
      · exact Or.inl (Or.inl (Or.inr ⟨t,ht,by simpa only [one_mul,eq] using (inv_ne_zero h.ne'),
          by rw [one_mul,eq,inv_inv,v]⟩))
      · exact Or.inl (Or.inr ⟨t,ht,by simpa only [neg_one_mul,eq,ne_eq,neg_eq_zero] using (inv_ne_zero h.ne'),
          by rw [neg_one_mul,eq,inv_neg,inv_inv,v]⟩)
    · have L:1-r≤(1+r)⁻¹:=by
        rw [←one_div,le_div_iff₀ Q];nlinarith [sq_nonneg r]
      have h:|z-1|≤r:=abs_le.mpr ⟨by linarith [lt_of_not_ge a],by linarith [lt_of_not_ge b]⟩
      rcases sg with v|v
      · exact Or.inr (Or.inl (by rw [v];exact h))
      · right;right;rw [v,show -z+1=-(z-1) by ring,abs_neg];exact h


#print axioms chart_cover
end KiwiLean.R033
