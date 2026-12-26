import KiwiLean.R007.PositionTentWeights
/-! Global finite linear combination from a single compactly supported nodal
record. At every physical point, all but two actual position triples vanish. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real

def nodalTent (h x:ℝ) (s:Finset ℤ) (f:ℤ→ℝ):ℝ:=
  ∑ i ∈ s,(cellWeight h (x-(i:ℝ)*h)/cellWeight h 0)*f i

theorem nodal_bracket {h r:ℝ} (hh:0<h) (hr:0≤r) (rh:r≤h)
    (k:ℤ) (s:Finset ℤ) (f:ℤ→ℝ) (hs:∀j∉s,f j=0):
    nodalTent h ((k:ℝ)*h+r) s f =
      cellWeight h r/cellWeight h 0*f k+cellWeight h (r-h)/cellWeight h 0*f (k+1) := by
  let z:=fun j:ℤ=>cellWeight h ((k:ℝ)*h+r-(j:ℝ)*h)/cellWeight h 0*f j
  let B:Finset ℤ:={k,k+1}
  have away(j:ℤ) (hj:j∉B):z j=0:=by
    have ne:j≠k ∧ j≠k+1:=by simpa only [B,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
    have dist:h≤|(k:ℝ)*h+r-(j:ℝ)*h|:=by
      rcases lt_or_gt_of_ne ne.1 with hlow|hhigh
      · have ll:j+1≤k:=by omega
        have L:(j:ℝ)+1≤(k:ℝ):=by exact_mod_cast ll
        have H:=mul_le_mul_of_nonneg_right L hh.le
        exact (by linarith :h≤(k:ℝ)*h+r-(j:ℝ)*h).trans (le_abs_self _)
      · have ll:k+2≤j:=by omega
        have L:(k:ℝ)+2≤(j:ℝ):=by exact_mod_cast ll
        have H:=mul_le_mul_of_nonneg_right L hh.le
        exact (by linarith :h≤-((k:ℝ)*h+r-(j:ℝ)*h)).trans (by simpa only [abs_neg] using le_abs_self (-((k:ℝ)*h+r-(j:ℝ)*h)))
    change cellWeight h _/_*_ =0
    rw [cell_weight_support dist,zero_div,zero_mul]
  have subA:s⊆s∪B:=Finset.subset_union_left
  have subB:B⊆s∪B:=Finset.subset_union_right
  have e1:(∑i∈s,z i)=∑i∈s∪B,z i:=Finset.sum_subset subA (by
    intro i _ no;simp only [z,hs i no,mul_zero])
  have e2:(∑i∈B,z i)=∑i∈s∪B,z i:=Finset.sum_subset subB (by intro i _ no;exact away i no)
  change (∑i∈s,z i)=_
  rw [e1,←e2]
  have hkk:k≠k+1:=by omega
  have nm:k∉({k+1}:Finset ℤ):=by simpa only [Finset.mem_singleton] using hkk
  change (∑i∈insert k ({k+1}:Finset ℤ),z i)=_
  rw [Finset.sum_insert nm,Finset.sum_singleton]
  dsimp only [z]
  rw [Int.cast_add,Int.cast_one,show (k:ℝ)*h+r-(k:ℝ)*h=r by ring,
    show (k:ℝ)*h+r-((k:ℝ)+1)*h=r-h by ring]

/-- Every finite nodal interpolant of compact sampled data enjoys the
deterministic uniform-modulus error, on the whole line without boundary terms. -/
theorem nodal_uniform_error {h ω M:ℝ} (hh:0<h) (hω:0≤ω)
    (f:ℝ→ℝ) (s:Finset ℤ) (hs:∀j∉s,f ((j:ℝ)*h)=0)
    (osc:∀u v,|u-v|≤h→|f u-f v|≤ω) (sup:∀x,|f x|≤M) (x:ℝ):
    |nodalTent h x s (fun j=>f ((j:ℝ)*h))-f x|≤ω+(1-1/cosh (h/4))*M:=by
  let k:ℤ:=⌊x/h⌋
  let r:=x-(k:ℝ)*h
  have kl:(k:ℝ)≤x/h:=Int.floor_le _
  have kr:x/h<(k:ℝ)+1:=Int.lt_floor_add_one _
  have l:0≤r:=sub_nonneg.mpr ((le_div_iff₀ hh).1 kl)
  have q:r≤h:=by
    have e: x<((k:ℝ)+1)*h:=(div_lt_iff₀ hh).1 kr
    dsimp [r];linarith
  have E:(k:ℝ)*h+r=x:=by dsimp [r];ring
  have br:=nodal_bracket hh l q k s (fun j=>f ((j:ℝ)*h)) hs
  rw [E] at br
  rw [br]
  apply adjacent_cell_interpolates hh l q hω
  · apply osc
    rw [show (k:ℝ)*h-x= -r by dsimp [r];ring,abs_neg,abs_of_nonneg l];exact q
  · apply osc
    rw [Int.cast_add,Int.cast_one,show ((k:ℝ)+1)*h-x=h-r by dsimp [r];ring,abs_of_nonneg (sub_nonneg.mpr q)]
    linarith
  · exact sup x
#print axioms nodal_bracket
#print axioms nodal_uniform_error
end KiwiLean.R007.Gaussian
