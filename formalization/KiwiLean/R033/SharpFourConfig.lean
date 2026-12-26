import KiwiLean.R033.TwoOrientationsPrice
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
theorem blockProfile_positive (s t:ℝ):0<blockProfile s t:=by unfold blockProfile;split <;>exact exp_pos _
theorem blockProfile_continuous (s:ℝ):Continuous (blockProfile s):=by
  have E:blockProfile s=fun t=>exp (min (-(t-s)/2) (-2*(s-t))):=by
    funext t;unfold blockProfile
    split_ifs with h
    · rw [min_eq_left (by linarith only [h]:-(t-s)/2≤ -2*(s-t))]
    · rw [min_eq_right (by linarith only [le_of_not_ge h]:-2*(s-t)≤ -(t-s)/2)]
  rw [E];fun_prop
def sharpAdded {ι:Type*}(V:Finset ι)(d:ι→ℝ)(c:ι→Fin 4→ℝ)(i:Fin 4)(t:ℝ):ℝ:=
  ∑j∈V,d j*blockProfile (c j i) t

theorem sharp_four_config (L:PathLaw stationary):∃β:ℝ,0≤β ∧ HasRate L.samples L.μ β ∧
  ∀ ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:Fin 4→PathLaw (windowKernel a b))
    (S:Fin 4→Set ℝ), (∀i,(S i).Nonempty)→(∀i,∀x∈S i,a≤exp x ∧ exp x≤b)→
    ∀{ι:Type}(V:Finset ι)(D:ι→ℝ)(c:ι→Fin 4→ℝ)(flip:ι→Bool),(∀j,0≤D j)→
    (∀j i,physicalTerminal (flip j) i=true→∀x∈S i,x≤c j i)→
    ∀(k:Fin 4→ℝ→ℝ),(∀i,Continuous (k i))→(∀i,∀t∈S i,0≤k i t)→
    (Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S (fun i t=>k i t+sharpAdded V D c i t))≤
      (∏j∈V,C*(1+D j)^(6*(β+ε)))*(Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S k):=by
  classical
  obtain ⟨β,hβ,rate,J⟩:=two_orientations_price L
  refine ⟨β,hβ,rate,?_⟩
  intro ε he
  obtain ⟨C,c0,F⟩:=J ε he
  refine ⟨C,c0,?_⟩
  intro a b ha hab Q S ne bands ι V D c flip d0 term
  have H:=F ha hab Q S ne bands
  induction V using Finset.induction_on with
  | empty=>intro k _ _;simp [sharpAdded]
  | @insert j V nj ih=>
    intro k ck hk
    let g:=fun i t=>k i t+sharpAdded V D c i t
    have cg(i):Continuous (g i):=(ck i).add (continuous_finsetSum _ (fun h _=>continuous_const.mul (blockProfile_continuous (c h i))))
    have pg(i)(t:ℝ)(h:t∈S i):0≤g i t:=add_nonneg (hk i t h) (Finset.sum_nonneg (fun h _=>mul_nonneg (d0 h) (blockProfile_positive _ _).le))
    have E:(fun i t=>k i t+sharpAdded (insert j V) D c i t)=(fun i t=>g i t+D j*blockProfile (c j i) t):=by
      funext i t;simp only [sharpAdded,sum_insert nj,g];ring
    rw [E,prod_insert nj]
    have pos:0≤C*(1+D j)^(6*(β+ε)):=mul_nonneg (c0.le) (rpow_nonneg (by linarith only [d0 j]) _)
    exact (H (D j) (c j) (flip j) (d0 j) (term j) g cg pg).trans ((mul_le_mul_of_nonneg_left (ih k ck hk) pos).trans_eq (mul_assoc ..).symm)
#print axioms sharp_four_config
end KiwiLean.R033
