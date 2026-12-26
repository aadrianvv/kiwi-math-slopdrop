import KiwiLean.R007.ExactPinnedMeshPrice
/-! All real terminal profile tests are exactly piecewise linear
between consecutive integer cuts. Thus replacing continuum loads by
the true floor cuts loses at most the single integer mesh budget,
also on the joint two-integer fiber. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal

def realCut {w:ℕ}(L:ℕ)(x:ℝ)(v:Fin w→ℝ):ℝ:=∑i,min x (↑(L+i.val+1:ℕ):ℝ)*v i

theorem affine_cell {w:ℕ}(L k:ℕ)(x:ℝ)(hk:(k:ℝ)≤x)(he:x≤(k:ℝ)+1)(v:Fin w→ℝ):
    realCut L x v=cutRead L k v+(x-(k:ℝ))*slopeRead L k v:=by
  unfold realCut cutRead slopeRead
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  by_cases A:k<L+i.val+1
  · rw [ite_eq_left A,min_eq_left A.le]
    have r:((k:ℝ)+1)≤((L+i.val+1:ℕ):ℝ):=by exact_mod_cast A
    rw [min_eq_left (he.trans r)];ring
  · have a:L+i.val+1≤k:=le_of_not_gt A
    rw [ite_eq_right A,min_eq_right a,min_eq_right ((show ((L+i.val+1:ℕ):ℝ)≤k by exact_mod_cast a).trans hk)]
    ring

theorem one_cell_error {w:ℕ}(L k:ℕ)(x:ℝ)(hk:(k:ℝ)≤x)(he:x≤(k:ℝ)+1)(v:Fin w→ℝ):
    |realCut L x v-cutRead L k v|≤|cutRead L (k+1) v-cutRead L k v|:=by
  rw [affine_cell L k x hk he,add_sub_cancel_left,abs_mul,abs_of_nonneg (sub_nonneg.mpr hk),
      cut_read_prefix,cut_read_prefix,sum_range_succ,add_sub_cancel_left]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only[he])

def realFloorBad {Ω:Type*}{w:ℕ}(v:Ω→Fin w→ℝ)(L J:ℕ)(e:ℝ):Set Ω:=
  {z|∃ (k:ℕ)(x:ℝ),k<J ∧ k≤x ∧ x≤(k:ℝ)+1 ∧ e≤|realCut L x (v z)-cutRead L k (v z)|}

theorem floor_bad_subset {Ω:Type*}{w:ℕ}(v:Ω→Fin w→ℝ)(L J:ℕ)(e:ℝ):
    realFloorBad v L J e⊆meshBad v L J 1 e:=by
  rintro z ⟨k,x,h,hx,hx',bad⟩
  exact ⟨k,k+1,by omega,by omega,by omega,bad.trans (one_cell_error L k x hx hx' (v z))⟩

theorem fractional_grid_two_pins {M a B ε:ℝ}(mp:0<M)(ap:0<a)(ep:0<ε)(C D:ℝ)
    (L N K w v n J:ℕ)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (time:(J:ℝ)≤B*M)(width:((2*N+w:ℕ):ℝ)≤B*M)(x y:ArrayPair L)
    (E:Set (ArrayPair (2*N+w)×ArrayPair (2*K+v))):
    let q:=boltzTilt M mp
    let bad:=realFloorBad (@genuineWing (2*N+w) q L) L J (ε*(M*sqrt M))
    ((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v)))
      {z|z.1.1∈bad ∧ z.1∈lateFiber n x ∧ z.2∈lateFiber n y ∧ z∈E}
      ≤(atomFee C N*atomFee D K)*ENNReal.ofReal ((1/M)*B^2/((1-exp (-a))^2*ε^2)):=by
  intro q bad
  have H:=actual_mesh_two_areas (η:=1/M) mp ap ep C D L N K w v n J 1 Np Kp cut eN eK
    (by simp [mp.ne']) time width x y E
  refine le_trans (measure_mono ?_) H
  rintro z ⟨fail,rest⟩
  exact ⟨floor_bad_subset _ _ _ _ fail,rest⟩

#print axioms fractional_grid_two_pins
end KiwiLean.R007.BlockFourier.MacroBridge
