import KiwiLean.R007.ExactWeakBridgeCore
/-! A bounded standardized *signed* target is automatically feasible
for all large genuine macroscopic geometric reserves. Thus the
zero-on-negative-lattice convention is not an implicit regularity
hypothesis in the joint bridge. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set Finset
open scoped Topology

def signedPosition (s:ReserveSequence)(j r:ℕ):ℝ:=
  (chargeMean (s.b j) (s.p j)-((s.target j:ℝ)-(r:ℝ)))/s.sd j

theorem reserve_signal_diverges (s:ReserveSequence):
    (∀j,0<s.sd j) ∧ Tendsto (fun j=>chargeMean (s.b j) (s.p j)/s.sd j) atTop atTop:=by
  let V:=fun j=>rowVariance (s.p j) (scaleWeights (s.N j) (s.b j))
  let C:=sqrt (2*(s.B^2*(1/s.δ^2)))
  have cp:0<C:=by dsimp[C];positivity [s.hB,s.hδ]
  have np(j):0<(s.N j:ℝ):=by exact_mod_cast (show 0<s.N j from s.hN j)
  have no(j)(i:Fin (2*s.N j)):s.p j i≠0:=by
    intro h;have q:=s.hp j i;rw[h] at q;exact not_lt_of_ge q s.hδ
  have vp(j):0<V j:=by
    have H:=rowVariance_lower (s.p j) (no j) (scaleWeights (s.N j) (s.b j)) s.ha.le s.hρ.le (s.hr j) (s.hw j)
    exact lt_of_lt_of_le (by push_cast;positivity [np j,s.ha,s.hρ]) H
  have sd(j):0<s.sd j:=by
    change 0<(s.N j:ℝ)*sqrt (V j);exact mul_pos (np j) (sqrt_pos.mpr (vp j))
  have vu(j):V j≤(2*(s.B^2*(1/s.δ^2)))*(s.N j:ℝ):=by
    have H:=rowVariance_upper (s.p j) (scaleWeights (s.N j) (s.b j)) s.hδ (s.hp j) s.hB.le
      (fun i=>s.ha.le.trans (s.hw j i)) (s.hW j)
    simpa only[Nat.cast_mul,Nat.cast_ofNat,mul_comm,mul_left_comm,mul_assoc] using H
  have cap(j):s.sd j≤(s.N j:ℝ)*(C*sqrt (s.N j)):=by
    change (s.N j:ℝ)*sqrt (V j)≤_
    apply mul_le_mul_of_nonneg_left _ (np j).le
    rw [←sqrt_mul (by positivity:0≤2*(s.B^2*(1/s.δ^2)))];exact sqrt_le_sqrt (vu j)
  have mean(j): (2*(s.N j:ℝ))*(s.a*(s.N j:ℝ)*s.ρ)≤chargeMean (s.b j) (s.p j):=by
    calc _=∑_i:Fin (2*s.N j),s.a*(s.N j:ℝ)*s.ρ:=by simp
         _≤_:=by
           apply sum_le_sum;intro i _
           have A:s.a*(s.N j:ℝ)≤(s.b j:ℝ)+i.val:=(le_div_iff₀ (np j)).mp (s.hw j i)
           have B:s.ρ≤geoMean (s.p j i):=by
             unfold geoMean;apply (le_div_iff₀ (s.hδ.trans_le (s.hp j i))).mpr
             exact (mul_le_of_le_one_right s.hρ.le (s.p j i).property.2).trans (s.hr j i)
           exact mul_le_mul A B s.hρ.le (by positivity)
  have cpos:0<(2*s.a*s.ρ)/C:=by positivity [s.ha,s.hρ]
  have N:= (tendsto_natCast_atTop_atTop (R:=ℝ)).comp s.hdiv
  refine ⟨sd,tendsto_atTop_mono (f:=fun j=>sqrt (s.N j)*(2*s.a*s.ρ/C)) (fun j=>?_)
    ((tendsto_sqrt_atTop.comp N).atTop_mul_const cpos)⟩
  apply (le_div_iff₀ (sd j)).mpr
  have m:=mul_le_mul_of_nonneg_left (cap j) (mul_nonneg (sqrt_nonneg (s.N j:ℝ)) cpos.le)
  refine m.trans ((le_of_eq ?_).trans (mean j))
  calc _=(2*s.a*s.ρ)*(s.N j:ℝ)*(sqrt (s.N j:ℝ))^2:=by field_simp [cp.ne']
       _=_:=by rw[sq_sqrt (np j).le];ring

theorem signed_position_local (s:ReserveSequence)(R:ℝ){ε:ℝ}(ep:0<ε):
    ∀ᶠ j : ℕ in atTop, ∀ r : ℕ, (abs (signedPosition s j r) ≤ R) → (r ≤ s.target j) ∧
      |s.sd j*residualMass (s.law j) (s.target j) r-normalDensity (signedPosition s j r)|≤ε:=by
  obtain ⟨sp,S⟩:=reserve_signal_diverges s
  filter_upwards [S.eventually (eventually_gt_atTop R),
    exact_local_positions s (Icc (-R) R) isCompact_Icc ep] with j hj H
  intro r h
  have ft:r≤s.target j:=by
    by_contra! h'
    have h0:(s.target j:ℝ)<(r:ℝ):=by exact_mod_cast h'
    have lt:chargeMean (s.b j) (s.p j)/s.sd j<signedPosition s j r:=
      div_lt_div_of_pos_right (by linarith only[h0]) (sp j)
    exact (not_lt_of_ge (abs_le.mp h).2) (hj.trans lt)
  have eq:signedPosition s j r=latticePosition s j r:=by unfold signedPosition latticePosition;rw[Nat.cast_sub ft]
  exact ⟨ft,by rw [eq] at h ⊢;exact H r ft (abs_le.mp h)⟩

#print axioms signed_position_local
end KiwiLean.R007.BlockFourier.MacroBridge
