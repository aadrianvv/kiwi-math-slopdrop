import KiwiLean.R007.ExactPinnedMeshPrice
/-! Remove a short subset from the PATH MARK ONLY, never from the two
exact integer area constraints. Holding out its other wing and a wing
of the other shape pays for both exact sizes even on the bad event.
The bound uniform over all cuts is linear in the discarded fraction,
not in the size of the full terminal array or its number of tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal

def selectWing {w:ℕ}(S:Finset (Fin w))(f:Fin w→ℝ):Fin w→ℝ:=fun i=>if i∈S then f i else 0

def erasedBad {w:ℕ}(q:Tilt)(L J:ℕ)(S:Finset (Fin w))(u:ℝ):Set (Fin w→ℕ):=
  {z|∃k≤J,u≤|cutRead L k (genuineWing q L z)-cutRead L k (selectWing Sᶜ (genuineWing q L z))|}

theorem split_cut_read {w:ℕ}(L k:ℕ)(S:Finset (Fin w))(z:Fin w→ℝ):
    cutRead L k z-cutRead L k (selectWing Sᶜ z)=cutRead L k (selectWing S z):=by
  unfold cutRead;rw[←sum_sub_distrib];apply sum_congr rfl;intro i _
  by_cases h:i∈S <;> simp [selectWing,h]

theorem selected_slope_energy {w:ℕ}(q:Tilt)(L J:ℕ)(S:Finset (Fin w)){δ:ℝ}(dp:0<δ)
    (floor:∀i∈S,δ≤(geomSuccess q (L+i.val):ℝ)):
    let G:=fun z=>selectWing S (@genuineWing w q L z)
    let W:=tailWingLaw q L w
    Integrable (fun z=>slopeBill L J (G z)) W ∧
       (∫z,slopeBill L J (G z) ∂W)≤(J:ℝ)*S.card/δ^2:=by
  intro G W;let p:=fun i:Fin w=>geomSuccess q (L+i.val)
  have s (r:ℕ): Integrable (fun z=>(slopeRead L r (G z))^2) W ∧
      (∫z,(slopeRead L r (G z))^2 ∂W)≤(S.card:ℝ)/δ^2:=by
    let a:=fun i:Fin w=>if i∈S ∧ r≤L+i.val then (1:ℝ) else 0
    obtain ⟨I,R⟩:=independent_wing_energy p (fun i=>geomSuccess_ne_zero q (L+i.val)) a
    have e(z:Fin w→ℕ):slopeRead L r (G z)=∑i,a i*centeredGeo (p i) (z i):=by
      apply sum_congr rfl;intro i _
      by_cases A:i∈S
      · by_cases B:r≤L+i.val <;> simp [a,selectWing,G,genuineWing,p,A,B]
      · simp [a,selectWing,G,A]
    simp_rw [e];refine ⟨I,R.le.trans ?_⟩
    calc _≤∑i:Fin w,if i∈S then 1/δ^2 else 0:=by
           apply sum_le_sum;intro i _
           by_cases A:i∈S
           · by_cases B:r≤L+i.val
             · simpa [a,A,B] using geoVar_upper (p i) dp (floor i A)
             · simp only [a,A,B,and_false,ite_false,ite_true,zero_pow (by decide:2≠0),zero_mul];positivity
           · simp [a,A]
         _=_:=by simp;ring
  refine ⟨integrable_finsetSum _ (fun i _=>(s i).1),?_⟩
  change (∫z,∑r∈range J,(slopeRead L r (G z))^2 ∂W)≤_
  rw [integral_finsetSum _ (fun i _=>(s i).1)]
  calc _≤∑_r∈range J,(S.card:ℝ)/δ^2:=sum_le_sum (fun r _=>(s r).2)
       _=_:=by simp;ring

theorem selected_delete_price {w:ℕ}(q:Tilt)(L J:ℕ)(S:Finset (Fin w)){δ u:ℝ}(dp:0<δ)(up:0<u)
    (floor:∀i∈S,δ≤(geomSuccess q (L+i.val):ℝ)):
    (tailWingLaw q L w).real (erasedBad q L J S u)≤(J:ℝ)*((J:ℝ)*S.card/δ^2)/u^2:=by
  let G:=fun z=>selectWing S (@genuineWing w q L z)
  have E:erasedBad q L J S u⊆meshBad G L J J u:=by
    rintro z ⟨k,hk,h⟩
    refine ⟨0,k,Nat.zero_le k,hk,by omega,?_⟩
    rw[split_cut_read] at h
    simpa [G,cutRead] using h
  obtain ⟨I,R⟩:=selected_slope_energy q L J S dp floor
  exact (measureReal_mono E).trans (finite_mesh_price _ _ _ _ _ up I R)

theorem deletion_with_both_areas {M a η B ε:ℝ}(mp:0<M)(ap:0<a)(ep:0<ε)(C D:ℝ)
    (L N K w v n J:ℕ)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)(S:Finset (Fin (2*N+w)))
    (small:(S.card:ℝ)≤η*M)(time:(J:ℝ)≤B*M)(x y:ArrayPair L)
    (E:Set (ArrayPair (2*N+w)×ArrayPair (2*K+v))):
    let q:=boltzTilt M mp
    let bad:=erasedBad q L J S (ε*(M*sqrt M))
    ((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v)))
      {z|z.1.1∈bad ∧ z.1∈lateFiber n x ∧ z.2∈lateFiber n y ∧ z∈E}
      ≤(atomFee C N*atomFee D K)*ENNReal.ofReal (η*B^2/((1-exp (-a))^2*ε^2)):=by
  intro q bad
  let δ:=1-exp (-a)
  have dp:0<δ:=sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ap))
  have U:0<ε*(M*sqrt M):=by positivity
  have P:=selected_delete_price q L J S dp U (fun i _=>macro_success_floor mp cut i.val)
  have R:=mesh_normalization mp ep dp small time time
  have fe:(tailWingLaw q L (2*N+w)).real bad≤η*B^2/(δ^2*ε^2):=P.trans
    ((le_of_eq (by ring:_ = (S.card:ℝ)*((J:ℝ)*J/δ^2)/(ε*(M*sqrt M))^2)).trans R)
  apply (both_shapes_bad_first M mp C D L N K w v n Np Kp eN eK x y bad E).trans
  apply mul_le_mul' le_rfl
  exact (ofReal_measureReal (μ:=tailWingLaw q L (2*N+w)) (s:=bad) (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal fe)

#print axioms deletion_with_both_areas
end KiwiLean.R007.BlockFourier.MacroBridge
