import KiwiLean.S0012.StageRayMass

/-! A uniform cylinder estimate for a ray completing enough good stages.
Charge the entropy of each completed star to the *following* stage's
worst-case duration. This pays for all intermediate prefixes, including
ones that stop in the middle of a preferred shortest route. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem prepend_rayPrefix_add (v : Address) (x : BoundaryRay) (d : ℕ) :
    rayPrefix (prependRay v x).seq (v.length+d) = v++rayPrefix x.seq d := by
  induction d with
  | zero=>simp [prependRay_prefix]
  | succ d ih=>rw [Nat.add_succ,prefix_succ,prefix_succ,ih,prependRay_tail,List.append_assoc]

theorem rayPrefix_split {v : Address} {x : BoundaryRay} (hv : x∈addressCone v) {d : ℕ} (h : v.length≤d) :
    rayPrefix x.seq d=v++rayPrefix (tailRay v.length x).seq (d-v.length) := by
  have H:=prepend_rayPrefix_add v (tailRay v.length x) (d-v.length)
  rw [seq_eq_prepend_tail hv,Nat.add_sub_of_le h] at H
  exact H

theorem stageRays_nesting (s : Schedule) (J : ℕ→ℕ) (n : ℕ) (T : Tree) :
    Antitone (fun k=>s.stageRays J k n T) := antitone_nat_of_succ_le (fun k=>s.stageRays_anti J k n T)

theorem true_entropy_cylinder {s : ℕ} {a : ℝ} (ha : 0<a)
    (hJ : ∀ n,s≤n→0<minimumChildren n)
    (hent : ∀ n,s≤n→a*(1+(entropyDepth (n+2):ℝ)) ≤ Real.log (minimumChildren n:ℝ))
    {T : Tree} (hT : T∈everyBallClean s) (d : ℕ) (n : ℕ) (hn : s≤n)
    (u : Address) (hL : Legal T u) (hu : u.length≤(n+2)^3) (x : BoundaryRay)
    (hx : x∈polynomialSchedule.stageRays minimumChildren d n (below T u)) :
    polynomialSchedule.actualFlow (below T u) (rayCylinder x d) ≤
      ENNReal.ofReal (Real.exp (-a*((d:ℝ)-(1+(entropyDepth (n+1):ℝ))))) := by
  induction d using Nat.strong_induction_on generalizing n u x with
  | h d ih=>
    by_cases hsmall : d≤1+entropyDepth (n+1)
    · apply (prob_le_one).trans
      apply ENNReal.one_le_ofReal.mpr
      exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha.le)
        (sub_nonpos.mpr (by exact_mod_cast hsmall)))
    · cases d with
      | zero=>exact False.elim (hsmall (Nat.zero_le _))
      | succ d=>
        let S:=polynomialSchedule;let J:=minimumChildren;let U:=below T u
        obtain ⟨v,hv,hy,hxv⟩:=Set.mem_iUnion₂.mp hx
        have hK:=stage_star_realized hn hT u hL hu J (hJ n hn) hv
        obtain ⟨i,w,_,_,_,_,hleg,hlen,hb,_⟩:=S.stageKernel_shape J n hv
        change v.length≤entropyDepth (n+1)+1 at hb
        have hdd : v.length≤d+1 := by omega
        let r:=d+1-v.length
        have hr : r≤d := by dsimp [r];omega
        have hY : tailRay v.length x∈S.stageRays J r (n+1) (below T (u++v)) := by
          apply (stageRays_nesting S J (n+1) _ hr)
          change tailRay v.length x∈polynomialSchedule.stageRays minimumChildren d (n+1) (below (below T u) v) at hy
          rw [below_below] at hy;exact hy
        have IH:=ih r (Nat.lt_succ_of_le hr) (n+1) (by omega) (u++v) ((legal_append T u v).mpr ⟨hL,hleg⟩)
          hK.2.2 (tailRay v.length x) hY
        have hJi : 0<(J n:ℝ) := by exact_mod_cast hJ n hn
        have HU : S.actualFlow U (addressCone v)≤ENNReal.ofReal (Real.exp (-a*(1+(entropyDepth (n+2):ℝ)))) := by
          apply hK.2.1.trans (ENNReal.ofReal_le_ofReal ?_)
          rw [show (J n:ℝ)⁻¹=Real.exp (-Real.log (J n:ℝ)) from by rw [Real.exp_neg,Real.exp_log hJi],Real.exp_le_exp]
          change -Real.log (minimumChildren n:ℝ)≤_
          linarith [hent n hn]
        rw [←prefix_at_ray,rayPrefix_split hxv hdd,S.actualFlow_append_cone,below_below,prefix_at_ray]
        apply (mul_le_mul' HU IH).trans
        rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hc : (r:ℝ)=(d+1:ℕ)- (v.length:ℝ) := by dsimp [r];rw [Nat.cast_sub hdd]
        have hlen' : (v.length:ℝ)≤1+(entropyDepth (n+1):ℝ) := by exact_mod_cast (by omega : v.length≤1+entropyDepth (n+1))
        simp only [Nat.succ_add,Nat.add_succ] at *
        nlinarith [mul_le_mul_of_nonneg_left hlen' ha.le]

theorem goodPairs_of_all_stages {s : ℕ} {a b : ℝ} (ha : 0<a) (hab : a<b)
    (hJ : ∀ n,s≤n→0<minimumChildren n)
    (hent : ∀ n,s≤n→b*(1+(entropyDepth (n+2):ℝ)) ≤ Real.log (minimumChildren n:ℝ))
    {T : Tree} (hT : T∈everyBallClean s) {x : BoundaryRay}
    (hx : x∈⋂ k : ℕ,polynomialSchedule.stageRays minimumChildren k s T) :
    (T,x)∈goodPairs polynomialSchedule.actualFlow a := by
  obtain ⟨N,hN⟩:=exists_nat_ge (b*(1+(entropyDepth (s+1):ℝ))/(b-a))
  refine ⟨N,?_⟩
  intro d hd
  have H:=true_entropy_cylinder (ha.trans hab) hJ hent hT d s le_rfl [] trivial (Nat.zero_le _) x
    (by simpa only [below_nil] using Set.mem_iInter.mp hx d)
  simp only [below_nil] at H
  apply H.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h1 : b*(1+(entropyDepth (s+1):ℝ))≤(d:ℝ)*(b-a) :=
    (div_le_iff₀ (sub_pos.mpr hab)).mp (hN.trans (by exact_mod_cast hd))
  linarith

#print axioms true_entropy_cylinder
#print axioms goodPairs_of_all_stages
end
end KiwiLean.S0012
