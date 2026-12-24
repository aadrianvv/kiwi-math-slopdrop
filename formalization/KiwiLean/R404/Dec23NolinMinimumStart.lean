import KiwiLean.R404.Dec23NolinPhysicalSquareBootstrap
import KiwiLean.R404.Dec23PaperArmOrders
/-! Nolin's Theorem 26 has a word-dependent minimum inner radius.
The finite number of 4/6 words permits one integer threshold N.
Here that exact restriction is retained: small original radii are
cropped to N and absorbed into a constant, rather than silently
asking for the literature estimate starting at radius one. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology

structure HighStartWords (N:ℕ)(ε G:ℝ):Prop where
  cost:1≤G
  compare:∀(j:ℕ),j=4 ∨ j=6 → ∀(w:MixedWord j)(s t:ℕ),N≤s→s+1<t→
    ∀p:Icc (0:ℝ) 1,NoEarlier ε p t→weight p w s t≤G*weight critical w s t

theorem critical_four_fixed_start {D:ℝ→Set Site} {B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D)(N:ℕ):
    ∃K:ℝ,1≤K ∧ ∀(w:MixedWord 4)(t:ℕ),1≤t →
      weight critical w N t*(t:ℝ)^(5/4:ℝ)≤K := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have kp:0<k:=by linarith
  let u:=k*((N:ℝ)+1)
  have u1:1≤u:=by
    dsimp only [u]
    nlinarith only [k8,mul_nonneg kp.le (Nat.cast_nonneg N)]
  obtain ⟨C,VL⟩:=raw.fixed_four u u1
  obtain ⟨V,beyond⟩:=eventually_atTop.1 VL
  let T:=max 2 (max (2*k^2*((N:ℝ)+1)+2) (V*k+2))
  refine ⟨max 1 (max (C*(2*k)^(5/4:ℝ)) (T^(5/4:ℝ))),le_max_left _ _,?_⟩
  intro w t t1
  have tp:0<(t:ℝ):=by exact_mod_cast t1
  have bt:((t-1:ℕ):ℝ)=(t:ℝ)-1:=by rw [Nat.cast_sub t1,Nat.cast_one]
  by_cases large:T≤(t:ℝ)
  · have T2:2≤(t:ℝ):=(le_max_left _ _).trans large
    have Ts:=((le_max_left (2*k^2*((N:ℝ)+1)+2) (V*k+2)).trans (le_max_right 2 _)).trans large
    have Tv:=((le_max_right (2*k^2*((N:ℝ)+1)+2) (V*k+2)).trans (le_max_right 2 _)).trans large
    have wid:2*(padding B)^2*((N+1:ℕ):ℝ)≤((t-1:ℕ):ℝ):=by
      rw [bt,Nat.cast_add,Nat.cast_one];change 2*k^2*((N:ℝ)+1)≤(t:ℝ)-1;linarith
    have R:=beyond (((t-1:ℕ):ℝ)/k) (by rw [bt];apply (le_div_iff₀ kp).mpr;linarith only [Tv])
    let P:=PhysicalArm.weight D critical 4 u (((t-1:ℕ):ℝ)/k)
    have cmp:weight critical w N t≤P:=by
      simpa only [P,PhysicalArm.weight,weight,u,k,Nat.cast_add,Nat.cast_one] using
        (measureReal_mono (μ:=siteLaw critical) (relaxed_to_disk disks w (le_rfl : N+1≤N+1) wid) (measure_ne_top _ _))
    have O:(t:ℝ)/(2*k)≤((t-1:ℕ):ℝ)/k:=by
      rw [bt];apply (div_le_div_iff₀ (by positivity) kp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right T2 kp.le]
    have bd:P*((t:ℝ)/(2*k))^(5/4:ℝ)≤C:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) O (by norm_num)) (show 0≤P from measureReal_nonneg)).trans R
    exact (four_cost (by positivity : 0<2*k) tp bd cmp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg tp.le _) (show weight critical w N t≤1 from measureReal_le_one)).trans
      ((Real.rpow_le_rpow tp.le (lt_of_not_ge large).le (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _)))

private def startLater {ι:Type*}{C:ι→Set Site}{z:Site}{s S t:ℕ}(w:ColorArmBundle ι C z s t)
    (larger:s≤S):ColorArmBundle ι C z S t:={w with
    starts:=fun i=> (show latticeDist z (w.source i)≤s from w.starts i).trans larger}

theorem cropped_four {N t:ℕ}(hN:1≤N)(sep:N+1<t)(z:Site):
    {ω|Pivotal.FourBox ω z t}⊆shiftConfig z ⁻¹' (⋃w:MixedWord 4,relaxedEvent w N t):=by
  rintro ω ⟨W⟩
  let c:Fin 2 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 2 ⊕ Fin 2≃Fin 4).symm sep
    (Pivotal.pivotalColors ω) (startLater W hN) c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

theorem cropped_six {s t N:ℕ}(sep:max N s+1<t)(z:Site):
    {ω|AnnularShortcutSixArms ω z s t}⊆shiftConfig z ⁻¹' (⋃w:MixedWord 6,relaxedEvent w (max N s) t):=by
  rintro ω ⟨W⟩
  let c:Fin 4 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 4 ⊕ Fin 2≃Fin 6).symm sep
    (fun i=>(SixArmColors ω i) ∩ {v|s≤latticeDist z v}) (startLater W (le_max_right N s))
    c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩ (by rintro (i|i) q h <;> exact h.1)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

theorem sum_late_words {j s t:ℕ}{E:Set Config} (p:Icc (0:ℝ) 1)(z:Site)
    (sub:E⊆shiftConfig z ⁻¹' (⋃w:MixedWord j,relaxedEvent w s t)){b:ℝ}
    (bd:∀w:MixedWord j,weight p w s t≤b):(siteLaw p).real E≤(Fintype.card (MixedWord j):ℝ)*b:=by
  classical
  calc _≤(siteLaw p).real (shiftConfig z ⁻¹' (⋃w:MixedWord j,relaxedEvent w s t)):=measureReal_mono sub (measure_ne_top _ _)
       _=(siteLaw p).real (⋃w:MixedWord j,relaxedEvent w s t):=PhysicalArm.prob_preimage p z (MeasurableSet.iUnion (fun w=>relaxed_measurable w s t))
       _≤∑w:MixedWord j,weight p w s t:=measureReal_iUnion_fintype_le _
       _≤∑_:MixedWord j,b:=Finset.sum_le_sum (fun w _=>bd w)
       _=_:=by simp

#print axioms critical_four_fixed_start
#print axioms cropped_four
#print axioms cropped_six
end KiwiLean.R404.Triangular.Nolin