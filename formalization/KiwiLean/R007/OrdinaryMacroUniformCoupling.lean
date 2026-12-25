import KiwiLean.R007.TwoWingCutCensus
/-! Global error of the original two-wing piecewise thermal Gaussian surrogate
at macroscopic scale.  All integer cuts, any horizon/retained event, and
without a factor for the number of cuts. Unlike the OU wall error, this
tends to zero even at the last cut after division by sqrt(m). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory Real Set Filter

theorem entire_macro_uniform_coupling {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {m:ℕ}(hm:0<m)(B:Bool→PacketIndex m→Ω→ℝ)(f:Bool→PacketIndex m→ℕ→Ω→ℝ)
    (Z C S:ℝ)(p:ℕ)(z0:0≤Z)(c0:0≤C)(s0:0≤S)
    (path:∀e b,∀ᵐz ∂ν,∀k:ℕ,abs (f e b k z)≤min 1 ((k:ℝ)/packetStart b)*B e b z)
    (cost:∀e b,∀x:ℝ,0<x→ν.real {w|x≤B e b w}≤Z*C*
      Real.sqrt (S*((2*(packetCount b:ℝ))^((1/2:ℝ)-1/192))^(2*p)/x^(2*p)))
    {y:ℝ}(yp:0<y):
    let J:ℝ:=Nat.log 2 m+1
    let V:=sqrt (S*((2*(m:ℝ))^((1/2:ℝ)-1/192))^(2*p)/y^(2*p))
    ν.real {z|∃k:ℕ,2*J*y < abs ((∑b:PacketIndex m,f false b k z)-(∑b:PacketIndex m,f true b k z))}
       ≤2*J*(Z*C*V):=by
  intro J V
  let E:=fun e:Bool=>⋃b:PacketIndex m,{z|y≤B e b z}
  have bd(e:Bool):ν.real (E e)≤J*(Z*C*V):=by
    apply (measureReal_iUnion_fintype_le _).trans
    calc _≤∑_b:PacketIndex m,Z*C*V:=by
          apply sum_le_sum;intro b _
          apply (cost e b y yp).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (mul_nonneg z0 c0))
          let E₁:ℝ:=1/2-1/192
          have pw:0≤E₁:=by norm_num [E₁]
          have nlim:packetCount b≤m:=by
            obtain ⟨hl,_,_,en⟩:=packet_limits hm b
            omega
          apply div_le_div_of_nonneg_right _ (pow_nonneg yp.le _)
          apply mul_le_mul_of_nonneg_left _ s0
          apply pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) _
          apply Real.rpow_le_rpow (by positivity) _ pw
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast nlim) (by norm_num)
         _=J*(Z*C*V):=by simp [J,PacketIndex]
  have aeP:=ae_all_iff.mpr (fun e=>ae_all_iff.mpr (path e))
  have sub:{z|∃k:ℕ,2*J*y<abs ((∑b:PacketIndex m,f false b k z)-(∑b:PacketIndex m,f true b k z))}
      ≤ᵐ[ν] E false ∪ E true:=by
    filter_upwards [aeP] with z H
    rintro ⟨k,bad⟩
    by_contra miss
    have low(e:Bool)(b:PacketIndex m):B e b z≤y:=by
      apply le_of_not_gt; intro yy;have h:z∈E e:=mem_iUnion.mpr ⟨b,yy.le⟩
      cases e with
      | false => exact miss (Or.inl h)
      | true => exact miss (Or.inr h)
    have one(e:Bool):abs (∑b:PacketIndex m,f e b k z)≤J*y:=by
      calc _ ≤∑b:PacketIndex m,|f e b k z|:=abs_sum_le_sum_abs _ _
           _ ≤∑_b:PacketIndex m,y:=by
             apply sum_le_sum;intro b _
             exact (H e b k).trans ((mul_le_mul_of_nonneg_left (low e b)
               (le_min zero_le_one (by positivity))).trans
               ((mul_le_mul_of_nonneg_right (min_le_left 1 _) yp.le).trans_eq (one_mul _)))
           _ =J*y:=by simp [J,PacketIndex]
    exact bad.not_ge ((abs_sub _ _).trans ((add_le_add (one false) (one true)).trans_eq (by ring)))
  exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae sub)).trans
    ((measureReal_union_le ..).trans ((add_le_add (bd false) (bd true)).trans_eq (by ring)))

#print axioms entire_macro_uniform_coupling
end KiwiLean.R007.BlockApprox
