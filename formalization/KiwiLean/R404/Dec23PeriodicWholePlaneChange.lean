import KiwiLean.R404.Dec23PeriodicOriginalRussoSum
import KiwiLean.R404.Dec23PeriodicCostCutoff
/-! Full finite comparison for genuine whole-plane many-site connectivity.
The cutoff error costs all k+1 true one-arms AND a tunably small outer
annulus. The pivotal contribution uses the bounded finite torus, so there
are no unaccounted pivotal sites at infinity or at an artificial wall. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Finset MeasureTheory Real Pivotal ArmMenger
open scoped ENNReal Classical BigOperators

theorem finite_cutoff_many {ι:Type*}[Fintype ι]{s b m:ℕ}{u:ι→Site}(z:ι)(p:Icc (0:ℝ) 1)
    (v:ι→ι)(foreign:∀j,j≠v j)(G:TaggedLayout (m*(b*s)) s (u z) u)
    (whole:∀j,latticeDist (u z) (u j)≤(b*s)/4)(bwide:64≤b)(mp:1≤m)
    {A:ℝ}(A1:1≤A)(cap:TagPrices p ((m*(b*s):ℕ):ℝ) A){k:ℕ}(num:Fintype.card ι=k+1):
    |(quotientBits (Torus (2*(m*(b*s))+1)) p).real (periodicRoot (modProjection (2*(m*(b*s))+1)) (u z) u)-
     (siteLaw p).real (planeRoot (u z) u)|≤A^(k+2)*(s:ℝ)^(-(((k:ℝ)+1)*armExponent))*(m:ℝ)^(-armExponent):=by
  let t:=b*s
  let N:=m*t
  have sp:=G.scale
  have bn:64*s≤t:=Nat.mul_le_mul_right s bwide
  have tn:t≤N:=Nat.le_mul_of_pos_left _ (zero_lt_one.trans_le mp)
  have st:s≤N:=by omega
  have chart:Set.InjOn (modProjection (2*N+1)) (boxAround (u z) N):=injective_on_ball _ (by omega)
  have early:masks (fun j=>boxAround (u j) s) Finset.univ⊆boxAround (u z) (t-1):=by
    intro x h
    obtain ⟨j,h⟩:=mem_iUnion.mp h
    obtain ⟨_,jbox⟩:=mem_iUnion.mp h
    have d:=latticeDist_triangle (u z) (u j) x
    have r:=whole j
    change latticeDist (u z) (u j)≤t/4 at r
    change latticeDist (u j) x≤s at jbox
    change latticeDist (u z) x≤t-1
    omega
  have raw:=tagged_cutoff_price (modProjection (2*N+1)) u z p Finset.univ (fun _=>s) v (by omega:1≤t) tn chart
     (fun j=>(whole j).trans (by change t/4≤N;omega)) early (fun j _=>G.far_tag_fibre (foreign j) le_rfl) 
     (fun _ _=>by omega) (fun _ _ _ _ ne=>G.disjoint_tags ne le_rfl le_rfl)
  have up:=constant_arm_product u p Finset.univ (by omega:0<s) cap (Nat.cast_le.mpr st)
  rw [card_univ,num,Nat.cast_add,Nat.cast_one] at up
  have rat:(t:ℝ)/(N:ℝ)=(m:ℝ)⁻¹:=by
    have mm:0<(m:ℝ):=by exact_mod_cast mp
    have tt:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
    dsimp only [N];rw [Nat.cast_mul];field_simp
  have ann:=cap.ann (u z) t N (by omega) tn le_rfl
  rw [rat,Real.inv_rpow (Nat.cast_nonneg m),←Real.rpow_neg (Nat.cast_nonneg m)] at ann
  have A0:=zero_le_one.trans A1
  apply (raw.trans (mul_le_mul up ann measureReal_nonneg (mul_nonneg (pow_nonneg A0 _) (Real.rpow_nonneg (Nat.cast_nonneg s) _)))).trans_eq
  rw [show k+2=k+1+1 by omega,pow_succ];ring

theorem signed_plane_change {ι:Type*}[Fintype ι][Nonempty ι]{s b m:ℕ}{u:ι→Site}(z:ι)(p q:Icc (0:ℝ) 1)
    (v:ι→ι)(foreign:∀j,j≠v j)(G:TaggedLayout (m*(b*s)) s (u z) u)
    (whole:∀j,latticeDist (u z) (u j)≤(b*s)/4)(bwide:64≤b)(mp:1≤m)
    {A:ℝ}(A1:1≤A)(cap:∀w:Icc (0:ℝ) 1,(w:ℝ)∈Set.uIcc (p:ℝ) (q:ℝ)→TagPrices w ((m*(b*s):ℕ):ℝ) A)
    {k:ℕ}(num:Fintype.card ι=k+1):
    |(siteLaw q).real (planeRoot (u z) u)-(siteLaw p).real (planeRoot (u z) u)|≤
      2*(A^(k+2)*(s:ℝ)^(-(((k:ℝ)+1)*armExponent))*(m:ℝ)^(-armExponent))+
      |(q:ℝ)-p| * (signedTorusBudget k A ((m:ℝ)*b)*(s:ℝ)^(3/4-((k:ℝ)+1)*armExponent)):=by
  let N:=m*(b*s)
  let π:=modProjection (2*N+1)
  have eq:{w|together π u w}=periodicRoot π (u z) u:=Set.ext (fun w=>together_iff_root π u z w)
  have qcut:=finite_cutoff_many z q v foreign G whole bwide mp A1 (cap _ Set.right_mem_uIcc) num
  have pcut:=finite_cutoff_many z p v foreign G whole bwide mp A1 (cap _ Set.left_mem_uIcc) num
  obtain ⟨w,between,exactly⟩:=together_abs_change π u p q
  rw [eq] at exactly
  have range:s≤N:=by have b:=G.large;omega
  have total:=genuine_periodic_pivotal_sum G w v foreign A1 (cap _ between) (Nat.cast_le.mpr range)
       (show (N:ℝ)≤((m:ℝ)*b)*(s:ℝ) by dsimp [N];push_cast;exact le_of_eq (by ring)) num
  have diff:=exactly.trans_le (mul_le_mul_of_nonneg_left total (abs_nonneg _))
  have triangle(a b c d:ℝ):|a-d|≤|b-a|+|b-c|+|c-d|:=by
    rw [abs_sub_comm b a,←Real.dist_eq,←Real.dist_eq,←Real.dist_eq,←Real.dist_eq]
    exact dist_triangle4 a b c d
  exact (triangle _ _ _ _).trans (by linarith only [qcut,pcut,diff])

#print axioms finite_cutoff_many
#print axioms signed_plane_change
end KiwiLean.R404.Triangular.PeriodicPlateau