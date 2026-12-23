import KiwiLean.R404.Dec23PeriodicOriginalRussoSum
import KiwiLean.R404.Dec23AllBiasTaggedCutoff
/-! Genuine physical whole-plane comparison, uniform on a fixed
bounded signed-bias window at the macroscopic tag separation.
There is no upper bound on the explored cluster: supercritical infinite
clusters are included on BOTH sides of this connection law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Finset MeasureTheory Real Pivotal ArmMenger
open scoped ENNReal Classical BigOperators

theorem many_tag_modulus : ∃q:ℝ,0<q ∧ q≤1 ∧ ∀{ι:Type*} [Fintype ι] [Nonempty ι]
    {s b n:ℕ}{u:ι→Site}(z:ι)(p v:Icc (0:ℝ) 1)(foreign:ι→ι),(∀j,j≠foreign j)→64≤b→2≤s→
    (∀j,latticeDist (u z) (u j)≤(b*s)/8)→(∀{i j:ι},i≠j→32*s<latticeDist (u i) (u j))→
    ∀{A:ℝ},1≤A→(∀w:Icc (0:ℝ) 1,(w:ℝ)∈Set.uIcc (p:ℝ) (v:ℝ)→TagPrices w (s:ℝ) A)→
    ∀{k:ℕ},Fintype.card ι=k+1→
    (s:ℝ)^(((k:ℝ)+1)*armExponent) * |(siteLaw v).real (planeRoot (u z) u)-(siteLaw p).real (planeRoot (u z) u)|≤
      2*A^(k+1)*(1-q)^n+(|(v:ℝ)-p| * (s:ℝ)^(3/4:ℝ))*signedTorusBudget k A ((b:ℝ)*(4:ℝ)^n):=by
  obtain ⟨q,qp,q1,cut⟩:=arbitrary_bias_tagged_cutoff
  refine ⟨q,qp,q1,?_⟩
  intro ι _ _ s b n u z p v foreign diff bwide sp inside apart A A1 cap k num
  let c:=u z
  let t:=b*s
  let N:=annularTrialScale t n
  let π₀:=modProjection (2*N+1)
  have st:64*s≤t:=Nat.mul_le_mul_right _ bwide
  have tN:t≤N:=Nat.le_mul_of_pos_right _ (by positivity:0<(4:ℕ)^n)
  have G:TaggedLayout N s c u:=⟨sp,st.trans tN,fun j=>(inside j).trans (by have h:=tN;change t/8≤N/4;omega),apart⟩
  have early:masks (fun j=>boxAround (u j) s) Finset.univ⊆boxAround c (t/4):=by
    intro x h
    obtain ⟨j,h⟩:=mem_iUnion.mp h
    obtain ⟨_,h⟩:=mem_iUnion.mp h
    have d:=latticeDist_triangle c (u j) x
    have upper:=inside j
    change latticeDist c (u j)≤t/8 at upper
    change latticeDist (u j) x≤s at h
    change latticeDist c x≤t/4
    omega
  have fit:Set.InjOn π₀ (boxAround c N):=injective_on_ball c (by omega)
  let a:=((k:ℝ)+1)*armExponent
  let o:=A^(k+1)*(s:ℝ)^(-a)*(1-q)^n
  have q0:0≤1-q:=sub_nonneg.mpr q1
  have cutoff (w:Icc (0:ℝ) 1)(bw:(w:ℝ)∈Set.uIcc (p:ℝ) (v:ℝ)):
     |(quotientBits (Torus (2*N+1)) w).real (periodicRoot π₀ c u)-(siteLaw w).real (planeRoot c u)|≤o:=by
    have raw:=cut π₀ u z w Finset.univ (fun _=>s) foreign (by omega:20≤t) (le_rfl:N≤N) fit
       (fun j=>(inside j).trans (by change t/8≤t/4;omega)) early (fun j _=>G.far_tag_fibre (diff j) le_rfl) 
       (fun _ _=>by omega) (fun _ _ _ _ ne=>G.disjoint_tags ne le_rfl le_rfl)
    have arms:=constant_arm_product u w Finset.univ (by omega:0<s) (cap w bw) le_rfl
    rw [Finset.card_univ,num,Nat.cast_add,Nat.cast_one] at arms
    exact raw.trans (mul_le_mul_of_nonneg_right arms (pow_nonneg q0 _))
  have ee:{w|together π₀ u w}=periodicRoot π₀ c u:=Set.ext (fun w=>together_iff_root π₀ u z w)
  obtain ⟨w,between,move⟩:=together_abs_change π₀ u p v
  rw [ee] at move
  have diam:(N:ℝ)≤((b:ℝ)*(4:ℝ)^n)*(s:ℝ):=by
    dsimp only [N,t,annularTrialScale]
    push_cast;exact le_of_eq (by ring)
  have sum:=genuine_periodic_pivotal_sum G w foreign diff A1 (cap _ between) le_rfl diam num
  have interpolation:=move.trans_le (mul_le_mul_of_nonneg_left sum (abs_nonneg _))
  have triangle (a b c d:ℝ):|a-d|≤|b-a|+|b-c|+|c-d|:=by
    rw [abs_sub_comm b a,←Real.dist_eq,←Real.dist_eq,←Real.dist_eq,←Real.dist_eq]
    exact dist_triangle4 a b c d
  let B:=signedTorusBudget k A ((b:ℝ)*(4:ℝ)^n)
  have before: |(siteLaw v).real (planeRoot c u)-(siteLaw p).real (planeRoot c u)|≤2*o+
        |(v:ℝ)-p| *(B*(s:ℝ)^(3/4-a)):=by
    have first:=cutoff v Set.right_mem_uIcc
    have last:=cutoff p Set.left_mem_uIcc
    apply (triangle _ ((quotientBits (Torus (2*N+1)) v).real (periodicRoot π₀ c u))
      ((quotientBits (Torus (2*N+1)) p).real (periodicRoot π₀ c u)) _).trans
    exact (add_le_add (add_le_add first interpolation) last).trans_eq (by dsimp only [B,a];ring)
  have s0:0<(s:ℝ):=by exact_mod_cast (show 0<s by omega)
  have pow:(s:ℝ)^a*(s:ℝ)^(3/4-a)=(s:ℝ)^(3/4:ℝ):=by rw [←Real.rpow_add s0];congr 1;ring
  have cancel:(s:ℝ)^a*(s:ℝ)^(-a)=1:=by rw [←Real.rpow_add s0,add_neg_cancel,Real.rpow_zero]
  apply (mul_le_mul_of_nonneg_left before (Real.rpow_nonneg s0.le a)).trans_eq
  dsimp only [o]
  calc _=2*A^(k+1)*((s:ℝ)^a*(s:ℝ)^(-a))*(1-q)^n+|(v:ℝ)-p| *B*((s:ℝ)^a*(s:ℝ)^(3/4-a)):=by ring
       _=_:=by rw [pow,cancel];ring

#print axioms many_tag_modulus
end KiwiLean.R404.Triangular.PeriodicPlateau