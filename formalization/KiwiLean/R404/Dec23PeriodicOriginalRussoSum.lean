import KiwiLean.R404.Dec23PeriodicActualSiteWeights
import KiwiLean.R404.Dec23PeriodicTaggedRadial
/-! Full finite *periodic* Russo estimate for a separated system of
physical tags. With k+1 tags the influence sum is O_{N/s,k}(s^(3/4−(k+1)5/48)).
It holds on the actual finite Bernoulli lattice, not a weighted surrogate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Finset MeasureTheory Real Pivotal ArmMenger
open scoped ENNReal Classical BigOperators

theorem finite_tag_partition {α ι:Type*}[Fintype ι][Nonempty ι](D:Finset α)(f:α→ℝ)(P:ι→α→Prop)[∀j,DecidablePred (P j)]
    {F C:ℝ}(far:∀E:Finset α,E⊆D→(∀x∈E,∀j,¬P j x)→(∑x∈E,f x)≤F)
    (inner:∀j:ι,∀E:Finset α,E⊆D→(∀x∈E,P j x)→(∑x∈E,f x)≤C):
    (∑x∈D,f x)≤F+(Fintype.card ι:ℝ)*C:=by
  let near (x:α):Prop:=∃j,P j x
  let E:=D.filter near
  let a (x:α):ι:=if h:near x then Classical.choose h else Classical.ofNonempty
  have asg (x:α)(h:near x):P (a x) x:=by simp only [a,dite_eq_left h];exact Classical.choose_spec h
  have ff:=far (D.filter fun x=>¬near x) (Finset.filter_subset _ _) (fun x hx j hj=>(Finset.mem_filter.mp hx).2 ⟨j,hj⟩)
  have each (j:ι):∑x∈E.filter (fun x=>a x=j),f x≤C:=by
    apply inner j _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    intro x hx
    obtain ⟨he,hj⟩:=Finset.mem_filter.mp hx
    exact hj ▸ asg x (Finset.mem_filter.mp (show x∈D.filter near from he)).2
  have summed:=Finset.sum_le_sum (s:=Finset.univ) (fun j (_:j∈Finset.univ)=>each j)
  rw [Finset.sum_fiberwise_of_maps_to (fun x (_:x∈E)=>Finset.mem_univ (a x)) f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at summed
  have join:=Finset.sum_filter_add_sum_filter_not D near f
  change (∑x∈E,f x)+(∑x∈D.filter (fun x=>¬near x),f x)=∑x∈D,f x at join
  linarith only [ff,summed,join]

def cropFactor (k:ℕ):ℝ:=(4:ℝ)^((k:ℝ)*armExponent)*(4:ℝ)^(3/4-((k:ℝ)+1)*armExponent)
def signedTorusBudget (k:ℕ)(A U:ℝ):ℝ:=(2*U+1)^2*farConstant A k+((k:ℝ)+1)*(closeConstant A k*(radialBudget (65/48))*cropFactor k)

theorem genuine_periodic_pivotal_sum {ι:Type*}[Fintype ι][Nonempty ι]{N s:ℕ}{c:Site}{u:ι→Site}(G:TaggedLayout N s c u)
    (p:Icc (0:ℝ) 1)(v:ι→ι)(foreign:∀j,j≠v j){A R U:ℝ}(A1:1≤A)(cap:TagPrices p R A)(fit:(s:ℝ)≤R)(comp:(N:ℝ)≤U*(s:ℝ))
    {k:ℕ}(num:Fintype.card ι=k+1):
    (∑q:Torus (2*N+1),(quotientBits (Torus (2*N+1)) p).real (togetherFlag (modProjection (2*N+1)) u q))≤
        signedTorusBudget k A U*(s:ℝ)^(3/4-((k:ℝ)+1)*armExponent):=by
  let D:Finset Site:=(finite_boxAround c N).toFinset
  let ar:=armExponent
  let h:=3/4-((k:ℝ)+1)*ar
  let f:=TaggedLayout.price N u p
  let α:=closeConstant A k
  let β:=farConstant A k
  have sp:=G.scale
  have spos:0<(s:ℝ):=by exact_mod_cast (show 0<s by omega)
  have s1:1≤(s:ℝ):=by exact_mod_cast (show 1≤s by omega)
  have A0:=zero_le_one.trans A1
  have α0:0≤α:=by unfold α closeConstant;positivity
  have β0:0≤β:=by unfold β farConstant;positivity
  have shape (x:Site):x∈D ↔ x∈boxAround c N:=Set.Finite.mem_toFinset _
  let : Fintype (boxAround c N):=(finite_boxAround c N).fintype
  let g (q:Torus (2*N+1)):ℝ:=(quotientBits (Torus (2*N+1)) p).real (togetherFlag (modProjection (2*N+1)) u q)
  have cast:(∑q,g q)=∑x∈D,f x:=by
    calc _=∑x:boxAround c N,g (fundamentalEquiv N c x):=(Equiv.sum_comp (fundamentalEquiv N c) g).symm
         _=_:=(Finset.sum_subtype D shape f).symm
  change (∑q,g q)≤_
  rw [cast]
  have pay:=finite_tag_partition D f (fun j x=>latticeDist x (u j)≤4*s) (F:=((2*U+1)^2*β)*(s:ℝ)^h)
     (C:=(α*radialBudget (65/48)*cropFactor k)*(s:ℝ)^h) (by
       intro E sub w
       have area:(E.card:ℝ)≤(2*U+1)^2*(s:ℝ)^2:=by
         have raw:=Set.ncard_le_ncard (show (E:Set Site)⊆boxAround c N from fun x hx=>(shape x).mp (sub hx)) (finite_boxAround c N)
         rw [Set.ncard_coe_finset,ncard_boxAround] at raw
         have pen:(E.card:ℝ)≤(2*(N:ℝ)+1)^2:=by exact_mod_cast raw
         have bound:2*(N:ℝ)+1≤(2*U+1)*(s:ℝ):=by linarith only [comp,s1]
         exact (pen.trans (pow_le_pow_left₀ (by positivity) bound 2)).trans_eq (mul_pow ..)
       exact far_tag_sum E (by omega:0<s) β0 area k f (fun x hx=>by
         simpa only [f,β,armExponent,neg_mul] using G.far_priced x ((shape _).mp (sub hx)) p v foreign
           (fun j=>Nat.lt_of_not_ge (w x hx j)) cap fit A1 num)) (by
       intro j E sub w
       have incl:(E:Set Site)⊆boxAround (u j) (4*s):=by
          intro x hx
          change latticeDist (u j) x≤4*s
          rw [latticeDist_comm];exact w x hx
       let C:=α*(4:ℝ)^((k:ℝ)*ar)
       have zeroC:0≤C:=mul_nonneg α0 (by positivity)
       have equal:(C*((4*s:ℕ):ℝ)^(-((k:ℝ)*ar)))=α*(s:ℝ)^(-((k:ℝ)*ar)):=by
         rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num:0≤(4:ℝ)) spos.le]
         dsimp only [C]
         rw [mul_assoc,←mul_assoc ((4:ℝ)^_),←Real.rpow_add (by norm_num:0<(4:ℝ)),add_neg_cancel,Real.rpow_zero,one_mul]
       have H:=single_tag_sum E (u j) (by omega:0<4*s) incl zeroC k f (fun x hx=>by
         have localBound:=G.close_priced x ((shape _).mp (sub hx)) p v foreign j (w x hx) cap fit A1 num
         change f x≤(C*((4*s:ℕ):ℝ)^(-((k:ℝ)*ar)))*_
         rw [equal];exact localBound)
       apply H.trans_eq
       rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num:0≤(4:ℝ)) spos.le]
       dsimp only [C,cropFactor,h,ar,armExponent];ring)
  rw [num,Nat.cast_add,Nat.cast_one] at pay
  apply pay.trans_eq
  dsimp only [α,β,h,ar,signedTorusBudget];ring

#print axioms genuine_periodic_pivotal_sum
end KiwiLean.R404.Triangular.PeriodicPlateau