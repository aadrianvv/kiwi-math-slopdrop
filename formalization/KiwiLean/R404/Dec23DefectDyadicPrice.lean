import KiwiLean.R404.Dec23DefectScaleSplit
import KiwiLean.R404.Dec23ArmPriceReads
import Mathlib.Data.Nat.Log
/-! Product cost of a physical unordered positive four-arm pivot. Only the
scale of its exceptional vertex is summed; no site-count multiplicity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal MeasureTheory
open scoped Classical ENNReal BigOperators

def phaseEvent (k:ℕ)(x:Site)(s t:ℕ):Set Config:={w|shellArms k w x s t}
def phaseCost (p:Icc (0:ℝ) 1)(k:ℕ)(x:Site)(s t:ℕ):ℝ:=(siteLaw p).real (phaseEvent k x s t)

theorem shell_reads (k:ℕ)(x:Site)(s t:ℕ):
    ReadsSites (boxAround x t∩(boxAround x (s-1))ᶜ) (phaseEvent k x s t):=by
  have move {a b:Config}(h:∀q∈boxAround x t∩(boxAround x (s-1))ᶜ,a q=b q):
      shellArms k a x s t→shellArms k b x s t:=by
    rintro ⟨W⟩
    refine ⟨{W with colored:=?_}⟩
    rintro (i|i) q hq
    · have e:=W.colored (Sum.inl i) hq
      exact ⟨⟨(h q ⟨e.2,e.1.2⟩).symm.trans e.1.1,e.1.2⟩,e.2⟩
    · have e:=W.colored (Sum.inr i) hq
      exact ⟨⟨(h q ⟨e.2,e.1.2⟩).symm.trans e.1.1,e.1.2⟩,e.2⟩
  intro a b same
  exact ⟨move same,move (fun q hq=>(same q hq).symm)⟩

theorem separate_shells (p:Icc (0:ℝ) 1)(x:Site){k l a b s t:ℕ}(gap:b<s):
    (siteLaw p).real (phaseEvent k x a b∩phaseEvent l x s t)=phaseCost p k x a b * phaseCost p l x s t:=by
  apply measureReal_inter_of_reads p ((finite_boxAround x b).subset inter_subset_left) ((finite_boxAround x t).subset inter_subset_left) _ (shell_reads k x a b) (shell_reads l x s t)
  exact disjoint_left.mpr fun y hy hz=>hz.2 ((show latticeDist x y≤b from hy.1).trans (by omega))

def positiveFlag (c:Site)(T:ℕ)(x:Board c T):Set Config:=
  {w|FourBox (update w x.val true) c T ∧ ¬FourBox (update w x.val false) c T}

def shellCap (x:Site)(t a b:ℕ)(J:Finset ℕ)(u v:ℕ→ℕ):Set Config:=
  (phaseEvent 4 x a t∪phaseEvent 2 x 3 b)∪⋃j∈J,(phaseEvent 2 x 3 (u j)∩phaseEvent 4 x (v j) t)

theorem flag_subset_cap {c:Site}{T t:ℕ}(x:Board c T)
    (room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T}))
    {a b:ℕ}(a3:3≤a)(atop:a≤t)(b3:3≤b)(bt:b≤t)
    (J:Finset ℕ)(u v:ℕ→ℕ)
    (windows:∀j∈J,3≤u j ∧ u j<v j ∧ v j≤t)
    (grid:∀d:ℕ,d≤a-1 ∨ b<d ∨ ∃j∈J,u j<d ∧ d≤v j-1):
    positiveFlag c T x⊆shellCap x.val t a b J u v:=by
  let A:=phaseEvent 4 x.val a t
  let B:=phaseEvent 2 x.val 3 b
  let middle(j:ℕ):=phaseEvent 2 x.val 3 (u j)∩phaseEvent 4 x.val (v j) t
  have cap:positiveFlag c T x⊆(A∪B)∪⋃j∈J,middle j:=by
    intro w h
    obtain ⟨Z,card,_,_,fac⟩:=spatial_classification x h.1 h.2
    have low (s r:ℕ)(s3:3≤s)(sr:s≤r)(rt:r≤t):=
      fac s r s3 sr (fun z hz=>room ((show latticeDist x.val z≤r+1 from hz).trans (by omega)))
        (away.mono_left (fun z hz=>(show latticeDist x.val z≤r+1 from hz).trans (by omega)))
    have near {d:ℕ}(h:∀y∈Z,latticeDist x.val y.val≤d):Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val d:=by
      rintro _ ⟨y,hy,rfl⟩;exact h y hy
    have far {d:ℕ}(h:∀y∈Z,d<latticeDist x.val y.val):Disjoint (boxAround x.val d) (Subtype.val '' (Z:Set (Board c T))):=by
      apply disjoint_left.mpr
      rintro _ inc ⟨y,hy,rfl⟩
      exact (not_le_of_gt (h y hy)) inc
    by_cases empty:Z=∅
    · exact Or.inl (Or.inr ((low 3 b (by decide) b3 bt).1 (far (by simp [empty]))))
    obtain ⟨z,mem⟩:=Finset.nonempty_iff_ne_empty.mpr empty
    have same(y:Board c T)(hy:y∈Z):y=z:=Finset.card_le_one.mp card y hy z mem
    rcases grid (latticeDist x.val z.val) with small|large|⟨j,hj,inr,outr⟩
    · exact Or.inl (Or.inl ((low a t a3 atop le_rfl).2 (near (fun y hy=>by simpa only [same y hy] using small))))
    · exact Or.inl (Or.inr ((low 3 b (by decide) b3 bt).1 (far (fun y hy=>by simpa only [same y hy] using large))))
    · obtain ⟨uj,gap,vt⟩:=windows j hj
      exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,
        ⟨(low 3 (u j) (by decide) uj (gap.le.trans vt)).1 (far (fun y hy=>by simpa only [same y hy] using inr)),
        (low (v j) t (by omega) vt le_rfl).2 (near (fun y hy=>by simpa only [same y hy] using outr))⟩⟩⟩)
  exact cap

theorem cap_cost (p:Icc (0:ℝ) 1)(x:Site) (t a b:ℕ)(J:Finset ℕ)(u v:ℕ→ℕ)(gaps:∀j∈J,u j<v j):
    (siteLaw p).real (shellCap x t a b J u v)≤phaseCost p 4 x a t+phaseCost p 2 x 3 b+
      ∑j∈J,phaseCost p 2 x 3 (u j)*phaseCost p 4 x (v j) t:=by
  let A:=phaseEvent 4 x a t
  let B:=phaseEvent 2 x 3 b
  let middle(j:ℕ):=phaseEvent 2 x 3 (u j)∩phaseEvent 4 x (v j) t
  let μ:=siteLaw p
  apply (measureReal_union_le _ _).trans
  have sum:=measureReal_biUnion_finset_le (μ:=μ) J middle
  apply add_le_add (measureReal_union_le A B) (sum.trans_eq ?_)
  exact Finset.sum_congr rfl fun j hj=>separate_shells p x (gaps j hj)

theorem scale_only_pivot_price {c:Site}{T t:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)
    (room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T}))
    {a b:ℕ}(a3:3≤a)(atop:a≤t)(b3:3≤b)(bt:b≤t)
    (J:Finset ℕ)(u v:ℕ→ℕ)
    (windows:∀j∈J,3≤u j ∧ u j<v j ∧ v j≤t)
    (grid:∀d:ℕ,d≤a-1 ∨ b<d ∨ ∃j∈J,u j<d ∧ d≤v j-1):
    (siteLaw p).real (positiveFlag c T x)≤phaseCost p 4 x.val a t+phaseCost p 2 x.val 3 b+
      ∑j∈J,phaseCost p 2 x.val 3 (u j)*phaseCost p 4 x.val (v j) t:=by
  exact (measureReal_mono (flag_subset_cap x room away a3 atop b3 bt J u v windows grid) (measure_ne_top (siteLaw p) _)).trans
    (cap_cost p x.val t a b J u v (fun j hj=>(windows j hj).2.1))

theorem dyadic_partition (J:ℕ):
    4≤2^(J+3) ∧ 3≤2^(J+2)-1 ∧ 2^(J+2)-1≤2^(J+3) ∧
    (∀j∈Finset.Ico 2 (J+2),3≤2^j-1 ∧ 2^j-1<2^(j+1) ∧ 2^(j+1)≤2^(J+3)) ∧
    (∀d:ℕ,d≤4-1 ∨ 2^(J+2)-1<d ∨ ∃j∈Finset.Ico 2 (J+2),2^j-1<d ∧ d≤2^(j+1)-1):=by
  let pow(k:ℕ):ℕ:=2^k
  have mono {k l:ℕ}(kl:k≤l):pow k≤pow l:=Nat.pow_le_pow_right (by decide:(0:ℕ)<2) kl
  have four:4≤pow (J+2):=mono (show 2≤J+2 by omega)
  have upto:pow (J+2)≤pow (J+3):=mono (by omega)
  have lo:3≤2^(J+2)-1:=by change 3≤pow (J+2)-1;omega
  have high:2^(J+2)-1≤2^(J+3):=by change pow (J+2)-1≤pow (J+3);omega
  refine ⟨four.trans upto,lo,high,?_,?_⟩
  · intro j hj
    obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp hj
    have a4:4≤2^j:=mono lo
    exact ⟨by omega,by rw [pow_succ];omega,mono (by omega)⟩
  · intro d
    by_cases low:d≤4-1
    · exact Or.inl low
    by_cases high:pow (J+2)-1<d
    · exact Or.inr (Or.inl high)
    have dp:d≠0:=by omega
    let j:=Nat.log 2 d
    have jl:2≤j:=(Nat.le_log_iff_pow_le (by decide) dp).mpr (by omega)
    have ju:j<J+2:=(Nat.log_lt_iff_lt_pow (by decide) dp).mpr (by change d<pow (J+2);omega)
    have l:2^j≤d:=Nat.pow_log_le_self _ dp
    have r:d<2^(j+1):=Nat.lt_pow_succ_log_self (by decide) _
    exact Or.inr (Or.inr ⟨j,Finset.mem_Ico.mpr ⟨jl,ju⟩,by omega,by omega⟩)

theorem dyadic_pivot_price {c:Site}{T:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)(J:ℕ)
    (room:boxAround x.val (2^(J+3)+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (2^(J+3)+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    (siteLaw p).real (positiveFlag c T x)≤phaseCost p 4 x.val 4 (2^(J+3))+
      phaseCost p 2 x.val 3 (2^(J+2)-1)+
      ∑j∈Finset.Ico 2 (J+2),phaseCost p 2 x.val 3 (2^j-1)*phaseCost p 4 x.val (2^(j+1)) (2^(J+3)):=by
  obtain ⟨up,lower,outer,range,grid⟩:=dyadic_partition J
  exact scale_only_pivot_price x p room away (by decide) up lower outer
      (Finset.Ico 2 (J+2)) (fun j=>2^j-1) (fun j=>2^(j+1)) range grid

#print axioms separate_shells
#print axioms scale_only_pivot_price
#print axioms dyadic_pivot_price
end KiwiLean.R404.Triangular.ArmMenger