import KiwiLean.R404.Dec23DefectDyadicPrice
import KiwiLean.R404.Dec23GlobalFourGates
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal MeasureTheory
open scoped Classical ENNReal BigOperators

theorem cap_reads {x:Site}{t a b:ℕ}(J:Finset ℕ)(u v:ℕ→ℕ)(bt:b≤t)(bound:∀j∈J,u j≤t):
    ReadsSites (boxAround x t) (shellCap x t a b J u v):=by
  have move {w z:Config}(agree:∀y∈boxAround x t,w y=z y)
      (h:w∈shellCap x t a b J u v):z∈shellCap x t a b J u v:=by
    have pay(k r s:ℕ)(st:s≤t):w∈phaseEvent k x r s→z∈phaseEvent k x r s:=
      (shell_reads k x r s w z (fun y hy=>agree y ((show latticeDist x y≤s from hy.1).trans st))).mp
    rcases h with (yes|yes)|joined
    · exact Or.inl (Or.inl (pay 4 a t le_rfl yes))
    · exact Or.inl (Or.inr (pay 2 3 b bt yes))
    · obtain ⟨j,Jj⟩:=mem_iUnion.mp joined
      obtain ⟨hj,white,black⟩:=mem_iUnion.mp Jj
      exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,pay 2 3 (u j) (bound j hj) white,pay 4 (v j) t le_rfl black⟩⟩)
  intro w z same
  exact ⟨move same,move (fun y hy=>(same y hy).symm)⟩

theorem gated_local_price {c:Site}{T t u s:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)
    (u1:1≤u)(uT:u<T)(s2:2≤s)(sT:s≤T)(inner:u+t<latticeDist c x.val)
    (outer:latticeDist c x.val+t<s){L:Set Config}
    (cap:positiveFlag c T x⊆L)(read:ReadsSites (boxAround x.val t) L):
    (siteLaw p).real (positiveFlag c T x)≤
      (siteLaw p).real {w|FourBox w c u}*(siteLaw p).real L*phaseCost p 2 c s T:=by
  have middle:Disjoint (boxAround x.val t) (boxAround c T∩(boxAround c (s-1))ᶜ):=by
    apply disjoint_left.mpr
    intro y inY out
    apply out.2
    exact (latticeDist_triangle c x.val y).trans (by have d:latticeDist x.val y≤t:=inY;omega)
  have last:Disjoint (boxAround c u) (boxAround c T∩(boxAround c (s-1))ᶜ):=by
    apply disjoint_left.mpr
    intro y inY out
    exact out.2 ((show latticeDist c y≤u from inY).trans (by omega))
  let I:Set Config:={w|FourBox w c u}
  let O:=phaseEvent 2 c s T
  have contains:positiveFlag c T x⊆(I∩L)∩O:=fun _ hw=>
    ⟨⟨inner_gate hw.1 u1 uT (by omega),cap hw⟩,outer_gate hw.1 s2 sT (by omega)⟩
  apply (measureReal_mono contains (measure_ne_top (siteLaw p) _)).trans_eq
  exact measureReal_inter_three_of_reads p (finite_boxAround c u) (finite_boxAround x.val t)
    ((finite_boxAround c T).subset inter_subset_left) (box_disjoint' inner) last middle (reads_fourBox c u) read (shell_reads 2 c s T)

theorem gated_dyadic_pivot {c:Site}{T u s:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)(J:ℕ)
    (room:boxAround x.val (2^(J+3)+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (2^(J+3)+1)) (boxAround c 1∪{y|latticeDist c y=T}))
    (u1:1≤u)(uT:u<T)(s2:2≤s)(sT:s≤T)(inner:u+2^(J+3)<latticeDist c x.val)
    (outer:latticeDist c x.val+2^(J+3)<s):
    (siteLaw p).real (positiveFlag c T x)≤(siteLaw p).real {w|FourBox w c u}*
      (phaseCost p 4 x.val 4 (2^(J+3))+phaseCost p 2 x.val 3 (2^(J+2)-1)+
      ∑j∈Finset.Ico 2 (J+2),phaseCost p 2 x.val 3 (2^j-1)*phaseCost p 4 x.val (2^(j+1)) (2^(J+3)))*
      phaseCost p 2 c s T:=by
  let R:=Finset.Ico 2 (J+2)
  let A(j:ℕ):=2^j-1
  let B(j:ℕ):=2^(j+1)
  obtain ⟨up,lower,out,windows,grid⟩:=dyadic_partition J
  have cap:=flag_subset_cap x room away (by decide:3≤4) up lower out R A B windows grid
  have reader:=cap_reads (x:=x.val) (a:=4) R A B out (fun j hj=>(windows j hj).2.1.le.trans (windows j hj).2.2)
  have cost:=cap_cost p x.val (2^(J+3)) 4 (2^(J+2)-1) R A B (fun j hj=>(windows j hj).2.1)
  apply (gated_local_price x p u1 uT s2 sT inner outer cap reader).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost measureReal_nonneg) measureReal_nonneg

#print axioms gated_local_price
#print axioms gated_dyadic_pivot
end KiwiLean.R404.Triangular.ArmMenger