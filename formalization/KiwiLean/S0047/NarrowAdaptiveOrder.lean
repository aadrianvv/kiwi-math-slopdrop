import KiwiLean.S0047.NarrowShapeCapacity
import Mathlib.Tactic
/-! The integer hook index used in the narrow proof is actually chosen.
The height, width, second-row and binomial alternatives are consequences
of maximality, not side conditions on the target shape. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

def admissibleOrder (m w v H j:ℕ):Prop:=
  2≤j ∧ j≤w ∧ j+v≤m ∧ j.choose 2<H ∧ (j-1).choose 2<m ∧ ((m=11 ∨ m=12)→j≤5)

theorem twice_choose_formula (k:ℕ):2*k.choose 2+k=k*k:=by
  have P:=triangle_area k
  have Q:=prefix_closed (m:=k) (k:=k) (by omega)
  omega

theorem admissible_fits {m w v H j:ℕ} (hm:10≤m) (a:admissibleOrder m w v H j):2*j≤m:=by
  obtain ⟨jp,_,_,_,prev,tiny⟩:=a
  by_cases small:j≤5
  · omega
  by_cases e:j=6
  · subst j
    have q:10<m:=prev
    by_cases mm:m=11
    · have h:=tiny (Or.inl mm);omega
    · omega
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (by omega:7≤j)
  have F:=twice_choose_formula (7+s-1)
  rw [show 7+s-1=6+s by omega] at F prev
  nlinarith only [prev,F,Nat.zero_le (s*s),Nat.zero_le s]

theorem rising_binomial (j:ℕ):(j+1).choose 2=j.choose 2+j:=by
  rw [Nat.choose_succ_succ j 1,Nat.choose_one_right,Nat.add_comm]

theorem actual_order {w v H m:ℕ} (hm:10≤m) (w2:2≤w) (m2:v+2≤m) (H2:2≤H):
    ∃j,admissibleOrder m w v H j ∧ 2*j≤m ∧ j.choose 2<m+j ∧
       (j=w ∨ j+v=m ∨ H≤j.choose 2+j+1 ∨ m≤j.choose 2 ∨ ((m=11 ∨ m=12) ∧ j=5)):=by
  classical
  let S:Finset ℕ:=(range (m+1)).filter (admissibleOrder m w v H)
  have two:2∈S:=by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega),by
      refine ⟨by decide,w2,by omega,?_,?_,by omega⟩
      · change 1<H;omega
      · change 0<m;omega⟩
  let j:=S.max' ⟨2,two⟩
  have A:admissibleOrder m w v H j:=(mem_filter.mp (max'_mem S ⟨2,two⟩)).2
  have copy:=A
  obtain ⟨jp,ww,mm,hh,prev,tiny⟩:=copy
  have C:j.choose 2=(j-1).choose 2+(j-1):=by
    have V:=rising_binomial (j-1);rwa [show j-1+1=j by omega] at V
  refine ⟨j,A,admissible_fits hm A,by omega,?_⟩
  by_contra! no
  have Hplus:admissibleOrder m w v H (j+1):=by
    refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
    · rw [rising_binomial];omega
    · simpa only [Nat.add_sub_cancel] using no.2.2.2.1
    · intro little
      have small:=tiny little
      have neq:=no.2.2.2.2 little
      omega
  have nxt:j+1∈S:=mem_filter.mpr ⟨mem_range.mpr (by omega),Hplus⟩
  have absurd:=le_max' S (j+1) nxt
  change j+1≤j at absurd;omega

theorem narrow_four_present (μ:YoungDiagram) {m:ℕ} (hm:10≤m)
    (degree:μ.card=demandPrefix m m) (width:μ.rowLen 0≤m-1)
    (s4:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1):
    4≤μ.colLen 0 ∧ μ.rowLen 1+2≤m:=by
  have A:(∑i:Fin (μ.colLen 0),μ.rowLen i.val)≤∑_i:Fin (μ.colLen 0),(m-1):=
    sum_le_sum fun (i:Fin (μ.colLen 0)) _=>(μ.rowLen_anti 0 i.val (by omega)).trans width
  rw [total_rows,degree] at A
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at A
  have H:4≤μ.colLen 0:=by
    by_contra! no
    have B:=Nat.mul_le_mul_right (m-1) (show μ.colLen 0≤3 by omega)
    have C:=prefix_closed (m:=m) (k:=m) (by omega)
    have D:=triangle_area m
    have V:=Nat.mul_le_mul_right m hm
    nlinarith only [A,B,C,D,V,show m-1+1=m by omega,hm]
  have third:(2,0)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have fourth:(3,0)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have X:=YoungDiagram.mem_iff_lt_rowLen.mp third;have Y:=YoungDiagram.mem_iff_lt_rowLen.mp fourth
  have B:=μ.rowLen_anti 0 1 (by decide)
  exact ⟨H,by omega⟩
#print axioms actual_order
#print axioms narrow_four_present
end
end KiwiLean.S0047.NarrowGate
