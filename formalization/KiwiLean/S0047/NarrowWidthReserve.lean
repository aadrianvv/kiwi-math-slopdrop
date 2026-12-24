import KiwiLean.S0047.NarrowShapeCapacity
import Mathlib.Tactic
/-! Width saturation need not bound the number of tall columns. The
large residual rows form a prefix-plus-tail of full rows of original width j.
Their exact area, and a cubic integer inequality, pay for every such row. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem twice_triangle (k:ℕ):2*demandPrefix k k=k*k+k:=by
  have P:=triangle_area k
  have Q:=prefix_closed (m:=k) (k:=k) (by omega)
  omega

theorem numerical_width_reserve {j m:ℕ} (jp:2≤j) (large:10≤m) (fit:2*j+1≤m):
    demandPrefix m m+j*(j-1)≤j*demandPrefix (m-j) (m-j):=by
  have P:=twice_triangle m
  have Q:=congrArg (j*·) (twice_triangle (m-j))
  by_cases small:j≤3
  · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le large
    have H:j=2 ∨ j=3:=by omega
    rcases H with rfl|rfl
    · rw [show 10+s-2=8+s by omega] at Q ⊢
      norm_num only at Q ⊢
      nlinarith only [P,Q,Nat.zero_le (s*s),Nat.zero_le s]
    · rw [show 10+s-3=7+s by omega] at Q ⊢
      norm_num only at Q ⊢
      nlinarith only [P,Q,Nat.zero_le (s*s),Nat.zero_le s]
  · obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4≤j)
    obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le fit
    rw [show 2*(4+u)+1+s-(4+u)=5+u+s by omega] at Q ⊢
    rw [show 4+u-1=3+u by omega]
    have R:0≤s^2*u+3*s^2+2*s*u^2+15*s*u+25*s+u^3+9*u^2+22*u+6:=Nat.zero_le _
    nlinarith only [P,Q,R]

theorem width_count_mass (μ:YoungDiagram) {j:ℕ} (height:j.choose 2+1≤μ.colLen 0)
    (long:(overflow μ j (j-1)).Nonempty):
    (j.choose 2+1+(overflow μ j (j-1)).card)*j≤μ.card:=by
  let s:Finset (Fin (μ.colLen 0)):=univ.filter (fun i=>i.val<j.choose 2+1)
  let W:=overflow μ j (j-1)
  have size:s.card=j.choose 2+1:=by
    rw [show s=(univ.filter (fun i:Fin (μ.colLen 0)=>i.val<j.choose 2+1)) from rfl,←Fintype.card_ofFinset]
    exact Fintype.card_fin_lt_of_le height
  obtain ⟨c,hc⟩:=long
  have C: j.choose 2<c.val ∧ j-1<μ.rowLen c.val:=(mem_filter.mp hc).2
  have disj:Disjoint s W:=by
    apply Finset.disjoint_left.mpr
    intro i hi hw
    have A:i.val<j.choose 2+1:=(mem_filter.mp hi).2
    have B:j.choose 2 < i.val:=(mem_filter.mp hw).2.1
    omega
  have slots (i:Fin (μ.colLen 0)) (hi:i∈s∪W):j≤μ.rowLen i.val:=by
    rcases mem_union.mp hi with a|b
    · have lt:i.val<j.choose 2+1:=(mem_filter.mp a).2
      have H:=μ.rowLen_anti i.val c.val (by omega)
      omega
    · have h:j-1<μ.rowLen i.val:=(mem_filter.mp b).2.2
      omega
  have E:(s∪W).card*j≤∑i:Fin (μ.colLen 0),μ.rowLen i.val:=by
    calc _=∑_i∈s∪W,j:=by simp
         _≤∑i∈s∪W,μ.rowLen i.val:=sum_le_sum slots
         _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  rw [card_union_of_disjoint disj,size,total_rows] at E
  exact E

theorem solid_width_rank (μ:YoungDiagram) {m j:ℕ} (jp:2≤j) (large:10≤m) (fit:2*j+1≤m)
    (degree:μ.card=demandPrefix m m) (width:μ.rowLen 0=j) (height:j.choose 2+1≤μ.colLen 0):
    demandPrefix m j≤∑i,min (residualHeight μ j i) (j-1):=by
  let W:=overflow μ j (j-1)
  have near:∀i∉W,residualHeight μ j i≤j-1:=by
    intro i hi
    have H:=μ.rowLen_anti 0 i.val (by omega)
    rw [width] at H
    have n:¬(j.choose 2 < i.val ∧ j-1<μ.rowLen i.val):=by simpa [W,overflow] using hi
    unfold residualHeight hookRemoved
    split_ifs <;> omega
  have cap(i:Fin (μ.colLen 0)):residualHeight μ j i≤j:=(Nat.sub_le _ _).trans ((μ.rowLen_anti 0 i.val (by omega)).trans_eq width)
  have D:=ranked_mass_excess (residualHeight μ j) W (t:=j-1) le_rfl cap near
  rw [show j-(j-1)=1 by omega,Nat.mul_one] at D
  have total:=residual_area μ (by omega:0<j) width.ge height
  have chain:=concat_demand m j (m-j)
  have tail:(∑i:Fin (m-j),(m-(j+i.val)))=demandPrefix (m-j) (m-j):=by
    apply sum_congr rfl;intro i _;omega
  rw [show j+(m-j)=m by omega,tail] at chain
  have T:W.card + (j.choose 2+j) ≤ demandPrefix (m-j) (m-j):=by
    by_cases long:W.Nonempty
    · have M:=width_count_mass μ height long
      have Q:=numerical_width_reserve jp large fit
      have E:(W.card+(j.choose 2+j))*j=(j.choose 2+1+W.card)*j+j*(j-1):=by
        have h:j-1+1=j:=by omega
        have J:=congrArg (·*j) h
        nlinarith only [J]
      apply Nat.le_of_mul_le_mul_right _ (by omega:0<j)
      rw [E,Nat.mul_comm (demandPrefix (m-j) (m-j)) j]
      exact (Nat.add_le_add_right (M.trans_eq degree) _).trans Q
    · rw [not_nonempty_iff_eq_empty.mp long,card_empty,zero_add,←triangle_area]
      have h:j≤m-j:=by omega
      have H:=Nat.choose_le_choose 2 h
      rw [triangle_area,triangle_area]
      omega
  rw [degree] at total
  change demandPrefix m j+demandPrefix (m-j) (m-j)=demandPrefix m m at chain
  omega
#print axioms solid_width_rank
end
end KiwiLean.S0047.NarrowGate
