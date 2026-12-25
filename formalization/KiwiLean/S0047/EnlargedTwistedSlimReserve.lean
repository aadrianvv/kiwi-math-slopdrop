import KiwiLean.S0047.EnlargedColumnLoads
import KiwiLean.S0047.LargeWitness
/-! For every fixed-width target with width 2 through 5, use the actual
index window to pay the whole short arm in distinct residual columns. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Shape Finset
open scoped BigOperators

theorem slim_area_budget {m r:ℕ} (hm:22≤m) (R:2*r≤3*m+4):
    5*(r+2)≤(staircase m).card+2*r ∧
    2*(2*m-1+r)≤(staircase m).card+r-3 ∧
    5*(m+r/2+r%2)≤(staircase m).card+r-3:=by
  rw [staircase_card]
  have h:22*m≤(m+1)*m:=Nat.mul_le_mul_right m (by omega)
  rw [Nat.mul_comm (m+1) m] at h
  omega

lemma sum_le_slot_bound (K:ℕ) : ∀xs:List ℕ, (∀x∈xs,x≤K)→xs.sum≤xs.length*K
 | [],_=>by simp
 | x::xs,A=>by
   have h:=A x (by simp)
   have h':=sum_le_slot_bound K xs fun v e=>A v (List.mem_cons_of_mem _ e)
   simp only [List.sum_cons,List.length_cons,Nat.succ_mul];omega

theorem slim_slot_count {m r:ℕ} (μ:YoungDiagram) (hm:22≤m) (R:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r) (width:μ.rowLen 0≤5):
    r+2≤μ.rowLens.length:=by
  have B:=sum_le_slot_bound 5 μ.rowLens fun x hx=>by
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp hx
    rw [YoungDiagram.get_rowLens] at eq
    exact eq ▸ ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans width)
  have A:=(slim_area_budget hm R).1
  rw [YoungDiagram.sum_rowLens_eq_card,area] at B
  omega

def slimShort {w:ℕ} (r:ℕ) (j:Fin w):ℕ:=if j.val<r then 1 else 0
def slimBottom {w:ℕ} (a b r:ℕ):Fin (w+2)→ℕ:=Fin.cases a (Fin.cases b (slimShort r))

lemma slim_short_mass {r w:ℕ} (rfit:r≤w):(∑j:Fin w,slimShort r j)=r:=by
  calc (∑j:Fin w,slimShort r j)=(univ.filter (fun j:Fin w=>j.val<r)).card:=
         (Finset.card_filter _ _).symm
       _=Fintype.card {i:Fin w // i.val<r}:= (Fintype.card_of_subtype _ (fun j=>by simp)).symm
       _=r:=Fintype.card_fin_lt_of_le rfit

theorem slim_bottom_split {r w:ℕ} (rfit:r≤w) (a b:ℕ) :
    layout (slimBottom (w:=w) a b r)=hAdd (columnShape [a,b]) (rect 1 r):=by
  have E:layout (slimShort (w:=w) r)=rect 1 r:=by
    rw [layout_ones _ (fun j=>by unfold slimShort;split_ifs <;>omega),slim_short_mass rfit]
  rw [←E]
  apply eq_of_rows;intro i
  simp only [layout,slimBottom,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,
    columnShape_rowLen,hAdd_row,List.countP_cons,List.countP_nil,decide_eq_true_eq]
  simp only [Nat.zero_add,Nat.add_assoc,Nat.add_comm]

lemma slim_bottom_fit {w:ℕ} (r a b x y:ℕ) (tail:Fin w→ℕ)
    (aFit:a≤x) (bFit:b≤y) (tailpos:∀j,0<tail j):
    ∀j,slimBottom a b r j≤Fin.cases x (Fin.cases y tail) j:=by
  intro j
  refine Fin.cases aFit (fun j=>Fin.cases bFit (fun k=>?_) j) j
  change slimShort r k≤tail k
  unfold slimShort
  have P:=tailpos k
  split_ifs <;>omega

#print axioms slim_slot_count
#print axioms slim_bottom_split
end
end KiwiLean.S0047.ColumnLR
