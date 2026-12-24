import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
import OAI.RepresentationTheory.UniversalSquare.Specht.ZeroColumns

/-! A constructive columnwise LR step. Heights from an actual allocation
need not be sorted in the same order within the two packets. Each old
column (a,b) contributes the consecutive letters 0,...,b-1 in rows
a,...,a+b-1; sorting each row gives a genuine lattice skew tableau. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns TauCeti Finset
open scoped Classical

def atom (a b i k:ℕ):ℕ:=if i=a+k ∧ k<b then 1 else 0

def row : List (ℕ×ℕ)→ℕ→ℕ→ℕ
 | [],_,_=>0
 | (a,b)::L,i,k=>atom a b i k+row L i k

def inn (L:List (ℕ×ℕ)):=columnShape (L.map Prod.fst)
def out (L:List (ℕ×ℕ)):=columnShape (L.map (fun x=>x.1+x.2))
def wt (L:List (ℕ×ℕ)):=columnShape (L.map Prod.snd)

lemma across (a b i x:ℕ): (∑k∈range x,atom a b i k) = (if a ≤ i ∧ i - a < b ∧ i - a < x then 1 else 0) := by
  by_cases h : a ≤ i ∧ i - a < b
  · have H (k:ℕ):atom a b i k=(if k=i-a then 1 else 0):=by
      unfold atom;split_ifs <;>omega
    simp only [H,sum_ite_eq',mem_range];split_ifs <;>omega
  · have H (k:ℕ):atom a b i k=0:=by unfold atom;split_ifs <;>omega
    simp only [H,sum_const_zero];split_ifs <;>omega

lemma down (a b k x:ℕ):(∑i∈range x,atom a b i k)=if k<b ∧ a+k<x then 1 else 0:=by
  by_cases h:k<b <;> simp [atom,h,Finset.sum_ite_eq',and_comm]

lemma inn_cons (a b:ℕ) (L:List (ℕ×ℕ)) (i:ℕ):
    (inn ((a,b)::L)).rowLen i=(if i<a then 1 else 0)+(inn L).rowLen i:=by
  simp only [inn,List.map_cons,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
  split_ifs <;>omega
lemma out_cons (a b:ℕ) (L:List (ℕ×ℕ)) (i:ℕ):
    (out ((a,b)::L)).rowLen i=(if i<a+b then 1 else 0)+(out L).rowLen i:=by
  simp only [out,List.map_cons,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
  split_ifs <;>omega
lemma wt_cons (a b:ℕ) (L:List (ℕ×ℕ)) (i:ℕ):
    (wt ((a,b)::L)).rowLen i=(if i<b then 1 else 0)+(wt L).rowLen i:=by
  simp only [wt,List.map_cons,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
  split_ifs <;>omega

lemma contains (L:List (ℕ×ℕ)) : inn L≤out L:=by
  apply YoungDiagram.le_of_forall_rowLen_le;intro i
  induction L with
  | nil=>rfl
  | cons p L ih=>rcases p with ⟨a,b⟩;rw [inn_cons,out_cons];split_ifs <;>omega

lemma lengths (L:List (ℕ×ℕ)) (K:ℕ) (each:∀p∈L,p.2≤K) (i:ℕ):
    (inn L).rowLen i+(∑k∈range K,row L i k)=(out L).rowLen i:=by
  induction L with
  | nil=>simp [inn,out,row,columnShape_rowLen]
  | cons p L ih=>
    rcases p with ⟨a,b⟩;have B:=each (a,b) (by simp);have I:=ih (fun p h=>each p (List.mem_cons_of_mem _ h))
    simp only [inn_cons,out_cons,row,sum_add_distrib,across];split_ifs <;>omega

lemma column_strict (L:List (ℕ×ℕ)) (i x:ℕ):
    (inn L).rowLen (i+1)+(∑k∈range (x+1),row L (i+1) k)≤(inn L).rowLen i+(∑k∈range x,row L i k):=by
  induction L with
  | nil=>simp [inn,row,columnShape_rowLen]
  | cons p L ih=>
    rcases p with ⟨a,b⟩
    simp only [inn_cons,row,sum_add_distrib,across];split_ifs <;>omega

lemma ballot (L:List (ℕ×ℕ)) (k x:ℕ):
    (∑i∈range (x+1),row L i (k+1))≤∑i∈range x,row L i k:=by
  induction L with
  | nil=>simp [row]
  | cons p L ih=>
    rcases p with ⟨a,b⟩
    simp only [row,sum_add_distrib,down];split_ifs <;>omega

lemma content (L:List (ℕ×ℕ)) (N:ℕ) (each:∀p∈L,p.1+p.2≤N) (k:ℕ):
    (∑i∈range N,row L i k)=(wt L).rowLen k:=by
  induction L with
  | nil=>simp [row,wt,columnShape_rowLen]
  | cons p L ih=>
    rcases p with ⟨a,b⟩
    have B:=each (a,b) (by simp)
    have I:=ih (fun p h=>each p (List.mem_cons_of_mem _ h))
    simp only [row,sum_add_distrib,down,wt_cons];split_ifs <;>omega

lemma zero_large (L:List (ℕ×ℕ)) (K:ℕ) (each:∀p∈L,p.2≤K) {k:ℕ} (hk:K≤k) (i:ℕ):
    row L i k=0:=by
  induction L with
  | nil=>rfl
  | cons p L ih=>
    rcases p with ⟨a,b⟩
    have B:=each (a,b) (by simp)
    simp only [row,ih (fun p h=>each p (List.mem_cons_of_mem _ h)),add_zero]
    unfold atom;split_ifs <;>omega

/-- Positive literal LR coefficient after an arbitrary (unsorted) two-packet
allocation in every ordered target column, including zero loads. -/
theorem column_lr (L:List (ℕ×ℕ)):Nonempty (LRTableau (inn L) (out L) (wt L)):=by
  let N:=max ((out L).colLen 0) ((L.map (fun p=>p.1+p.2)).sum)
  have both:∀p∈L,p.1+p.2≤N:=by
    intro p hp;apply le_trans _ (le_max_right ..)
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have small:∀p∈L,p.2≤N:=by intro p hp;have:=both p hp;omega
  have E (i:ℕ):(∑k∈range N,row L i k)=(out L).rowLen i-(inn L).rowLen i:=by have:=lengths L N small i;omega
  let T:=SkewSemistandardYoungTableau.ofRowCount (contains L) N (row L) E (column_strict L)
  have counts (i k:ℕ):T.rowCount i k=row L i k:=
    SkewSemistandardYoungTableau.rowCount_ofRowCount _ _ _ (fun i _ hk=>zero_large L N small hk i) i k
  refine ⟨T,?_,T.isLatticeWord_readingWord_iff.mpr ?_⟩
  · funext k;rw [←T.sum_range_rowCount_eq_content k (show (out L).colLen 0≤N from le_max_left ..)]
    simpa only [counts] using content L N both k
  · intro k x;simpa only [counts] using ballot L k x

#print axioms column_lr
end
end KiwiLean.S0047.ColumnLR
