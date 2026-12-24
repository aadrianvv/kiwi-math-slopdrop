import KiwiLean.S0047.EnlargedStaircaseResidue
import KiwiLean.S0047.EnlargedColumnLR
import KiwiLean.S0047.SignedShapeSemigroup
/-! Place the short and staircase residues back in their actual common
target columns. The hAdd in the signed bottom theorem is a rowwise sum;
it is an initial column-by-column LR prefix here only because the two
physical allocations are disjoint, including both reserved columns. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail.Greedy Shape Finset

lemma split_disjoint_list (L:List (ℕ×ℕ)) (dis:∀v∈L,v.1=0 ∨ v.2=0):
    out L=hAdd (inn L) (wt L):=by
  apply eq_of_rows;intro i;rw [hAdd_row]
  induction L with
  | nil=>simp [inn,out,wt,columnShape_rowLen]
  | cons p L ih=>
    rcases p with ⟨a,b⟩
    have H:=ih (fun u h=>dis u (List.mem_cons_of_mem _ h))
    have Z:=dis (a,b) (by simp)
    rw [out_cons,inn_cons,wt_cons,H]
    rcases Z with z|z <;>simp only at z <;>subst_vars <;>simp only [Nat.zero_add,Nat.add_zero] <;>split_ifs <;>omega

def reserveJoined (δ:ℕ) : List (ℕ×ℕ)→List (ℕ×ℕ)
  | (a,b)::(c,d)::l=>(a+3,b)::(c+2,d)::(δ,0)::l
  | l=>l

lemma reserveJoined_fst (δ:ℕ) (Q:List (ℕ×ℕ)):inn (reserveJoined δ Q)=columnShape (restoreBottom δ (Q.map Prod.fst)):=by
  rcases Q with _|⟨⟨a,b⟩,Q⟩
  · rfl
  rcases Q with _|⟨⟨c,d⟩,Q⟩ <;> rfl

lemma reserveJoined_snd (δ:ℕ) (Q:List (ℕ×ℕ)):wt (reserveJoined δ Q)=wt Q:=by
  rcases Q with _|⟨⟨a,b⟩,Q⟩
  · rfl
  rcases Q with _|⟨⟨c,d⟩,Q⟩
  · rfl
  apply eq_of_rows; intro i
  simp only [reserveJoined,wt_cons,Nat.not_lt_zero,ite_false,Nat.zero_add]

def baseCells {d:ℕ} (L:List (ℕ×ℕ)) (V:Fin L.length→Finset (Fin d)) :List (ℕ×ℕ) :=
  List.ofFn fun j=>(residual L j-(V j).card,(L.get j).2)

lemma baseCells_disjoint {d:ℕ} (L:List (ℕ×ℕ)) (V:Fin L.length→Finset (Fin d))
    (sat:∀i∈occupied L,(V i).card=residual L i):
    ∀v∈baseCells L V,v.1=0 ∨ v.2=0:=by
  intro v hv
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hv
  by_cases z:(L.get j).2=0
  · exact Or.inr z
  · exact Or.inl (by change residual L j-(V j).card=0;rw [sat j (by simpa [occupied] using z),Nat.sub_self])

lemma reserveJoined_disjoint {δ:ℕ} (Q:List (ℕ×ℕ)) (sep:∀v∈Q,v.1=0 ∨ v.2=0) (first:∀v∈Q.take 2,v.2=0):
    ∀v∈reserveJoined δ Q,v.1=0 ∨ v.2=0:=by
  rcases Q with _|⟨⟨a,b⟩,Q⟩
  · exact sep
  rcases Q with _|⟨⟨c,d⟩,Q⟩
  · exact sep
  have B:b=0:=first (a,b) (by simp)
  have D:d=0:=first (c,d) (by simp)
  intro v hv
  simp only [reserveJoined,List.mem_cons] at hv
  rcases hv with rfl|rfl|rfl|h
  · exact Or.inr B
  · exact Or.inr D
  · exact Or.inr rfl
  · exact sep _ (by simp [h])

theorem packed_bottom_is_literal_columns {d δ:ℕ} (L:List (ℕ×ℕ)) (V:Fin L.length→Finset (Fin d))
    (sat:∀i∈occupied L,(V i).card=residual L i)
    (first:∀v∈(baseCells L V).take 2,v.2=0):
    out (reserveJoined δ (baseCells L V))=
      hAdd (columnShape (restoreBottom δ (dummyLoads L V))) (columnShape (L.map Prod.snd)):=by
  rw [split_disjoint_list _ (reserveJoined_disjoint _ (baseCells_disjoint L V sat) first),
    reserveJoined_fst,reserveJoined_snd]
  have F:(baseCells L V).map Prod.fst=dummyLoads L V:=by simp [baseCells,dummyLoads,List.map_ofFn,Function.comp_def]
  have S:(baseCells L V).map Prod.snd=L.map Prod.snd:=by
    simp only [baseCells,List.map_ofFn]
    exact List.ofFn_getElem_eq_map L Prod.snd
  rw [F];unfold wt;rw [S]
#print axioms packed_bottom_is_literal_columns
end
end KiwiLean.S0047.ColumnLR

