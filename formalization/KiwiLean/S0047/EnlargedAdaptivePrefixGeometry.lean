import KiwiLean.S0047.EnlargedAdaptiveChoice
/-! The exact j-th column of the actual Ferrers diagram and the sharp
head-overflow inequality. The later dummy cut can spend the other
j-1 mandatory copies of q rather than dropping the whole prefix. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl

lemma floor_sum (v:List ℕ) (q:ℕ) (h:∀x∈v,q≤x):v.length*q≤v.sum:=by
  induction v with
  | nil=>simp
  | cons x v ih=>
    have H:=h x (by simp);have T:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    simp only [List.length_cons,List.sum_cons,Nat.add_one_mul];omega

lemma one_full (v:List ℕ) {q a:ℕ} (h:∀x∈v,q≤x) (ha:a∈v):
    (v.length-1)*q+a≤v.sum:=by
  induction v with
  | nil=>simp at ha
  | cons x v ih=>
    have tail:∀y∈v,q≤y:=fun y hy=>h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp ha with eq|inside
    · have R:=floor_sum v q tail;simp only [List.length_cons,Nat.add_sub_cancel,List.sum_cons];omega
    · have R:=ih tail inside;have X:=h x (by simp)
      have nv:0<v.length:=List.length_pos_iff.mpr (fun z=>by simp [z] at inside)
      have E:(v.length-1)+1=v.length:=by omega
      have M:=congrArg (·*q) E
      rw [Nat.add_one_mul] at M
      simp only [List.length_cons,Nat.add_sub_cancel,List.sum_cons];omega

lemma clip_complement (v:List ℕ) (t:ℕ):
    (v.map (min t)).sum+(v.map (·-t)).sum=v.sum:=by
  induction v with
  | nil=>simp
  | cons x v ih=>simp only [List.map_cons,List.sum_cons];omega

theorem leading_overflow (v:List ℕ) {q t S:ℕ} (qt:q≤t) (bound:v.sum≤S) (floor:∀x∈v,q≤x):
    (v.map (·-t)).sum ≤ S-(v.length-1)*q-t:=by
  by_cases big:∃a∈v,t≤a
  · have present:t∈v.map (min t):=by
      obtain ⟨a,ha,H⟩:=big;exact List.mem_map.mpr ⟨a,ha,min_eq_left H⟩
    have H:=one_full (v.map (min t)) (q:=q) (a:=t) (by
      intro x hx;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx;exact le_min qt (floor a ha)) present
    rw [List.length_map] at H
    have E:=clip_complement v t;omega
  · have zero:(v.map (·-t)).sum=0:=List.sum_eq_zero_iff.mpr (by
      intro a ha;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha;have :=not_exists.mp big b;by_contra! h;exact this ⟨hb,by omega⟩)
    omega

theorem actual_prefix_height (μ:YoungDiagram) {j S:ℕ} (pos:0<j)
    (bound:rowPrefix μ.transpose j≤S) (big:S<μ.card):
    ∃q,0<q ∧ j*q≤S ∧
       (∀x∈μ.transpose.rowLens.take j,q≤x) ∧ (∀x∈μ.transpose.rowLens.drop j,x≤q) ∧
       ∀x∈μ.transpose.rowLens.take j,x+(j-1)*q≤S:=by
  let l:=μ.transpose.rowLens
  have E:l.sum=μ.card:=by rw [YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose]
  have F:(l.take j).sum≤S:=by rwa [Marked.sum_take_rows]
  have len:j≤l.length:=by by_contra! h;rw [List.take_of_length_le (by omega)] at F;omega
  have r:j-1<l.length:=by omega
  let q:=l[j-1]'r
  have ord:l.Pairwise (·≥·):=μ.transpose.rowLens_sorted.pairwise
  have f:=List.pairwise_iff_getElem.mp ord
  have H:∀x∈l.take j,q≤x:=by
    intro x hx;obtain ⟨i,hi,rfl⟩:=List.mem_take_iff_getElem.mp hx
    by_cases eq:i=j-1
    · simp [eq,q]
    · exact f i (j-1) (by omega) r (by omega)
  have tail:∀x∈l.drop j,x≤q:=by
    intro x hx;obtain ⟨i,hi,rfl⟩:=List.mem_drop_iff_getElem.mp hx
    exact f (j-1) (j+i) r (by omega) (by omega)
  have L:(l.take j).length=j:=List.length_take_of_le len
  have b:=floor_sum (l.take j) q H;rw [L] at b
  refine ⟨q,μ.transpose.pos_of_mem_rowLens q (List.getElem_mem r),b.trans F,H,tail,?_⟩
  intro x hx;have D:=one_full (l.take j) H hx;rw [L] at D;omega
#print axioms leading_overflow
#print axioms actual_prefix_height
end
end KiwiLean.S0047.Adaptive
