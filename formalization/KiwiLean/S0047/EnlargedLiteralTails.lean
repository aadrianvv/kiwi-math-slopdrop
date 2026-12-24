import KiwiLean.S0047.EnlargedHallSmallCuts

/-! Plug the actual rows or actual columns of the desired Young diagram
into the two short-tail lemmas. The forbidden indices may be arbitrary,
not just the last or the two smallest. The second index, if present,
is counted after removing the first. -/
namespace KiwiLean.S0047.ShortTail
open OAI.Saxl

private lemma below_prefix (l:List ℕ) (k:ℕ) (ord:l.Pairwise (·≥·)) {i:ℕ} (h:i∈l.drop k) :
    k*i≤(l.take k).sum:=by
  induction k generalizing l with
  | zero=>simp
  | succ k ih=>
    cases l with
    | nil=>simp at h
    | cons x l=>
      change i∈l.drop k at h
      have xi:= (List.pairwise_cons.mp ord).1 i (List.mem_of_mem_drop h)
      have tailBound:=ih l (List.pairwise_cons.mp ord).2 h
      simp only [List.take_succ_cons,List.sum_cons,Nat.succ_mul];omega

def skipColumn (l:List ℕ) (j:Option ℕ) :List ℕ:=j.elim l l.eraseIdx

private lemma skip_sub (l:List ℕ) (j:Option ℕ) : (skipColumn l j).Sublist l :=by
  cases j with
  | none=>exact .refl l
  | some i=>exact List.eraseIdx_sublist l i

private lemma skip_cost (l:List ℕ) (j:Option ℕ) {p:ℕ} (h:∀x∈l,x≤p) :
    l.sum≤(skipColumn l j).sum+p:=by
  cases j with
  | none=>change l.sum≤l.sum+p;omega
  | some i=>
    change l.sum≤(l.eraseIdx i).sum+p
    induction l generalizing i with
    | nil=>simp
    | cons x l ih=>
      cases i with
      | zero=>change x+l.sum≤l.sum+p;have:=h x (by simp);omega
      | succ i=>
        have H:=ih (fun v hv=>h v (List.mem_cons_of_mem _ hv)) i
        change x+l.sum≤x+(l.eraseIdx i).sum+p;omega

private lemma area_split (l:List ℕ) (k:ℕ) : (l.take k).sum+(l.drop k).sum=l.sum:=by
  rw [←List.sum_append,List.take_append_drop]

theorem literal_low_short {m r:ℕ} (μ:YoungDiagram) (hm:22≤m) (hr:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r) (low:(μ.rowLens.take 4).sum≤2*m+3)
    (first second:Option ℕ) :
    let tail:=skipColumn (skipColumn (μ.rowLens.drop 4) first) second
    ∃ ys:List ℕ,Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0):=by
  let p:=(2*m+3)/4
  let L:=μ.rowLens.drop 4
  let G:=skipColumn L first
  let H:=skipColumn G second
  have cap:∀i∈L,i≤p:=by
    intro i hi;have X:=below_prefix μ.rowLens 4 μ.rowLens_sorted.pairwise hi;dsimp [p];omega
  have sub:G.Sublist L:=skip_sub _ _
  have sub':H.Sublist G:=skip_sub _ _
  have capG:∀i∈G,i≤p:=fun i h=>cap i (sub.subset h)
  have cost:=skip_cost L first cap
  have cost':G.sum≤H.sum+p:=skip_cost G second capG
  have tot:=area_split μ.rowLens 4;rw [μ.sum_rowLens_eq_card] at tot
  change _+L.sum=μ.card at tot
  change L.sum≤G.sum+p at cost
  exact low_tail_after_exclusions H hm hr (by dsimp [p];omega) (by dsimp [p];omega)
    (μ.rowLens_sorted.pairwise.sublist ((sub'.trans sub).trans (List.drop_sublist ..)))
    (fun i h=>capG i (sub'.subset h)) (by omega)

theorem dense_geometry {m r:ℕ} (μ:YoungDiagram)
    (area:μ.card=(staircase m).card+2*r) (high:(μ.transpose.rowLens.take 8).sum≤2*r+43)
    (forbid:Option ℕ) :
    let tail:=skipColumn (μ.transpose.rowLens.drop 8) forbid
    let p:=(2*r+43)/8
    tail.Pairwise (·≥·) ∧ (∀i∈tail,i≤p) ∧ (staircase m).card≤tail.sum+43+p:=by
  let p:=(2*r+43)/8
  let L:=μ.transpose.rowLens.drop 8
  let H:=skipColumn L forbid
  have cap:∀i∈L,i≤p:=by
    intro i hi;have X:=below_prefix μ.transpose.rowLens 8 μ.transpose.rowLens_sorted.pairwise hi;dsimp [p];omega
  have sub:H.Sublist L:=skip_sub _ _
  have cost:L.sum≤H.sum+p:=skip_cost L forbid cap
  have tot:=area_split μ.transpose.rowLens 8;rw [μ.transpose.sum_rowLens_eq_card,YoungDiagram.card_transpose] at tot
  change _+L.sum=μ.card at tot
  exact ⟨μ.transpose.rowLens_sorted.pairwise.sublist (sub.trans (List.drop_sublist ..)),
    (fun i h=>cap i (sub.subset h)),(show (staircase m).card≤H.sum+43+p from by omega)⟩

theorem literal_dense_short {m r:ℕ} (μ:YoungDiagram) (hm:22≤m) (hr:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r) (high:(μ.transpose.rowLens.take 8).sum≤2*r+43)
    (forbid:Option ℕ) :
    let tail:=skipColumn (μ.transpose.rowLens.drop 8) forbid
    ∃ ys:List ℕ,Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0):=by
  obtain ⟨ord,cap,sz⟩:=dense_geometry μ area high forbid
  apply dense_tail_after_exclusion _ hm hr (p:=(2*r+43)/8) (by omega) (by omega) ord cap sz

lemma dense_available {m r:ℕ} (μ:YoungDiagram) (hm:22≤m) (hr:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r) (high:(μ.transpose.rowLens.take 8).sum≤2*r+43)
    (forbid:Option ℕ) :
    let tail:=skipColumn (μ.transpose.rowLens.drop 8) forbid
    r+4≤(tail.map (min 4)).sum:=by
  let p:=(2*r+43)/8
  let xs:=skipColumn (μ.transpose.rowLens.drop 8) forbid
  obtain ⟨_,cap,A⟩:=dense_geometry μ area high forbid
  have P:8*p≤3*m+47:=by dsimp [p];omega
  have prod:16*(p*(r+8))≤(3*m+47)*(3*m+20):=by
    calc 16*(p*(r+8))=(8*p)*(2*(r+8)):=by ring
         _ ≤ _:=Nat.mul_le_mul P (by omega)
  change (staircase m).card≤xs.sum+43+p at A
  have cut:p*(r+4)≤4*xs.sum:=by
    nlinarith only [prod,Nat.mul_le_mul_left m hm,staircase_card_double m,hm,A]
  exact Nat.le_of_mul_le_mul_left (le_trans cut (clip_budget xs (p:=p) (by dsimp [p];omega) cap)) (by dsimp [p];omega)

#print axioms literal_low_short
#print axioms literal_dense_short
end KiwiLean.S0047.ShortTail
