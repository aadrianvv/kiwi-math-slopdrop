import KiwiLean.R398.CrosscutWalkScan

/-! A closed triangular-lattice walk of nonzero winding contains a
simple circuit of nonzero winding in its vertex set. The integer
winding computed on the real embedding certifies enclosure. -/

namespace KiwiLean.R404.Triangular

open Set SimpleGraph PlaneCell
open scoped Classical
noncomputable section

namespace LatticeWalkGraph

theorem scan_of_left {a b : Site} (p : latticeWalkGraph.Walk a b) {x y : ℤ}
    (h : ∀ z ∈ p.support, z.1 ≤ x) :
    scan p x y = DartLoop.mark (y<b.2) - DartLoop.mark (y<a.2) := by
  apply scan_eq_potential
  intro d hd
  have ha := h _ (p.dart_fst_mem_support_of_mem_darts hd)
  have hb := h _ (p.dart_snd_mem_support_of_mem_darts hd)
  have hu : d.snd.2 ≤ d.fst.2+1 := adjacent_first_le (adjacent_orientSite d.adj true false)
  have hd' : d.fst.2 ≤ d.snd.2+1 := adjacent_first_le (adjacent_orientSite (adjacent_symm d.adj) true false)
  simp only [DartLoop.lowerRay,DartLoop.mark,ha,hb,and_true,DartLoop.rise]
  split_ifs <;> omega

private theorem scan_copy {a b a' b' : Site} (p : latticeWalkGraph.Walk a b)
    (ha : a = a') (hb : b = b') (x y : ℤ) :
    scan (p.copy ha hb) x y = scan p x y := by
  simp only [scan,SimpleGraph.Walk.darts_copy]

theorem exists_winding_simple_trace {S : Set Site} {a : Site}
    (p : latticeWalkGraph.Walk a a) (hp : ∀ z ∈ p.support, z ∈ S)
    {x y : ℤ} (hn : scan p x y ≠ 0) :
    ∃ (C : LatticeCycle) (b : Site) (q : latticeWalkGraph.Walk b b),
      (∀ z ∈ q.support, z ∈ S) ∧ C.vertices ⊆ S ∧ C.trace = trace q ∧ scan q x y ≠ 0 := by
  let P (n : ℕ) := ∃ (b : Site) (q : latticeWalkGraph.Walk b b),
    q.length = n ∧ (∀ z ∈ q.support, z ∈ S) ∧ scan q x y ≠ 0
  have hP : ∃ n, P n := ⟨p.length,a,p,rfl,hp,hn⟩
  obtain ⟨b,q,qlen,hq,qne⟩ := Nat.find_spec hP
  have minlen {c : Site} (u : latticeWalkGraph.Walk c c)
      (hu : ∀ z ∈ u.support, z ∈ S) (hne : scan u x y ≠ 0) :
      q.length ≤ u.length := qlen.symm ▸ Nat.find_min' hP ⟨c,u,rfl,hu,hne⟩
  have simpleNat {i j : ℕ} (hi : i < q.length) (hj : j < q.length)
      (hij : q.getVert i = q.getVert j) : i = j := by
    wlog lt : i ≤ j generalizing i j
    · exact (this hj hi hij.symm (by omega)).symm
    by_contra! hne
    let s := q.drop i
    let j' := j-i
    have e : s.getVert j' = q.getVert i := by
      simp only [s,SimpleGraph.Walk.drop_getVert,j']
      rw [show i+(j-i)=j by omega]
      exact hij.symm
    let middle : latticeWalkGraph.Walk (q.getVert i) (q.getVert i) := (s.take j').copy rfl e
    let remaining : latticeWalkGraph.Walk b b := (q.take i).append ((s.drop j').copy e rfl)
    have hSmem {z : Site} (hz : z ∈ s.support) : z ∈ S := by
      rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at hz
      exact hq z (List.mem_of_mem_drop hz)
    have hMid z (hz : z ∈ middle.support) : z ∈ S := by
      simp only [middle,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_take] at hz
      exact hSmem (List.mem_of_mem_take hz)
    have hOmit z (hz : z ∈ remaining.support) : z ∈ S := by
      simp only [remaining,SimpleGraph.Walk.mem_support_append_iff,SimpleGraph.Walk.support_copy] at hz
      rcases hz with hz|hz
      · rw [SimpleGraph.Walk.support_take] at hz
        exact hq z (List.mem_of_mem_take hz)
      · rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at hz
        exact hSmem (List.mem_of_mem_drop hz)
    have midLt : middle.length < q.length := by
      simp only [middle,SimpleGraph.Walk.length_copy,SimpleGraph.Walk.take_length,
        s,SimpleGraph.Walk.drop_length,j']
      omega
    have omitLt : remaining.length < q.length := by
      simp only [remaining,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_length,s,j']
      omega
    have he₁ : scan (q.take i) x y + scan s x y = scan q x y := by
      dsimp only [s]
      rw [← scan_append,SimpleGraph.Walk.append_take_drop_eq]
    have he₂ : scan (s.take j') x y + scan (s.drop j') x y = scan s x y := by
      rw [← scan_append,SimpleGraph.Walk.append_take_drop_eq]
    have he₃ : scan middle x y + scan remaining x y = scan q x y := by
      simp only [middle,remaining,scan_copy,scan_append]
      omega
    by_cases hmiddle : scan middle x y = 0
    · have hnot : scan remaining x y ≠ 0 := by omega
      exact (not_le_of_gt omitLt) (minlen remaining hOmit hnot)
    · exact (not_le_of_gt midLt) (minlen middle hMid hmiddle)
  have hl : 0 < q.length := by
    by_contra! hz
    have hn' : q.length = 0 := by omega
    have hz' : q.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hn'
    exact qne (by simp [hz'.eq_nil,scan])
  obtain ⟨n,hlen⟩ := Nat.exists_eq_add_one_of_ne_zero hl.ne'
  let v (i : Fin (n+2)) := q.getVert i.val
  let C : LatticeCycle := ⟨n,v,by simp [v,← hlen],
    fun i j he => Fin.ext (simpleNat (by have hi := i.isLt; omega) (by have hj := j.isLt; omega) he),
    fun i => q.adj_getVert_succ (by have hi := i.isLt; omega)⟩
  refine ⟨C,b,q,hq,?_,?_,qne⟩
  · rintro z ⟨i,rfl⟩
    exact hq _ (q.getVert_mem_support i.val)
  · ext z
    constructor
    · intro hz
      obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨i,_,ei⟩ := Finset.mem_image.mp e.property
      have hi : i.val < q.darts.length := by simpa [hlen] using i.isLt
      refine ⟨q.darts[i.val],List.getElem_mem hi,?_⟩
      rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
      change (q.getVert i.val,q.getVert (i.val+1)) = e.val at ei
      rw [← ei] at he
      exact he
    · rintro ⟨e,he,hz⟩
      obtain ⟨i,hi,ei⟩ := List.getElem_of_mem he
      have hi' : i < n+1 := by simpa [hlen] using hi
      let k : Fin (n+1) := ⟨i,hi'⟩
      have hmem : (C.vertex k.castSucc,C.vertex k.succ) ∈ C.edges :=
        Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      refine mem_iUnion.mpr ⟨⟨_,hmem⟩,?_⟩
      rw [← ei,SimpleGraph.Walk.darts_getElem_eq_getVert] at hz
      exact hz

/-- Closed-walk winding about the lattice origin gives a true surrounding
cycle, while retaining the same open sites and annular constraints. -/
theorem exists_surrounding_cycle {S : Set Site} {R : ℕ} (box : S ⊆ boxAround 0 R)
    (h0 : (0:Site) ∉ S) {a : Site} (p : latticeWalkGraph.Walk a a)
    (hp : ∀ z ∈ p.support, z ∈ S) (hn : scan p 0 0 ≠ 0) :
    ∃ C : LatticeCycle, C.vertices ⊆ S ∧ C.Surrounds 0 := by
  obtain ⟨C,b,q,hq,hC,hTrace,hW⟩ := exists_winding_simple_trace p hp hn
  refine ⟨C,hC,fun h => h0 (hC h),R,?_⟩
  let D := loop q
  have ht : D.trace = C.trace := (loop_trace q).trans hTrace.symm
  have cell (a : Site) (off : sitePoint a ∉ D.trace) :
      planarWinding D (sitePoint a) = scan q a.1 a.2 := by
    rw [planarWinding_eq_on_cell (C := PlaneCell.lower a.1 a.2) off
      (by simp [sitePoint,PlaneCell.region])]
    exact loop_scan q _ _
  have bound z (hz : z ∈ q.support) :
      (-(R:ℤ) ≤ z.1 ∧ z.1 ≤ (R:ℤ)) ∧ (-(R:ℤ) ≤ z.2 ∧ z.2 ≤ (R:ℤ)) := by
    have zz := box (hq z hz)
    simpa only [boxAround_eq_prod, mem_prod, mem_Icc, Prod.fst_zero, Prod.snd_zero,zero_add,zero_sub] using zz
  intro z hz
  by_contra! out
  have out' : ¬((-(R:ℤ) ≤ z.1 ∧ z.1 ≤ (R:ℤ)) ∧ (-(R:ℤ) ≤ z.2 ∧ z.2 ≤ (R:ℤ))) := by
    simpa only [boxAround_eq_prod, mem_prod, mem_Icc, Prod.fst_zero, Prod.snd_zero,zero_add,zero_sub] using out
  have scan0 : scan q z.1 z.2 = 0 := by
    rcases (show z.1 < -(R:ℤ) ∨ (R:ℤ) < z.1 ∨ z.2 < -(R:ℤ) ∨ (R:ℤ) < z.2 by omega) with
      left|right|down|up
    · exact scan_of_right q (fun a ha => left.trans_le (bound a ha).1.1)
    · rw [scan_of_left q (fun a ha => (bound a ha).1.2.trans right.le),sub_self]
    · exact scan_of_above q (fun a ha => down.trans_le (bound a ha).2.1)
    · exact scan_of_below q (fun a ha => (bound a ha).2.2.trans up.le)
  have hj : JoinedIn D.traceᶜ (sitePoint 0) (sitePoint z) := ht.symm ▸ hz
  have e := (cell 0 hj.source_mem).symm.trans
    ((planarWinding_eq_of_joined hj).trans (cell z hj.target_mem))
  exact hW (e.trans scan0)

#print axioms exists_surrounding_cycle

end LatticeWalkGraph
end
end KiwiLean.R404.Triangular

