import KiwiLean.R404.TriangularRepresentativeExistence
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.GetD

/-! R404: graph-walk implementation of literal crossing splicing.
The represented subsets of the plane are equal to the original
polygonal traces, not just their sets of lattice vertices. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

def graphWalkTrace {U : Set Site} {a b : U} (p : (siteInducedGraph U).Walk a b) : Set Plane :=
  {z | ∃ d ∈ p.darts, z ∈ edgeImage d.fst.val d.snd.val}

theorem graphWalkTrace_append {U : Set Site} {a b c : U}
    (p : (siteInducedGraph U).Walk a b) (q : (siteInducedGraph U).Walk b c) :
    graphWalkTrace (p.append q) = graphWalkTrace p ∪ graphWalkTrace q := by
  ext z
  simp only [graphWalkTrace,mem_ofPred_eq,SimpleGraph.Walk.darts_append,List.mem_append,mem_union]
  constructor
  · rintro ⟨d,h | h,hz⟩
    · exact Or.inl ⟨d,h,hz⟩
    · exact Or.inr ⟨d,h,hz⟩
  · rintro (⟨d,h,hz⟩ | ⟨d,h,hz⟩)
    · exact ⟨d,Or.inl h,hz⟩
    · exact ⟨d,Or.inr h,hz⟩

theorem graphWalkTrace_take_subset {U : Set Site} {a b : U}
    (p : (siteInducedGraph U).Walk a b) (n : ℕ) :
    graphWalkTrace (p.take n) ⊆ graphWalkTrace p := by
  rintro z ⟨d,hd,hz⟩
  rw [SimpleGraph.Walk.darts_take] at hd
  exact ⟨d,List.mem_of_mem_take hd,hz⟩

theorem graphWalkTrace_drop_subset {U : Set Site} {a b : U}
    (p : (siteInducedGraph U).Walk a b) (n : ℕ) :
    graphWalkTrace (p.drop n) ⊆ graphWalkTrace p := by
  rintro z ⟨d,hd,hz⟩
  rw [SimpleGraph.Walk.darts_drop] at hd
  exact ⟨d,List.mem_of_mem_drop hd,hz⟩

theorem graphWalkTrace_indexed {U : Set Site} {a b : U}
    (p : (siteInducedGraph U).Walk a b) :
    graphWalkTrace p = ⋃ i : Fin p.length,
      edgeImage (p.getVert i.val).val (p.getVert (i.val+1)).val := by
  ext z
  constructor
  · rintro ⟨d,hd,hz⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hd
    refine mem_iUnion.mpr ⟨⟨i,p.length_darts ▸ hi⟩,?_⟩
    rw [← he,p.darts_getElem_eq_getVert i hi] at hz
    exact hz
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hlen : i.val < p.darts.length := p.length_darts.symm ▸ i.isLt
    refine ⟨p.darts[i.val],List.getElem_mem _,?_⟩
    rw [p.darts_getElem_eq_getVert i.val hlen]
    exact hi

namespace RectangleCrossing

variable {s : ℕ}

def supportList (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U) : List U :=
  List.ofFn fun i : Fin (r.length+2) => ⟨r.path i,h ⟨i,rfl⟩⟩

theorem supportList_ne_nil (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U) :
    r.supportList h ≠ [] := by
  intro hn
  have he := congrArg List.length hn
  simp [supportList] at he

theorem supportList_chain (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U) :
    (r.supportList h).IsChain (siteInducedGraph U).Adj := by
  apply List.isChain_ofFn.mpr
  intro i hi
  exact r.edge ⟨i,by omega⟩

def graphWalk (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U) :
    (siteInducedGraph U).Walk ((r.supportList h).head (r.supportList_ne_nil h))
      ((r.supportList h).getLast (r.supportList_ne_nil h)) :=
  SimpleGraph.Walk.ofSupport _ (r.supportList_ne_nil h) (r.supportList_chain h)

@[simp] theorem graphWalk_support (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U) :
    (r.graphWalk h).support = r.supportList h :=
  SimpleGraph.Walk.support_ofSupport _ _

@[simp] theorem graphWalk_length (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U) :
    (r.graphWalk h).length = r.length+1 := by
  apply Nat.add_right_cancel (m := 1)
  calc
    (r.graphWalk h).length+1 = (r.graphWalk h).support.length :=
      ((r.graphWalk h).length_support).symm
    _ = r.length+2 := by rw [graphWalk_support]; exact List.length_ofFn

theorem graphWalk_isPath (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U) :
    (r.graphWalk h).IsPath := by
  rw [SimpleGraph.Walk.isPath_def,graphWalk_support]
  exact List.nodup_ofFn_ofInjective (fun _ _ he => r.simple (congrArg Subtype.val he))

theorem graphWalk_getVert (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U)
    (i : ℕ) (hi : i < r.length+2) :
    ((r.graphWalk h).getVert i).val = r.path ⟨i,hi⟩ := by
  have h' : i < (r.supportList h).length := by simpa only [supportList,List.length_ofFn] using hi
  rw [(r.graphWalk h).getVert_eq_getD_support,graphWalk_support,List.getD_eq_getElem (r.supportList h) _ h']
  simp only [supportList,List.getElem_ofFn]

theorem graphWalkTrace_graphWalk (r : RectangleCrossing s) {U : Set Site} (h : r.vertices ⊆ U) :
    graphWalkTrace (r.graphWalk h) = r.trace := by
  rw [graphWalkTrace_indexed]
  unfold RectangleCrossing.trace finitePathTrace
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hlen : i.val < r.length+1 := r.graphWalk_length h ▸ i.isLt
    refine mem_iUnion.mpr ⟨⟨i.val,hlen⟩,?_⟩
    rwa [r.graphWalk_getVert h i.val (by omega),r.graphWalk_getVert h (i.val+1) (by omega)] at hi
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hlen : i.val < (r.graphWalk h).length := (r.graphWalk_length h).symm ▸ i.isLt
    refine mem_iUnion.mpr ⟨⟨i.val,hlen⟩,?_⟩
    rwa [r.graphWalk_getVert h i.val (by have hi := i.isLt; omega),
      r.graphWalk_getVert h (i.val+1) (by have hi := i.isLt; omega)]

/-- Turn a simple graph walk in an allowed rectangle subgraph back
into the literal crossing type with exactly its edge trace. -/
theorem of_graphWalk {U : Set Site} (hU : U ⊆ attachmentRectangle s) (hs : 0 < s)
    {a b : U} (ha : a.val.1 = (s : ℤ)) (hb : b.val.1 = 2*(s : ℤ))
    (p : (siteInducedGraph U).Walk a b) (hp : p.IsPath)
    (hSide : ∀ x ∈ p.support, x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ) → x = a ∨ x = b) :
    ∃ r : RectangleCrossing s, r.vertices ⊆ U ∧ r.trace = graphWalkTrace p ∧ r.path 0 = a.val ∧
      ∀ x ∈ p.support, x.val ∈ r.vertices := by
  have hpos : 0 < p.length := by
    by_contra! h
    have hh : p.length = 0 := by omega
    have hAB : a = b := by simpa [hh] using p.getVert_length
    have he := congrArg (fun x : U => x.val.1) hAB
    rw [ha,hb] at he
    omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
  let u (i : Fin (l+2)) := (p.getVert i.val).val
  have hInj {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
      p.getVert i = p.getVert j → i = j := by
    rw [p.getVert_eq_support_getElem hi,p.getVert_eq_support_getElem hj]
    exact hp.support_nodup.getElem_inj_iff.mp
  have h₀ : (u 0).1 = (s : ℤ) := by simpa only [u,Fin.val_zero,SimpleGraph.Walk.getVert_zero] using ha
  have h₁ : (u (Fin.last (l+1))).1 = 2*(s : ℤ) := by
    simpa only [u,Fin.val_last,← hl,SimpleGraph.Walk.getVert_length] using hb
  let r : RectangleCrossing s := ⟨l,u,fun i j he => Fin.ext
    (hInj (by have hh := i.isLt; omega) (by have hh := j.isLt; omega) (Subtype.ext he)),
    h₀,h₁,fun i => hU (p.getVert i.val).property,?_ ,fun i =>
      p.adj_getVert_succ (by have hi := i.isLt; omega)⟩
  · refine ⟨r,?_,?_,?_,?_⟩
    · rintro x ⟨i,rfl⟩
      exact (p.getVert i.val).property
    · rw [graphWalkTrace_indexed]
      change (⋃ i : Fin (l+1), edgeImage (u i.castSucc) (u i.succ)) = _
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨⟨i.val,hl.symm ▸ i.isLt⟩,hi⟩
      · intro hz
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨⟨i.val,hl ▸ i.isLt⟩,hi⟩
    · exact congrArg Subtype.val p.getVert_zero
    · intro x hx
      obtain ⟨m,he,hm⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
      have hm' : m < l+2 := by omega
      exact ⟨⟨m,hm'⟩,congrArg Subtype.val he⟩
  · intro i hi
    have hi' : i.val ≤ p.length := by have hh := i.isLt; omega
    rcases hSide _ (p.getVert_mem_support i.val) hi with he | he
    · exact Or.inl (Fin.ext (hInj hi' (Nat.zero_le _) (he.trans p.getVert_zero.symm)))
    · exact Or.inr (Fin.ext ((hInj hi' le_rfl (he.trans p.getVert_length.symm)).trans hl))

end RectangleCrossing

#print axioms RectangleCrossing.graphWalkTrace_graphWalk
#print axioms RectangleCrossing.of_graphWalk

end KiwiLean.R404.Triangular
