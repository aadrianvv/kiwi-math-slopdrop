import KiwiLean.R412.ForestPayment

/-!
# R412 §8: extracting the charging forest from ancestor paths

Take one representative from each component of the used vertices not
reaching the anchor. Connectivity in the ambient induced graph is
enough, even if it merges a number of tree components. The paths used
for the boundary payments then have disjoint vertex supports.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Finset Markers

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} {A S : Finset X} {a x y z : X}

/-- Connectivity within the used set. -/
def Inside (G : SimpleGraph X) (A : Finset X) (x y : X) : Prop :=
  ∃ w : G.Walk x y, ∀ u ∈ w.support, u ∈ A

namespace Inside

omit [DecidableEq X] in
theorem refl (G : SimpleGraph X) (h : x ∈ A) : Inside G A x x := by
  refine ⟨.nil,?_⟩
  simpa

omit [DecidableEq X] in
theorem symm (h : Inside G A x y) : Inside G A y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa [SimpleGraph.Walk.support_reverse]⟩

omit [DecidableEq X] in
theorem trans (h : Inside G A x y) (h' : Inside G A y z) : Inside G A x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q,fun u hu => (SimpleGraph.Walk.mem_support_append_iff _ _ |>.mp hu).elim
    (hp u) (hq u)⟩

theorem on_path (w : G.Walk x y) (hw : ∀ u ∈ w.support, u ∈ A)
    (hz : z ∈ w.support) : Inside G A x z :=
  ⟨w.takeUntil z hz,fun u hu => hw u ((w.support_takeUntil_prefix_support hz).subset hu)⟩

theorem pins (G : SimpleGraph X) (a : X) (hs : S ⊆ A) :
    ∃ P ⊆ S, (∀ x ∈ P, ¬Inside G A x a) ∧
      (∀ x ∈ P, ∀ y ∈ P, Inside G A x y → x = y) ∧
      ∀ x ∈ S, ∃ z ∈ insert a P, Inside G A z x := by
  let ok (P : Finset X) := (∀ x ∈ P, ¬Inside G A x a) ∧
    ∀ x ∈ P, ∀ y ∈ P, Inside G A x y → x = y
  let choices := S.powerset.filter ok
  have hn : choices.Nonempty := ⟨∅,by simp [choices,ok]⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image choices Finset.card hn
  obtain ⟨hp,hvalid⟩ := mem_filter.mp hP
  have hsub := mem_powerset.mp hp
  refine ⟨P,hsub,hvalid.1,hvalid.2,?_⟩
  intro x hx
  by_contra! h
  have hnot : x ∉ P := fun hu => h x (mem_insert_of_mem hu) (refl _ (hs hx))
  have hi : insert x P ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsub),?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact fun ha => h _ (mem_insert_self _ _) ha.symm
      exact hvalid.1 u hu
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl|huP
    · rcases mem_insert.mp hv with rfl|hv
      · rfl
      · exact (h v (mem_insert_of_mem hv) huv.symm).elim
    rcases mem_insert.mp hv with rfl|hv
    · exact (h u (mem_insert_of_mem huP) huv).elim
    exact hvalid.2 _ huP _ hv huv
  have hh := hmax _ hi
  rw [card_insert_of_notMem hnot] at hh
  omega

end Inside

/-- Sufficient local information: every used ancestor is linked to a
member, and every member has an internal path to a root or a boundary. -/
theorem forest_of_paths (hs : S ⊆ A)
    (hu : ∀ u ∈ A, ∃ x ∈ S, Inside G A x u)
    (hp : ∀ x ∈ S, Inside G A x a ∨
      ∃ r, ∃ w : G.Walk x r, w.IsPath ∧ (∀ z ∈ w.support, z ∈ A) ∧
        2*gd G a x ≤ gd G a r) :
    Nonempty (Forest G a A S) := by
  obtain ⟨P,hP,hno,hsep,hpin⟩ := Inside.pins G a hs
  have hbranch (x : X) (hx : x ∈ P) : ∃ t : Finset X, ∃ r, ∃ w : G.Walk x r,
      w.IsPath ∧ w.support.toFinset = t ∧ t ⊆ A ∧ 2*gd G a x ≤ gd G a r := by
    obtain ⟨r,w,hw,ht,hr⟩ := (hp x (hP hx)).resolve_left (hno x hx)
    exact ⟨_,r,w,hw,rfl,fun _ hz => ht _ (List.mem_toFinset.mp hz),hr⟩
  choose! branch hb using hbranch
  refine ⟨⟨P,branch,hs,hP,?_,hb,?_⟩⟩
  · intro u hu'
    obtain ⟨x,hx,hxu⟩ := hu u hu'
    obtain ⟨z,hz,hzx⟩ := hpin x hx
    obtain ⟨w,hw⟩ := hzx.trans hxu
    exact ⟨z,hz,w,fun t ht => mem_insert_of_mem (hw t ht)⟩
  have hh (x : X) (hx : x ∈ P) (u : X) (h : u ∈ branch x) : Inside G A x u := by
    obtain ⟨_,w,_,he,hsub,_⟩ := hb x hx
    rw [← he,List.mem_toFinset] at h
    rw [← he] at hsub
    exact Inside.on_path w (fun z hz => hsub (List.mem_toFinset.mpr hz)) h
  apply Finset.pairwiseDisjoint_iff.mpr
  rintro x hx y hy ⟨u,hu⟩
  obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
  exact hsep x hx y hy ((hh _ hx _ hu₁).trans (hh _ hy _ hu₂).symm)

end KiwiLean.R412.Routing
