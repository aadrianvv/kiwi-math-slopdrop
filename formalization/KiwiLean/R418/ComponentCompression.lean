import KiwiLean.R418.Compression

namespace KiwiLean.R418

variable {α : Type*}

/-- The generating relation for the component partition: two points lie in a
common patch. The connected components are its reflexive transitive closure. -/
def CommonPatch (patches : Set (Set α)) (x y : α) : Prop :=
  ∃ P ∈ patches, x ∈ P ∧ y ∈ P

lemma reach_of_mem_patch {patches : Set (Set α)} {r x y : α} {P : Set α}
    (hrx : Relation.ReflTransGen (CommonPatch patches) r x)
    (hP : P ∈ patches) (hx : x ∈ P) (hy : y ∈ P) :
    Relation.ReflTransGen (CommonPatch patches) r y :=
  hrx.tail ⟨P,hP,hx,hy⟩

lemma connected_mono_paths {F F' : Finset (Set α)} (hF : PatchConnected F)
    (hle : F ⊆ F') {S T : Set α} (hS : S ∈ F) (hT : T ∈ F) :
    Relation.ReflTransGen (PatchEdge F') S T :=
  Relation.ReflTransGen.mono
    (fun _P _Q h => ⟨hle h.1, hle h.2.1, h.2.2⟩) _ _ (hF S hS T hT)

lemma connected_union {F H : Finset (Set α)} (hF : PatchConnected F) (hH : PatchConnected H)
    {P : Set α} (hPF : P ∈ F) (hPH : P ∈ H) : PatchConnected (F ∪ H) := by
  classical
  intro S hS T hT
  have hleft : ∀ Q ∈ F, Relation.ReflTransGen (PatchEdge (F ∪ H)) Q P :=
    fun Q hQ => connected_mono_paths hF Finset.subset_union_left hQ hPF
  have hright : ∀ Q ∈ H, Relation.ReflTransGen (PatchEdge (F ∪ H)) Q P :=
    fun Q hQ => connected_mono_paths hH Finset.subset_union_right hQ hPH
  have hleft' : ∀ Q ∈ F, Relation.ReflTransGen (PatchEdge (F ∪ H)) P Q :=
    fun Q hQ => connected_mono_paths hF Finset.subset_union_left hPF hQ
  have hright' : ∀ Q ∈ H, Relation.ReflTransGen (PatchEdge (F ∪ H)) P Q :=
    fun Q hQ => connected_mono_paths hH Finset.subset_union_right hPH hQ
  have hSP := (Finset.mem_union.mp hS).elim (hleft S) (hright S)
  have hPT := (Finset.mem_union.mp hT).elim (hleft' T) (hright' T)
  exact hSP.trans hPT

lemma connected_insert {F : Finset (Set α)} (hF : PatchConnected F)
    {P Q : Set α} (hQ : Q ∈ F) (hmeet : (P ∩ Q).Nonempty) :
    PatchConnected (insert P F) := by
  classical
  intro S hS T hT
  have hPQ : PatchEdge (insert P F) P Q := ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hQ, hmeet⟩
  have hQP : PatchEdge (insert P F) Q P := ⟨hPQ.2.1,hPQ.1,by simpa [Set.inter_comm] using hmeet⟩
  have hS' : Relation.ReflTransGen (PatchEdge (insert P F)) S Q := by
    rcases Finset.mem_insert.mp hS with rfl | h
    · exact Relation.ReflTransGen.single hPQ
    · exact connected_mono_paths hF (Finset.subset_insert _ _) h hQ
  have hT' : Relation.ReflTransGen (PatchEdge (insert P F)) Q T := by
    rcases Finset.mem_insert.mp hT with rfl | h
    · exact Relation.ReflTransGen.single hQP
    · exact connected_mono_paths hF (Finset.subset_insert _ _) hQ h
  exact hS'.trans hT'

/-- Each reachability witness produces a finite connected family of patches
containing the chosen root patch and the destination point. -/
lemma path_cover {patches : Set (Set α)} {r y : α} {P0 : Set α}
    (hP0 : P0 ∈ patches) (hr : r ∈ P0)
    (hry : Relation.ReflTransGen (CommonPatch patches) r y) :
    ∃ F : Finset (Set α), P0 ∈ F ∧ PatchConnected F ∧
      (∀ P ∈ F, P ∈ patches) ∧
      (∀ P ∈ F, ∀ x ∈ P, Relation.ReflTransGen (CommonPatch patches) r x) ∧
      ∃ P ∈ F, y ∈ P := by
  classical
  induction hry with
  | refl =>
    refine ⟨{P0}, by simp, ?_, ?_, ?_, P0, by simp, hr⟩
    · intro S hS T hT
      rw [Finset.mem_singleton.mp hS,Finset.mem_singleton.mp hT]
    · intro P hP
      simpa [Finset.mem_singleton.mp hP] using hP0
    · intro P hP x hx
      exact Relation.ReflTransGen.single ⟨P0,hP0,hr,by simpa [Finset.mem_singleton.mp hP] using hx⟩
  | @tail a b hra hab ih =>
    obtain ⟨F,hP0F,hcon,hpatch,hrF,Q,hQ,haQ⟩ := ih
    obtain ⟨P,hP,haP,hbP⟩ := hab
    refine ⟨insert P F,Finset.mem_insert_of_mem hP0F,
      connected_insert hcon hQ ⟨a,haP,haQ⟩, ?_, ?_, P,Finset.mem_insert_self _ _,hbP⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact hP
      · exact hpatch T hT
    · intro T hT x hx
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact reach_of_mem_patch hra hP haP hx
      · exact hrF T hT x hx

/-- Choose finite paths for all data and unite their patch families at the root
patch. This proves existence of the finite connected cover used in Lemma 4. -/
lemma finite_path_cover {patches : Set (Set α)} {r : α} {P0 : Set α}
    (hP0 : P0 ∈ patches) (hr : r ∈ P0) (U : Finset α)
    (hU : ∀ x ∈ U, Relation.ReflTransGen (CommonPatch patches) r x) :
    ∃ F : Finset (Set α), P0 ∈ F ∧ PatchConnected F ∧
      (∀ P ∈ F, P ∈ patches) ∧
      (∀ P ∈ F, ∀ x ∈ P, Relation.ReflTransGen (CommonPatch patches) r x) ∧
      (∀ x ∈ U, ∃ P ∈ F, x ∈ P) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨F,hF,hcon,hpatch,hrF,_,_,_⟩ := path_cover hP0 hr (Relation.ReflTransGen.refl : Relation.ReflTransGen (CommonPatch patches) r r)
    exact ⟨F,hF,hcon,hpatch,hrF,by simp⟩
  | @insert a U ha ih =>
    obtain ⟨F,hF,hcon,hpatch,hrF,hcov⟩ := ih (fun x hx => hU x (Finset.mem_insert_of_mem hx))
    obtain ⟨H,hH,hconH,hpatchH,hrH,Q,hQ,haQ⟩ := path_cover hP0 hr (hU a (Finset.mem_insert_self _ _))
    refine ⟨F∪H,Finset.mem_union_left _ hF,connected_union hcon hconH hF hH,?_,?_,?_⟩
    · intro P hP
      exact (Finset.mem_union.mp hP).elim (hpatch P) (hpatchH P)
    · intro P hP x hx
      exact (Finset.mem_union.mp hP).elim (fun h => hrF P h x hx) (fun h => hrH P h x hx)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨Q,Finset.mem_union_right _ hQ,haQ⟩
      · obtain ⟨P,hP,hxP⟩ := hcov x hx
        exact ⟨P,Finset.mem_union_left _ hP,hxP⟩

/-- R418 Lemma 4, with the original component defined by reachability along
common-patch edges. The root must lie in a patch (as it does for a nonsingleton
component). Only the model-theoretic transfer hypothesis remains an input. -/
theorem component_compression (G : Subgroup (Equiv.Perm α))
    (patches : Set (Set α))
    (hinv : ∀ g ∈ G, ∀ P ∈ patches, g '' P ∈ patches)
    (htransfer : ∀ S T, S ∈ patches → T ∈ patches → (S ∩ T).Nonempty →
      Transfers G S T ∨ Transfers G T S)
    {r : α} {P0 : Set α} (hP0 : P0 ∈ patches) (hr : r ∈ P0)
    (U D : Finset α)
    (hU : ∀ x ∈ U, Relation.ReflTransGen (CommonPatch patches) r x)
    (hD : ∀ d ∈ D, ¬Relation.ReflTransGen (CommonPatch patches) r d) :
    ∃ (P : Set α) (g : Equiv.Perm α), P ∈ patches ∧ g ∈ G ∧
      (∀ x ∈ U, g x ∈ P) ∧ (∀ d ∈ D, d ∉ P) ∧ (∀ d ∈ D, g d = d) := by
  obtain ⟨F,hF,hcon,hpatch,hrF,hcov⟩ := finite_path_cover hP0 hr U hU
  exact finite_connected_compression G patches hinv htransfer F ⟨P0,hF⟩ hcon hpatch U D hcov
    (fun P hP d hd hdp => hD d hd (hrF P hP d hdp))

end KiwiLean.R418
