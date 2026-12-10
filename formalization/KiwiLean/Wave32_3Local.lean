module

public import KiwiLean.Wave32_3Padding
public import KiwiLean.Wave32_3CountingDefs

public section
namespace KiwiLean.Wave32_3

open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {L : Finset (Finset α)}

omit [Fintype α] in
private theorem mem_support {l : Finset α} (hl : l ∈ L) {x : α} :
    l ∈ incidenceSupport L x ↔ x ∈ l := by simp [incidenceSupport, hl]

theorem support_injective_of_resolves (h : Resolves L) (hn : 6 ≤ Fintype.card α) :
    Function.Injective (incidenceSupport L) := by
  intro x y hxy
  have e : ({x} : Finset α) = {y} := resolves_small h hn (by simp) (by simp) (by
    intro l hl
    have eq : x ∈ l ↔ y ∈ l := by rw [← mem_support hl, hxy, mem_support hl]
    by_cases hx : x ∈ l
    · simp [singleton_inter_of_mem, hx, eq.mp hx]
    · have hy := mt eq.mpr hx
      simp [singleton_inter_of_notMem, hx, hy])
  simpa using e

/-- Column lists of length at most three are determined up to order by their
row counts, provided neither list repeats a support. -/
theorem support_lists (h : Resolves L) (hn : 6 ≤ Fintype.card α)
    (X Y : List α) (S T : List (Finset (Finset α)))
    (hX : X.map (incidenceSupport L) = S) (hY : Y.map (incidenceSupport L) = T)
    (hS : S.Nodup) (hT : T.Nodup) (hlen : S.length = T.length)
    (hle : S.length ≤ 3)
    (he : ∀ l ∈ L, S.countP (fun s => decide (l ∈ s)) =
      T.countP (fun s => decide (l ∈ s))) : S.toFinset = T.toFinset := by
  subst S T
  have nx := hS.of_map _
  have ny := hT.of_map _
  simp only [List.length_map] at hlen hle
  have eval (Z : List α) (nz : Z.Nodup) (l : Finset α) (hl : l ∈ L) :
      (Z.toFinset ∩ l).card =
        (Z.map (incidenceSupport L)).countP (fun s => decide (l ∈ s)) := by
    rw [← filter_mem_eq_inter, List.filter_toFinset, List.toFinset_card_of_nodup (nz.filter _),
      List.countP_map, List.countP_eq_length_filter]
    simp only [Function.comp_def, mem_support hl]
  have e := resolves_small (A := X.toFinset) (B := Y.toFinset) h hn
    (by rwa [List.toFinset_card_of_nodup nx, List.toFinset_card_of_nodup ny])
    (by rwa [List.toFinset_card_of_nodup nx])
    (fun l hl => by rw [eval X nx l hl, eval Y ny l hl]; exact he l hl)
  ext s
  simp only [List.mem_toFinset, List.mem_map]
  have em (x : α) : x ∈ X ↔ x ∈ Y := by simpa using (show x ∈ X.toFinset ↔ x ∈ Y.toFinset by rw [e])
  simp only [em]

/-- A collision between short, distinct lists of abstract supports survives an
injective relabeling of rows whenever every prescribed column is present. -/
private theorem forbidden_pattern {k : ℕ} (h : Resolves L) (hn : 6 ≤ Fintype.card α)
    (v : Fin k ↪ Finset α) (S T : List (Finset (Fin k)))
    (ns : S.Nodup) (nt : T.Nodup) (hlen : S.length = T.length) (hle : S.length ≤ 3)
    (hne : S.toFinset ≠ T.toFinset)
    (bal : ∀ i, S.countP (fun s => decide (i ∈ s)) = T.countP (fun s => decide (i ∈ s)))
    (available : ∀ s ∈ S ++ T, ∃ x, incidenceSupport L x = s.map v) : False := by
  classical
  have liftCols (C : List (Finset (Fin k)))
      (hc : ∀ s ∈ C, ∃ x, incidenceSupport L x = s.map v) :
      ∃ X : List α, X.map (incidenceSupport L) = C.map (map v) := by
    induction C with
    | nil => exact ⟨[], rfl⟩
    | cons s C ih =>
      obtain ⟨x,hx⟩ := hc s (by simp)
      obtain ⟨X,hX⟩ := ih fun t ht => hc t (by simp [ht])
      exact ⟨x::X,by simp [hx,hX]⟩
  obtain ⟨X,hX⟩ := liftCols S fun s hs => available s (List.mem_append_left _ hs)
  obtain ⟨Y,hY⟩ := liftCols T fun t ht => available t (List.mem_append_right _ ht)
  have eq := support_lists h hn X Y _ _ hX hY (ns.map (map_injective v))
    (nt.map (map_injective v)) (by simpa) (by simpa) (by
      intro l _
      simp only [List.countP_map,Function.comp_def]
      by_cases hv : ∃ i, v i = l
      · obtain ⟨i,rfl⟩ := hv
        simpa using bal i
      · have hem (s : Finset (Fin k)) : l ∉ s.map v := fun h => by
          obtain ⟨i,_,hi⟩ := mem_map.mp h
          exact hv ⟨i,hi⟩
        simp [hem])
  apply hne
  ext s
  have es := Finset.ext_iff.mp eq (s.map v)
  simpa [map_injective v |>.eq_iff] using es

private def rowLabels (rows : List (Finset α)) (h : rows.Nodup) : Fin rows.length ↪ Finset α :=
  ⟨rows.get, fun _ _ => h.get_inj_iff.mp⟩


private theorem private_leaf {a : Finset α} (ha : a ∈ privateRows L) :
    ∃ x, incidenceSupport L x = {a} := by
  classical
  exact (mem_filter.mp ha).2

omit [Fintype α] in
private theorem linked_comm {a b : Finset α} : linkedRows L a b ↔ linkedRows L b a := by
  simp only [linkedRows,Finset.pair_comm a b]

theorem private_neighbor_of_resolves (h : Resolves L) (hn : 6 ≤ Fintype.card α)
    {b a c : Finset α} (hb : b ∉ privateRows L) (ha : a ∈ privateRows L)
    (hc : c ∈ privateRows L) (hab : linkedRows L a b) (hcb : linkedRows L c b) : a = c := by
  by_contra hac
  have hab' : a ≠ b := fun e => hb (e ▸ ha)
  have hbc' : b ≠ c := fun e => hb (e ▸ hc)
  let v : Fin 3 ↪ Finset α := rowLabels [a,b,c] (by simp [hab',hac,hbc'])
  apply forbidden_pattern h hn v [{0,1},{2}] [{1,2},{0}] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  intro s hs
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp only [map_insert,map_singleton]
  · exact hab
  · exact private_leaf hc
  · exact linked_comm.mp hcb
  · exact private_leaf ha

theorem outer_neighbor_of_resolves (h : Resolves L) (hn : 6 ≤ Fintype.card α)
    {b u v : Finset α} (hb : b ∉ privateRows L)
    (hu : u ∈ neighborRows L) (hv : v ∈ neighborRows L) (hbu : b ≠ u) (hbv : b ≠ v)
    (ebu : linkedRows L b u) (ebv : linkedRows L b v) : u = v := by
  classical
  by_contra huv
  obtain ⟨_,hu',a,ha,eau⟩ := mem_filter.mp hu
  obtain ⟨_,hv',d,hd,edv⟩ := mem_filter.mp hv
  have hau : a ≠ u := fun e => hu' (e ▸ ha)
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have hav : a ≠ v := fun e => hv' (e ▸ ha)
  have hud : u ≠ d := fun e => hu' (e ▸ hd)
  have hbd : b ≠ d := fun e => hb (e ▸ hd)
  have hvd : v ≠ d := fun e => hv' (e ▸ hd)
  by_cases had : a = d
  · subst d
    let labels : Fin 4 ↪ Finset α := rowLabels [a,u,b,v] (by simp [hau,hab,hav,hbu.symm,huv,hbv])
    apply forbidden_pattern h hn labels [{0,1},{2,3}] [{1,2},{0,3}] (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    intro s hs
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [map_insert,map_singleton]
    · exact eau
    · exact ebv
    · exact linked_comm.mp ebu
    · exact edv
  · let labels : Fin 5 ↪ Finset α := rowLabels [a,u,b,v,d]
      (by simp [hau,hab,hav,had,hbu.symm,huv,hud,hbv,hbd,hvd])
    apply forbidden_pattern h hn labels [{0,1},{2,3},{4}] [{1,2},{3,4},{0}]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro s hs
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [map_insert,map_singleton]
    · exact eau
    · exact ebv
    · exact private_leaf hd
    · exact linked_comm.mp ebu
    · exact linked_comm.mp edv
    · exact private_leaf ha

end KiwiLean.Wave32_3
