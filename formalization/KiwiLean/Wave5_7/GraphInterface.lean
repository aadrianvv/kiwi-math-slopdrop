import KiwiLean.Wave5_7.WheelBags

namespace KiwiLean.Wave5_7
open SimpleGraph Finset
open scoped Classical
variable {V : Type*}

noncomputable def symEnds (e : Sym2 V) : V × V := e.out

theorem subEdge_symEnds (S : Finset (Sym2 V)) (a b : V) :
    subEdge symEnds S a b ↔ s(a,b) ∈ S := by
  constructor
  · rintro ⟨e,he,h|h⟩
    all_goals
      have hh := Sym2.mk_fst_out_snd_out e
      change e.out = _ at h
      rw [h] at hh
      first | rwa [hh] | rwa [Sym2.eq_swap,hh]
  · intro h
    refine ⟨s(a,b),h,?_⟩
    obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (s(a,b)))
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₁ h₂)

theorem reaches_symEnds (S : Finset (Sym2 V)) (a b : V) :
    reaches symEnds S a b ↔ (fromEdgeSet (↑S : Set (Sym2 V))).Reachable a b := by
  rw [reachable_fromEdgeSet_eq_reflTransGen_toRel]
  unfold reaches
  constructor
  · intro h
    exact Relation.ReflTransGen.mono (fun x y h => (subEdge_symEnds S x y).mp h) a b h
  · intro h
    exact Relation.ReflTransGen.mono (fun x y h => (subEdge_symEnds S x y).mpr h) a b h

theorem edgeFinset_sub {G H : SimpleGraph V} [Fintype G.edgeSet] [Fintype H.edgeSet] (h : G ≤ H) :
    G.edgeFinset ⊆ H.edgeFinset := by
  simpa only [← Finset.coe_subset,coe_edgeFinset] using edgeSet_mono h

theorem graph_subFinset {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)}
    (h : S ⊆ G.edgeFinset) : fromEdgeSet (↑S : Set (Sym2 V)) ≤ G := by
  calc fromEdgeSet (↑S : Set (Sym2 V)) ≤ fromEdgeSet G.edgeSet :=
         fromEdgeSet_mono (by simpa only [coe_edgeFinset] using Finset.coe_subset.mpr h)
       _ = G := fromEdgeSet_edgeSet G

theorem subFinset_card (S : Finset (Sym2 V))
    (hf : Fintype (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet) :
    (@edgeFinset _ _ hf).card ≤ S.card := by
  let : Fintype (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet := hf
  apply Finset.card_le_card
  intro e he
  rw [mem_edgeFinset,edgeSet_fromEdgeSet] at he
  exact he.1

theorem symEnds_simple {S : Finset (Sym2 V)} :
    Set.InjOn (fun e => ({(symEnds e).1,(symEnds e).2} : Finset V)) ↑S := by
  intro a _ b _ he
  change ({a.out.1,a.out.2} : Finset V) = {b.out.1,b.out.2} at he
  have ha := Sym2.mk_fst_out_snd_out a
  have hb := Sym2.mk_fst_out_snd_out b
  have h₁ : a.out.1 = b.out.1 ∨ a.out.1 = b.out.2 := by
    have H : a.out.1 ∈ ({a.out.1,a.out.2} : Finset V) := by simp
    rw [he] at H
    simpa using H
  have h₂ : a.out.2 = b.out.1 ∨ a.out.2 = b.out.2 := by
    have H : a.out.2 ∈ ({a.out.1,a.out.2} : Finset V) := by simp
    rw [he] at H
    simpa using H
  by_cases hn : b.out.1 = b.out.2
  · have hh₁ := h₁.elim id (·.trans hn.symm)
    have hh₂ := h₂.elim (·.trans hn) id
    exact ha.symm.trans ((Sym2.eq_iff.mpr (Or.inl ⟨hh₁,hh₂⟩)).trans hb)
  · have ho : a.out.1 ≠ a.out.2 := by
      intro hh
      simp only [hh,Finset.pair_eq_singleton] at he
      have H₁ : b.out.1 ∈ ({b.out.1,b.out.2} : Finset V) := by simp
      have H₂ : b.out.2 ∈ ({b.out.1,b.out.2} : Finset V) := by simp
      rw [← he,mem_singleton] at H₁ H₂
      exact hn (H₁.trans H₂.symm)
    rw [← ha,← hb,Sym2.eq_iff]
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact (ho (h₁.trans h₂.symm)).elim
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₁,h₂⟩
    · exact (ho (h₁.trans h₂.symm)).elim

noncomputable def wheelEdges (d : ℕ) : Finset (Sym2 (WheelV d)) :=
  @edgeFinset _ (wheel d) (Fintype.ofFinite _)

noncomputable def wheelRim {d : ℕ} (hd : 0 < d) : Finset (WheelV d) :=
  Finset.univ.image (rimVertex hd)

theorem wheelRim_card {d : ℕ} (hd : 0 < d) : (wheelRim hd).card = 8*d := by
  rw [wheelRim,Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.fst (Sum.inr.inj h)

noncomputable def wheelBags {d : ℕ} (hd : 0 < d) :
    TreeBags (T:=WheelBagIndex d) symEnds (wheelEdges d) 3 where
  tree := wbTree hd
  isTree := wb_isTree hd
  bag := wbBag hd
  size := wb_bag_size hd
  coversVertex := wb_covers hd
  coversEdge := by
    intro e he
    let : Fintype (wheel d).edgeSet := Fintype.ofFinite _
    have h : (wheel d).Adj e.out.1 e.out.2 := by
      rw [← mem_edgeSet,Sym2.mk_fst_out_snd_out,← mem_edgeFinset]
      change e ∈ @edgeFinset _ (wheel d) (Fintype.ofFinite _)
      exact he
    exact wb_covers_edge hd h
  occurrenceConnected := wb_occurrence hd

/-- The same preservation predicate as the upper bound, on an explicit
width-three family with 8*d terminals. -/
theorem wheel_steiner_lower {d : ℕ} (hd : 0 < d) (H : Finset (Sym2 (WheelV d)))
    (hH : Preserves symEnds (wheelEdges d) H (wheelRim hd)) :
    (wheelRim hd).card ^ 2 / 8 ≤ H.card := by
  let G := fromEdgeSet (↑H : Set (Sym2 (WheelV d)))
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let : Fintype (wheel d).edgeSet := Fintype.ofFinite _
  have hle : G ≤ wheel d := by
    apply graph_subFinset (G:=wheel d)
    exact hH.1
  have hLow : 8*d*d ≤ G.edgeFinset.card := by
    apply wheel_quadratic_lower hd G hle
    intro i K hK hKi hReach
    let : Fintype K.edgeSet := hKi
    let A : Finset _ := {rimVertex hd i,rimVertex hd (opposite i)}
    have hA : A ⊆ wheelRim hd := by
      simp only [A,insert_subset_iff,singleton_subset_iff,wheelRim]
      exact ⟨Finset.mem_image_of_mem _ (mem_univ _),Finset.mem_image_of_mem _ (mem_univ _)⟩
    obtain ⟨U,hUH,hConn,hMin⟩ := hH.2 A hA
    have hKsub : K.edgeFinset ⊆ wheelEdges d := edgeFinset_sub hK
    have hKconn : connects symEnds K.edgeFinset A := by
      intro a ha b hb
      simp only [A,mem_insert,mem_singleton] at ha hb
      rw [reaches_symEnds,coe_edgeFinset,fromEdgeSet_edgeSet]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact hReach
      · exact hReach.symm
      · rfl
    let J := fromEdgeSet (↑U : Set (Sym2 (WheelV d)))
    let hJ : Fintype J.edgeSet := Fintype.ofFinite _
    refine ⟨J,fromEdgeSet_mono (Finset.coe_subset.mpr hUH),
      ⟨hJ,(subFinset_card U hJ).trans (hMin _ hKsub hKconn)⟩,?_⟩
    exact (reaches_symEnds _ _ _).mp (hConn _ (by simp [A]) _ (by simp [A]))
  have hC : G.edgeFinset.card ≤ H.card := subFinset_card H _
  rw [wheelRim_card,show (8*d)^2 = (8*d*d)*8 by ring,Nat.mul_div_cancel _ (by decide : 0 < 8)]
  exact hLow.trans hC

#print axioms wheelBags
#print axioms wheel_steiner_lower
end KiwiLean.Wave5_7
