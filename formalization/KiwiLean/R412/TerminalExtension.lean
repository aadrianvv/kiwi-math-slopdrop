import KiwiLean.R412.WeightedTree
import KiwiLean.R412.StarContinuity

/-!
# R412 §6: terminal extensions force distinct balancing leaves

For an internal root there are leaves in opposite directions from the
root. Thus the common root length can be taken to be zero in the
self-pair comparison. A terminal length greater than four times the
uniform root-path score bound already suffices.
-/

set_option autoImplicit false
open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.TreeCuts

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

abbrev Leaves (G : SimpleGraph V) [G.LocallyFinite] := {x : V // G.degree x = 1}

variable (T : SplitTree V G.edgeSet) {o : V} {U M : ℝ}

theorem terminal_cut (ho : G.degree o ≠ 1) {x y : V} (hx : G.degree x = 1)
    (hy : G.Adj x y) :
    cut G o ⟨s(x,y),(G.mem_edgeSet).mpr hy⟩ x = true := by
  apply decide_eq_true
  intro h
  have hn : x ≠ o := fun he => ho (he ▸ hx)
  obtain ⟨p⟩ := h.symm
  have ha := p.adj_snd (p.not_nil_of_ne hn)
  obtain ⟨hz,hz'⟩ := deleteEdges_adj.mp ha
  have he := (degree_eq_one_iff_existsUnique_adj.mp hx).unique hz hy
  exact hz' (by rw [he]; exact Set.mem_singleton _)

variable [Fintype G.edgeSet]

theorem terminal_lower (hs : T.side = cut G o) (hid : ∀ e, s(T.u e,T.v e) = e.val)
    (ho : G.degree o ≠ 1) (ht : ∀ e, G.degree (T.v e) = 1 → U ≤ T.cost e)
    (x : Leaves G) : U ≤ pdist T.metric o x.val := by
  obtain ⟨y,hy,_⟩ := degree_eq_one_iff_existsUnique_adj.mp x.property
  let e : G.edgeSet := ⟨s(x.val,y),(G.mem_edgeSet).mpr hy⟩
  have hx : T.side e x.val = true := hs ▸ terminal_cut ho x.property hy
  have hv : T.v e = x.val := by
    rcases Sym2.eq_iff.mp (hid e : s(T.u e,T.v e) = s(x.val,y)) with he|he
    · rw [← he.1,T.start] at hx
      contradiction
    · exact he.2
  have hh := ht e (by rw [hv]; exact x.property)
  rw [← hv,pdist_sym,T.across e o,hs,cut_root]
  simp only [Bool.false_eq_true,ite_false]
  exact le_add_of_nonneg_of_le (pdist_nn _ _ _) hh

theorem root_pair [Nontrivial V] (hG : G.IsTree)
    (hr : ∀ e, T.side e o = false) (hid : ∀ e, s(T.u e,T.v e) = e.val)
    (hl : T.spans (fun x : Leaves G => x.val)) :
    ∃ a b : Leaves G, pdist T.metric o a.val + pdist T.metric o b.val =
      pdist T.metric a.val b.val := by
  obtain ⟨v,hv⟩ := hG.connected.preconnected.exists_adj_of_nontrivial o
  let e : G.edgeSet := ⟨s(o,v),(G.mem_edgeSet).mpr hv⟩
  have he : T.u e = o := by
    rcases Sym2.eq_iff.mp (hid e : s(T.u e,T.v e) = s(o,v)) with he|he
    · exact he.1
    have hh := hr e
    rw [← he.2,T.finish] at hh
    contradiction
  obtain ⟨a,ha⟩ := hl e false
  obtain ⟨b,hb⟩ := hl e true
  have hn : T.side e a.val ≠ T.side e b.val := by rw [ha,hb]; decide
  exact ⟨a,b,he ▸ T.between hn⟩

omit [G.LocallyFinite] in
theorem score_bound {z : G.edgeSet → ℝ} (hz : ∀ e, |z e| ≤ M) (x : V) :
    |T.rootScore z x| ≤ (Fintype.card G.edgeSet:ℝ) * M := by
  have hh := T.rootScore_close z (fun _ => 0) x
  have h₀ : T.rootScore (fun _ => 0) x = 0 := by simp [SplitTree.rootScore]
  simp only [h₀,sub_zero] at hh
  have he : ∑ e, |z e| ≤ ∑ _e : G.edgeSet, M := sum_le_sum fun e _ => hz e
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact hh.trans he

theorem strict_self [Nontrivial V] (hG : G.IsTree)
    (hs : T.side = cut G o) (hid : ∀ e, s(T.u e,T.v e) = e.val)
    (hl : T.spans (fun x : Leaves G => x.val)) (ho : G.degree o ≠ 1)
    (ht : ∀ e, G.degree (T.v e) = 1 → U ≤ T.cost e)
    (hu : 4*((Fintype.card G.edgeSet:ℝ)*M) < U)
    (z : G.edgeSet → ℝ) (hz : ∀ e, |z e| ≤ M) :
    let leaf := fun x : Leaves G => x.val
    let r := T.radii o leaf z
    ∀ i, ∃ j k, pairScore T.metric leaf r i i < pairScore T.metric leaf r j k := by
  obtain ⟨a,b,h⟩ := root_pair T hG (o := o) (by rw [hs]; exact cut_root _ _) hid hl
  exact diagonal_inferior T.metric (fun x : Leaves G => x.val) o (fun x => T.rootScore z x.val)
    (I := 0) (by simpa using hu) (fun _ => score_bound T hz _) (terminal_lower T hs hid ho ht)
    ⟨a,b,by linarith⟩

end KiwiLean.R412.TreeCuts
