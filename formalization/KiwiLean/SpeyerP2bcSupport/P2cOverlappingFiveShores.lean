module

public import KiwiLean.SpeyerP2bcSupport.P2cFiveShoreTypes
public import KiwiLean.SpeyerP2bcSupport.P2cFourCircuitCrossProof

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

theorem overlapping_five_shores_contradiction (M : Matroid E) {C D F : Set E}
    (p : FiveShore M C D) (q : FiveShore M C F)
    (hc : C.ncard=5) (d2 : D.ncard=2) (f2 : F.ncard=2)
    (cd : Disjoint C D) (cf : Disjoint C F) (df : Disjoint D F)
    (hMax : ∀ J,M.IsCircuit J→J.ncard≤5)
    (hShort : ∀ J,(M ／ C).IsCircuit J→J.ncard≤2)
    (nD : ∀ i∈D,(M ／ C).IsNonloop i) (nF : ∀ i∈F,(M ／ C).IsNonloop i)
    (cross : ∀ x∈D,∀ y∈F,¬(M ／ C).IsCircuit {x,y})
    (diff : p.S≠q.S) (overlap : (p.S∩q.S).Nonempty) : False := by
  obtain ⟨x,hxp,hxq⟩ := overlap
  have pNS : ¬p.S⊆q.S := fun H=> diff (preserved_two_set_if_subset H p.card q.card)
  have qNS : ¬q.S⊆p.S := fun H=> diff (preserved_two_set_if_subset H q.card p.card).symm
  obtain ⟨y,hyp,hyn⟩ := not_subset.mp pNS
  have hxy : y≠x := fun e=> hyn (e.symm ▸ hxq)
  have yC := p.sc hyp
  have W2 : ((p.S∪q.S)\{x}).ncard=2 := by
    have H := ncard_union_add_ncard_inter p.S q.S
    have hI : (p.S∩q.S).ncard=1 := by
      have hl := (ncard_pos (s:=p.S∩q.S)).mpr (show (p.S∩q.S).Nonempty from ⟨x,hxp,hxq⟩)
      have hu := ncard_le_ncard (inter_subset_left : p.S∩q.S⊆p.S)
      have pc := p.card
      by_contra he
      have hI : (p.S∩q.S).ncard=2 := by omega
      exact pNS ((preserved_two_set_if_subset inter_subset_left hI pc).symm.subset.trans inter_subset_right)
    have hU := ncard_sdiff_singleton_add_one (show x∈p.S∪q.S from Or.inl hxp)
    have := p.card
    have := q.card
    omega
  have longP : (C\p.S).ncard=3 := by
    have H := ncard_sdiff_add_ncard_of_subset p.sc
    have hc := p.card
    omega
  have longQ : (C\q.S).ncard=3 := by
    have H := ncard_sdiff_add_ncard_of_subset q.sc
    have hc := q.card
    omega
  have nfy : y∉F := fun h=> disjoint_left.mp cf yC h
  have ndy : y∉D := fun h=> disjoint_left.mp cd yC h
  obtain ⟨K,hKU,hK,hyK⟩ := p.short.strong_elimination q.short (Or.inr hxp) (Or.inr hxq)
    (Or.inr hyp) (fun h=> h.elim nfy hyn)
  let W := (p.S∪q.S)\{x}
  have hwC : W⊆C := sdiff_subset.trans (union_subset p.sc q.sc)
  have hKW : K⊆W∪(D∪F) := by
    intro i hi
    have H := hKU hi
    rcases H.1 with (g|g)|(g|g)
    · exact Or.inr (Or.inl g)
    · exact Or.inl ⟨Or.inl g,H.2⟩
    · exact Or.inr (Or.inr g)
    · exact Or.inl ⟨Or.inr g,H.2⟩
  have hKC := hKW.trans (union_subset_union_left _ hwC)
  have KD := contraction_two_group_occupancy M hK hKC cd cf d2 hShort nD cross
  have KF := contraction_two_group_occupancy M hK (by rwa [union_comm F D]) cf cd f2 hShort nF
    (fun x hx y hy=> by rw [pair_comm]; exact cross y hy x hx)
  have recW {L : Set E} (hc : L⊆C) (hL : L⊆K) : L⊆W := by
    intro i hi
    rcases hKW (hL hi) with hW|(hD|hF)
    · exact hW
    · exact (disjoint_left.mp cd (hc hi) hD).elim
    · exact (disjoint_left.mp cf (hc hi) hF).elim
  have nKD : ¬Disjoint K D := by
    intro h
    have H : K⊆C∪F := by
      intro i hi
      rcases hKC hi with l|(l|l)
      · exact Or.inl l
      · exact False.elim (disjoint_left.mp h hi l)
      · exact Or.inr l
    rcases q.all K hK H with e|e|e
    · exact (hKU (e.symm ▸ (p.sc hxp))).2 rfl
    · exact (hKU (e.symm ▸ (Or.inr hxq : x∈F∪q.S))).2 rfl
    · have hL : C\q.S⊆K := e.symm ▸ subset_union_right
      have C₀ := ncard_le_ncard (recW sdiff_subset hL)
      change _≤((p.S∪q.S)\{x}).ncard at C₀
      omega
  have nKF : ¬Disjoint K F := by
    intro h
    have H : K⊆C∪D := by
      intro i hi
      rcases hKC hi with l|(l|l)
      · exact Or.inl l
      · exact Or.inr l
      · exact False.elim (disjoint_left.mp h hi l)
    rcases p.all K hK H with e|e|e
    · exact (hKU (e.symm ▸ (p.sc hxp))).2 rfl
    · exact (hKU (e.symm ▸ (Or.inr hxp : x∈D∪p.S))).2 rfl
    · have H : y∈D∪(C\p.S) := e ▸ hyK
      exact (H.resolve_left ndy).2 hyp
  have inD := KD.resolve_left nKD
  have inF := KF.resolve_left nKF
  have nU : (D∪F).ncard=4 := by rw [ncard_union_eq df,d2,f2]
  have nS : (insert y (D∪F)).ncard=5 := by
    rw [ncard_insert_of_notMem (fun g=> g.elim ndy nfy),nU]
  have sub : insert y (D∪F)⊆K := insert_subset hyK (union_subset inD inF)
  have Keq : K=insert y (D∪F) :=
    (Set.eq_of_subset_of_ncard_le sub (by rw [nS]; exact hMax _ hK)).symm
  obtain ⟨d,hd⟩ := (ncard_pos (s:=D)).mp (by omega)
  obtain ⟨f,hf⟩ := (ncard_pos (s:=F)).mp (by omega)
  have dn : f∉D∪p.S := by
    rintro (g|g)
    · exact disjoint_left.mp df g hf
    · exact disjoint_left.mp cf (p.sc g) hf
  obtain ⟨J,hJU,hJ,hfJ⟩ := hK.strong_elimination p.short (inD hd) (Or.inl hd) (inF hf) dn
  have hJp : J⊆p.S∪(D∪F) := by
    intro i hi
    rcases (hJU hi).1 with l|(l|l)
    · rw [Keq] at l
      exact l.elim (fun h=> Or.inl (h.symm ▸ hyp)) Or.inr
    · exact Or.inr (Or.inl l)
    · exact Or.inl l
  have hg := hJp.trans (union_subset_union_left _ p.sc)
  have nDJ : Disjoint J D := (contraction_two_group_occupancy M hJ hg cd cf d2 hShort nD cross).resolve_right
    (fun h=> (hJU (h hd)).2 rfl)
  have hJF : J⊆C∪F := by
    intro i hi
    rcases hg hi with l|(l|l)
    · exact Or.inl l
    · exact False.elim (disjoint_left.mp nDJ hi l)
    · exact Or.inr l
  have recover {L : Set E} (hL : L⊆C) (hJ₀ : L⊆J) : L⊆p.S := by
    intro i hi
    rcases hJp (hJ₀ hi) with l|(l|l)
    · exact l
    · exact (disjoint_left.mp cd (hL hi) l).elim
    · exact (disjoint_left.mp cf (hL hi) l).elim
  rcases q.all J hJ hJF with e|e|e
  · exact disjoint_left.mp cf (e ▸ hfJ) hf
  · exact qNS (recover q.sc (e.symm ▸ subset_union_right))
  · have K₀ := ncard_le_ncard (recover (show C\q.S⊆C from sdiff_subset) (e.symm ▸ subset_union_right))
    have pC := p.card; omega

#print axioms overlapping_five_shores_contradiction
end KiwiLean.Speyer.Structure.Cells
