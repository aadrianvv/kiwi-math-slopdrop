import KiwiLean.P25a.UniformPalette

/-! R407. Reduction of the single-entry criteria to the tuple criteria.
A bad coordinate interval already breaks the row on a slightly larger
open interval. The fixed padding can be removed by triviality. -/

namespace KiwiLean.P25a.TupleLaws
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I J : ℚ → α} {S : Set ℚ} {D : Finset α}

private theorem restrict_iff :
    TI G (single (I ∘ (Subtype.val : S → ℚ))) D ↔ OrbitIndiscernibleOn G I S D := by
  rw [single_iff]
  constructor
  · intro h n p q hp hq
    let m (f : Fin n ↪o ℚ) (hf : ∀ i, f i ∈ S) : Fin n ↪o S :=
      .ofStrictMono (fun i => ⟨f i,hf i⟩) (fun _ _ lt => f.strictMono lt)
    exact h n (m p hp) (m q hq) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  · intro h n p q _ _
    exact h n (p.trans (OrderEmbedding.subtype _)) (q.trans (OrderEmbedding.subtype _))
      (fun i => (p i).property) (fun i => (q i).property)

private theorem open_order (s : Endless S) :
    Nonempty S ∧ NoMinOrder S ∧ NoMaxOrder S := by
  refine ⟨s.1.to_subtype,⟨fun x => ?_⟩,⟨fun x => ?_⟩⟩
  · obtain ⟨z,hz,lt⟩ := (s.2 _ x.property).1
    exact ⟨⟨z,hz⟩,lt⟩
  · obtain ⟨z,hz,lt⟩ := (s.2 _ x.property).2
    exact ⟨⟨z,hz⟩,lt⟩

private theorem exterior (i : OrbitIndiscernibleOn G I Set.univ ∅)
    (conv : S.OrdConnected) {T : Set ℚ} (dis : Disjoint S T) :
    IndiscOverSet G I S (I '' T) := by
  classical
  intro E sub
  rw [← empty_union E]
  apply convex_gap_indiscernible i conv
  intro y hy
  obtain ⟨x,hx,rfl⟩ := sub hy
  exact ⟨x,fun a => Set.disjoint_left.mp dis a hx,rfl⟩

variable (h : TupleLaws G)
include h

theorem endless (i : OrbitIndiscernibleOn G I Set.univ ∅) : EndlessTrivial G I := by
  intro T t E he
  obtain ⟨_,_,_⟩ := open_order t
  exact restrict_iff.mp (h.trivial (restrict_iff.mpr (i.mono (Set.subset_univ T))) E
    (fun x hx => restrict_iff.mpr (he x hx)))

theorem no_double (i : OrbitIndiscernibleOn G I Set.univ ∅)
    (j : OrbitIndiscernibleOn G J Set.univ ∅) : NoDoubleBreak G I J := by
  intro S T s t a b y
  obtain ⟨_,_,_⟩ := open_order s
  obtain ⟨_,_,_⟩ := open_order t
  refine (h.exclusion (restrict_iff.mpr (i.mono (Set.subset_univ S)))
    (restrict_iff.mpr (j.mono (Set.subset_univ T))) ?_ ?_ y).imp
    restrict_iff.mp restrict_iff.mp
  · intro x _
    exact restrict_iff.mpr (a {J x} (fun _ hz => ⟨x,x.property,(mem_singleton.mp hz).symm⟩))
  · intro x _
    exact restrict_iff.mpr (b {I x} (fun _ hz => ⟨x,x.property,(mem_singleton.mp hz).symm⟩))

private theorem broken_gap (ind : OrbitIndiscernibleOn G I Set.univ ∅)
    {x : α} {a b u v : ℚ} (bad : BadSingletonInterval G I x a b) (ua : u < a) (bv : b < v) :
    ∃ S : Set ℚ, S ⊆ Set.Ioo u v ∧ S.OrdConnected ∧ Endless S ∧
      ¬ OrbitIndiscernibleOn G I S {x} := by
  classical
  obtain ⟨ab,n,p,q,i,rfl,rfl,eq,no⟩ := bad
  let L := insert u ((indexBlock p).filter (· < p i))
  let R := insert v ((indexBlock p).filter (q i < ·))
  let l := L.max' (insert_nonempty _ _)
  let r := R.min' (insert_nonempty _ _)
  have lp : l < p i := (mem_insert.mp (show l ∈ L from L.max'_mem _)).elim
    (fun e => e.symm ▸ ua) (fun m => (mem_filter.mp m).2)
  have qr : q i < r := (mem_insert.mp (show r ∈ R from R.min'_mem _)).elim
    (fun e => e.symm ▸ bv) (fun m => (mem_filter.mp m).2)
  let S := Set.Ioo l r
  have ps : p i ∈ S := ⟨lp,ab.trans qr⟩
  have qs : q i ∈ S := ⟨lp.trans ab,qr⟩
  have st : Endless S := by
    refine ⟨⟨_,ps⟩,fun z hz => ?_⟩
    obtain ⟨c,hc,cz⟩ := exists_between hz.1
    obtain ⟨d,zd,hd⟩ := exists_between hz.2
    exact ⟨⟨c,⟨hc,cz.trans hz.2⟩,cz⟩,⟨d,⟨hz.1.trans zd,hd⟩,zd⟩⟩
  refine ⟨S,fun z hz => ⟨lt_of_le_of_lt (L.le_max' u (mem_insert_self _ _)) hz.1,
    lt_of_lt_of_le hz.2 (R.min'_le v (mem_insert_self _ _))⟩,Set.ordConnected_Ioo,st,?_⟩
  intro good
  let E := (univ.erase i).image (I ∘ p)
  have outside : (E : Set α) ⊆ I '' Sᶜ := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    refine ⟨p j,?_,rfl⟩
    intro hjS
    have mem : p j ∈ indexBlock p := mem_map_of_mem p.toEmbedding (mem_univ j)
    rcases (mem_erase.mp hj).1.lt_or_gt with lt|lt
    · exact (not_lt_of_ge (L.le_max' (p j) (mem_insert_of_mem
        (mem_filter.mpr ⟨mem,p.strictMono lt⟩)))) hjS.1
    have less : q i < p j := by rw [eq j lt.ne']; exact q.strictMono lt
    exact (not_lt_of_ge (R.min'_le (p j) (mem_insert_of_mem
      (mem_filter.mpr ⟨mem,less⟩)))) hjS.2
  have all : OrbitIndiscernibleOn G I S (insert x E) := by
    apply h.endless ind _ st
    intro z hz
    rcases mem_insert.mp hz with rfl|e
    · exact good
    exact exterior ind Set.ordConnected_Ioo disjoint_compl_right {z}
      (fun _ hw => outside ((mem_singleton.mp hw).symm ▸ e))
  let pt (z : ℚ) : Fin 1 ↪o ℚ :=
    .ofStrictMono (fun _ => z) (fun _ _ lt => (lt.ne (Subsingleton.elim _ _)).elim)
  obtain ⟨g,hg,fg,d⟩ := all 1 (pt (p i)) (pt (q i)) (fun _ => ps) (fun _ => qs)
  apply no
  refine ⟨g,hg,fun _ hz => fg _ (mem_insert.mpr (.inl (mem_singleton.mp hz))),fun j => ?_⟩
  by_cases ji : j = i
  · subst j; exact d 0
  · simp only [Function.comp_apply,← eq j ji]
    exact fg _ (mem_insert_of_mem (mem_image_of_mem (I ∘ p) (mem_erase.mpr ⟨ji,mem_univ j⟩)))

theorem cuts (ind : OrbitIndiscernibleOn G I Set.univ ∅) : OneCutProfiles G I := by
  intro x
  apply one_exception_cut_of_intersecting_intervals
  intro a b c d left right lt
  obtain ⟨m,bm,mc⟩ := exists_between lt
  obtain ⟨l,la⟩ := exists_lt a
  obtain ⟨r,dr⟩ := exists_gt d
  obtain ⟨S,ls,sc,se,bs⟩ := h.broken_gap ind left la bm
  obtain ⟨T,rt,tc,te,bt⟩ := h.broken_gap ind right mc dr
  have dis : Disjoint S T := Set.disjoint_left.mpr fun _ hs ht =>
    lt_asymm (ls hs).2 (rt ht).1
  exact (h.no_double ind ind S T se te (exterior ind sc dis)
    (exterior ind tc dis.symm) x).elim bs bt

theorem sequences : SequenceLaws G :=
  ⟨fun s => h.cuts s.1,fun s => h.endless s.1,fun s t => h.no_double s.1 t.1⟩

#print axioms sequences
end KiwiLean.P25a.TupleLaws
