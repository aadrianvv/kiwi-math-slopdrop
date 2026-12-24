import OAI.RepresentationTheory.Saxl.Main
/-! A reserve diagram is never consumed by a prescribed strip sweep. The least
possible residual consists exactly of the reserves and rows beyond q. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl Finset

def shaveRows (μ : YoungDiagram) (q : ℕ) : YoungDiagram where
  cells := μ.cells.filter fun z=>(z.1+q,z.2)∈μ
  isLowerSet := by intro x y hxy hy; have H := Finset.mem_filter.mp hy
                   exact Finset.mem_filter.mpr ⟨μ.isLowerSet hxy H.1,μ.up_left_mem (Nat.add_le_add_right hxy.1 _) hxy.2 H.2⟩

@[simp] theorem shave_mem {μ : YoungDiagram} {q i j : ℕ} : (i,j)∈shaveRows μ q ↔ (i+q,j)∈μ :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨μ.up_left_mem (by omega) le_rfl h,h⟩⟩
@[simp] lemma shave_zero (μ : YoungDiagram) : shaveRows μ 0=μ := by apply SetLike.ext; rintro ⟨i,j⟩; simp
lemma shave_le (μ : YoungDiagram) (q) : shaveRows μ q≤μ := by intro z hz; exact (Finset.mem_filter.mp hz).1
@[simp] lemma shave_shave (μ : YoungDiagram) (q t : ℕ) : shaveRows (shaveRows μ q) t=shaveRows μ (t+q) := by apply SetLike.ext; rintro ⟨i,j⟩; simp [Nat.add_assoc]
lemma shave_sup (μ ν : YoungDiagram) (q) : shaveRows (μ⊔ν) q=shaveRows μ q⊔shaveRows ν q := by
  apply SetLike.ext; rintro ⟨i,j⟩; simp only [shave_mem,YoungDiagram.mem_sup]

lemma strip_of_shave {μ ν : YoungDiagram} (h : ν≤μ) (hs : shaveRows μ 1≤ν) : HorizontalStrip ν μ := by
  refine ⟨h,?_⟩; rintro ⟨i,j⟩ hx hnx ⟨k,l⟩ hy hny he; change j=l at he; subst l
  by_cases hi : i<k
  · exact False.elim (hnx (hs (shave_mem.mpr (μ.up_left_mem hi le_rfl hy))))
  by_cases hk : k < i
  · exact False.elim (hny (hs (shave_mem.mpr (μ.up_left_mem hk le_rfl hx))))
  have : i=k := by omega
  subst k; rfl

theorem bounded_strip_chain (q : ℕ) {μ ν : YoungDiagram} (h : ν≤μ) (hs : shaveRows μ q≤ν) :
    ∃ bs : List ℕ, bs.length=q ∧ SizedStripChain bs ν μ := by
  induction q generalizing μ with
  | zero => rw [shave_zero] at hs; have e := le_antisymm h hs; subst μ; exact ⟨[],rfl,.nil ν⟩
  | succ q ih =>
    let η := ν⊔shaveRows μ 1
    have he : η≤μ := sup_le h (shave_le _ _)
    have hb : shaveRows η q≤ν := by rw [show η=ν⊔shaveRows μ 1 from rfl,shave_sup,shave_shave]; exact sup_le (shave_le _ _) hs
    obtain ⟨bs,len,H⟩ := ih (μ:=η) le_sup_left hb
    have cc : η.card≤μ.card := Finset.card_le_card he
    exact ⟨bs++[μ.card-η.card],by simp [len],.snoc H (strip_of_shave he le_sup_right) (by omega)⟩

private lemma add_one_between {α μ : YoungDiagram} (h : α≤μ) (hc : α.card<μ.card) : ∃ β : YoungDiagram,α≤β ∧ β≤μ ∧ β.card=α.card+1 := by
  classical
  let P := μ.cells\α.cells
  have Pn : P.Nonempty := by by_contra hn; have he := Finset.not_nonempty_iff_eq_empty.mp hn; have hs : μ.cells⊆α.cells := Finset.sdiff_eq_empty_iff_subset.mp he; exact (Nat.not_le_of_lt hc) (Finset.card_le_card hs)
  obtain ⟨x,hx,hm⟩ := P.exists_min_image (fun z : ℕ×ℕ=>z.1+z.2) Pn
  obtain ⟨xm,xa⟩ := Finset.mem_sdiff.mp hx
  have down:IsLowerSet ((insert x α.cells : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)):=by
    intro b a hab hb
    rcases Finset.mem_insert.mp hb with eq|hit
    · subst b
      by_cases eq : a=x
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · apply Finset.mem_insert.mpr
        right
        by_contra nah
        have ph : a∈P := Finset.mem_sdiff.mpr ⟨μ.isLowerSet hab xm,nah⟩
        have y:=hm a ph
        have h₁:=hab.1
        have h₂:=hab.2
        exact eq (Prod.ext (by omega) (by omega))
    · exact Finset.mem_insert.mpr (Or.inr (α.isLowerSet hab hit))
  let β : YoungDiagram := ⟨insert x α.cells,down⟩
  refine ⟨β,fun p hp=>Finset.mem_insert.mpr (Or.inr hp),?_,Finset.card_insert_of_notMem xa⟩
  intro p hp; rcases Finset.mem_insert.mp hp with he|ha
  · rw [he]; exact (YoungDiagram.mem_cells _).mp xm
  · exact h ha

theorem resize_between {α μ : YoungDiagram} (h : α≤μ) (k : ℕ) (hl : α.card≤k) (hu : k≤μ.card) :
    ∃ β : YoungDiagram, α≤β ∧ β≤μ ∧ β.card=k := by
  induction k with
  | zero => exact ⟨α,le_rfl,h,by omega⟩
  | succ k ih =>
    by_cases eq : α.card=k+1
    · exact ⟨α,le_rfl,h,eq⟩
    obtain ⟨β,hb,bm,hbc⟩ := ih (by omega) (by omega)
    obtain ⟨γ,hg,gm,gc⟩ := add_one_between bm (by omega)
    exact ⟨γ,hb.trans hg,gm,by omega⟩

theorem choose_reserved_strip_chain (q k : ℕ) {μ δ : YoungDiagram} (hδ : δ≤μ) (hk : k≤μ.card)
    (hcap : (δ⊔shaveRows μ q).card≤k) : ∃ (ν : YoungDiagram) (bs : List ℕ),δ≤ν ∧ ν.card=k ∧ bs.length=q ∧ SizedStripChain bs ν μ := by
  obtain ⟨ν,M,hv,hc⟩ := resize_between (sup_le hδ (shave_le _ _)) k hcap hk
  obtain ⟨bs,hl,H⟩ := bounded_strip_chain q hv (le_sup_right.trans M)
  exact ⟨ν,bs,le_sup_left.trans M,hc,hl,H⟩

#print axioms choose_reserved_strip_chain
end
end KiwiLean.S0047.Cut
