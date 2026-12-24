import KiwiLean.P6b.ExactPosetShape
import KiwiLean.P6b.MissingDirection

/-! Topological sort of the antichain classes, using the direction
and intermediate-layer criteria for nearly complete joins. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [PartialOrder V]

def Before (c : V → I) (i j : I) := ∃ x y, c x = i ∧ c y = j ∧ x < y

omit [DecidableEq V] [PartialOrder V] in
private theorem color_mem (c : V → I) (x : V) (i : I) :
    x ∈ colorPart c i ↔ c x = i := by simp [colorPart]

variable {c : V → I} {i j : I}

omit [DecidableEq V] in
theorem Before.ne (h : Before c i j) (hi : internalCount (compGraph V) c = 0) : i ≠ j := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  exact fun hij ↦ (internal_zero _ _).mp hi x y (.inl hxy) (hx.trans (hij.trans hy.symm))

omit [DecidableEq V] in
theorem before_total (h : i ≠ j)
    (hs : ∀ a, 2*missingCount (compGraph V) c < sizes c a) :
    Before c i j ∨ Before c j i := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt (hs i))
  have hi := (color_mem _ _ _).mp hx
  have hh : (crossMiss (compGraph V) c x).card < (colorPart c j).card :=
    (missing_degree _ _ _).trans_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt (hs j))
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card hh
  have hj := (color_mem _ _ _).mp hy
  have hxy : (compGraph V).Adj x y := by
    by_contra hb
    exact hy' (mem_crossMiss.mpr ⟨by rwa [hi,hj],hb⟩)
  rcases hxy with hh|hh
  · exact Or.inl ⟨x,y,hi,hj,hh⟩
  · exact Or.inr ⟨y,x,hj,hi,hh⟩

theorem Before.asymm (h : Before c i j) (hi : internalCount (compGraph V) c = 0)
    (hs : ∀ a, 2*missingCount (compGraph V) c < sizes c a) : ¬ Before c j i := by
  have hne := h.ne hi
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  rintro ⟨u,v,hu,hv,huv⟩
  have ha (a : I) : ∀ x ∈ colorPart c a, ∀ y ∈ colorPart c a, ¬x < y := by
    intro w hw z hz hwz
    exact (internal_zero _ _).mp hi w z (.inl hwz)
      (((color_mem _ _ _).mp hw).trans ((color_mem _ _ _).mp hz).symm)
  have he := antichain_join_direction (colorPart c i) (colorPart c j)
    ⟨x,(color_mem _ _ _).mpr hx⟩ (ha _) (ha _) (hs j) (by
      intro a h₁
      apply le_trans (card_le_card ?_) (missing_degree (compGraph V) c a)
      intro b hb
      obtain ⟨h₂,h₃,h₄⟩ := mem_filter.mp hb
      exact mem_crossMiss.mpr ⟨by rwa [(color_mem _ _ _).mp h₁,(color_mem _ _ _).mp h₂],
        fun h ↦ h.elim h₃ h₄⟩)
  rcases he with he|he
  · exact huv.not_ge (he v ((color_mem _ _ _).mpr hv) u ((color_mem _ _ _).mpr hu) (.inr huv)).le
  · exact hxy.not_ge (he x ((color_mem _ _ _).mpr hx) y ((color_mem _ _ _).mpr hy) (.inl hxy)).le

theorem through_color {a b : V} (h : Before c (c a) i) (h' : Before c i (c b))
    (hi : internalCount (compGraph V) c = 0)
    (hs : ∀ j, 2*missingCount (compGraph V) c < sizes c j) : a < b := by
  apply outer_layers_complete (colorPart c i) (hs i)
  · apply le_trans (card_le_card ?_) (missing_degree (compGraph V) c a)
    intro z hz
    obtain ⟨hz,haz⟩ := mem_filter.mp hz
    have hc := (color_mem _ _ _).mp hz
    refine mem_crossMiss.mpr ⟨fun he ↦ h.ne hi (he.trans hc),?_⟩
    exact fun he ↦ he.elim haz (fun hh ↦ h.asymm hi hs ⟨z,a,hc,rfl,hh⟩)
  · apply le_trans (card_le_card ?_) (missing_degree (compGraph V) c b)
    intro z hz
    obtain ⟨hz,hzb⟩ := mem_filter.mp hz
    have hc := (color_mem _ _ _).mp hz
    refine mem_crossMiss.mpr ⟨fun he ↦ h'.ne hi (hc.symm.trans he.symm),?_⟩
    exact fun he ↦ he.elim (fun hh ↦ h'.asymm hi hs ⟨b,z,rfl,hc,hh⟩) hzb

theorem Before.trans {k : I} (h : Before c i j) (h' : Before c j k)
    (hi : internalCount (compGraph V) c = 0)
    (hs : ∀ a, 2*missingCount (compGraph V) c < sizes c a) : Before c i k := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  obtain ⟨z,w,hz,hw,hzw⟩ := h'
  exact ⟨x,w,hx,hw,through_color (i := j) ⟨x,y,rfl,hy,hxy⟩ ⟨z,w,hz,rfl,hzw⟩ hi hs⟩

#print axioms through_color
#print axioms Before.trans
end
end KiwiLean.P6b.Exact
