import KiwiLean.P6b.ExactOrdering
import KiwiLean.P6b.ExactWords

/-! Label the actual vertices by slots in increasing layer order. The
omission set consists of forward pairs only, hence has exactly D, not
2D, elements. Every omitted pair lies on a consecutive boundary. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] {k : ℕ}

def forward (G : SimpleGraph V) (d : V → Fin k) :=
  univ.filter (fun z : V × V ↦ d z.1 < d z.2 ∧ ¬G.Adj z.1 z.2)

theorem card_forward (G : SimpleGraph V) (c : V → I) (r : I ≃ Fin k) :
    (forward G (r ∘ c)).card = missingCount G c := by
  let d := r ∘ c
  let A := forward G d
  let B := univ.filter (fun z : V × V ↦ d z.2 < d z.1 ∧ ¬G.Adj z.2 z.1)
  have he : B.card = A.card := by
    apply card_bij' (fun z _ ↦ z.swap) (fun z _ ↦ z.swap) <;> simp [A,B,forward]
  have hd : Disjoint A B := by
    rw [disjoint_left]
    exact fun _ ha hb ↦ lt_asymm (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  have hh : (univ.filter (fun z : V × V ↦ (missedGraph G c).Adj z.1 z.2)) = A ∪ B := by
    ext z
    simp only [A,B,forward,mem_union,mem_filter,mem_univ,true_and,missedGraph_adj]
    constructor
    · rintro ⟨hn,ha⟩
      have hh' : d z.1 ≠ d z.2 := fun h ↦ hn (r.injective h)
      rcases lt_or_gt_of_ne hh' with h|h
      · exact Or.inl ⟨h,ha⟩
      · exact Or.inr ⟨h,fun h' ↦ ha h'.symm⟩
    · rintro (⟨h,ha⟩|⟨h,ha⟩)
      · exact ⟨fun he' ↦ h.ne (congrArg r he'),ha⟩
      · exact ⟨fun he' ↦ h.ne' (congrArg r he'),fun h' ↦ ha h'.symm⟩
  have ht := (missedGraph G c).two_mul_card_edgeFinset
  rw [hh,card_union_of_disjoint hd,he] at ht
  change A.card = (missedGraph G c).edgeFinset.card
  omega

variable [PartialOrder V] {m : Fin k → ℕ}

def omissions (e : Blocks m ≃ V) :=
  univ.filter (fun z : Blocks m × Blocks m ↦ z.1.1 < z.2.1 ∧ ¬e z.1 < e z.2)

omit [Fintype V] in
theorem mem_omissions (e : Blocks m ≃ V) (x y : Blocks m) :
    (x,y) ∈ omissions e ↔ x.1 < y.1 ∧ ¬e x < e y := by
  simp only [omissions,mem_filter,mem_univ,true_and]

theorem card_omissions (e : Blocks m ≃ V) (c : V → I) (r : I ≃ Fin k)
    (hc : ∀ x, r (c (e x)) = x.1) (hs : ∀ x y, e x < e y → x.1 < y.1) :
    (omissions e).card = missingCount (compGraph V) c := by
  have hh (x y : Blocks m) : (x,y) ∈ omissions e ↔
      (e x,e y) ∈ forward (compGraph V) (r ∘ c) := by
    simp only [mem_omissions,forward,mem_filter,mem_univ,true_and,Function.comp_apply,hc,
      compGraph_adj,not_or]
    exact ⟨fun h ↦ ⟨h.1,h.2,fun hy ↦ h.1.not_ge (hs y x hy).le⟩,fun h ↦ ⟨h.1,h.2.1⟩⟩
  rw [← card_forward _ _ r]
  apply card_bij' (fun z _ ↦ (e z.1,e z.2)) (fun z _ ↦ (e.symm z.1,e.symm z.2))
  · exact fun z hz ↦ (hh _ _).mp hz
  · intro z hz
    apply (hh _ _).mpr
    simpa only [e.apply_symm_apply] using hz
  · intro z _
    simp only [e.symm_apply_apply]
  · intro z _
    simp only [e.apply_symm_apply]

theorem ordered_slots [DecidableEq V] [Fintype I] (c : V → I) (hk : Fintype.card I = k)
    (hi : internalCount (compGraph V) c = 0)
    (hs : ∀ i, 2*missingCount (compGraph V) c < sizes c i) :
    ∃ (r : I ≃ Fin k) (e : Blocks (sizes (r ∘ c)) ≃ V),
      (∀ x, r (c (e x)) = x.1) ∧ (∀ x y, e x < e y → x.1 < y.1) ∧
      (omissions e).card = missingCount (compGraph V) c ∧
      ∀ x y, (x,y) ∈ omissions e → x.1.val + 1 = y.1.val := by
  obtain ⟨r,h₁,h₂⟩ := order_missing c hk hi hs
  let e : Blocks (sizes (r ∘ c)) ≃ V := colorSlots (r ∘ c)
  have hc (x) : r (c (e x)) = x.1 := colorSlots_color (r ∘ c) x.1 x.2
  have he (x y) (h : e x < e y) : x.1 < y.1 := by
    simpa only [hc] using h₁ _ _ h
  refine ⟨r,e,hc,he,card_omissions e c r hc he,?_⟩
  intro x y h
  obtain ⟨hxy,hn⟩ := (mem_omissions _ _ _).mp h
  have h₃ := Fin.lt_def.mp hxy
  have h₄ := mt (h₂ (e x) (e y)) hn
  rw [hc,hc] at h₄
  omega

#print axioms card_forward
#print axioms card_omissions
#print axioms ordered_slots
end
end KiwiLean.P6b.Exact
