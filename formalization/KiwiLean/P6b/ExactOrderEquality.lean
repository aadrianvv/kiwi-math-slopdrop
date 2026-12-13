import KiwiLean.P6b.ExactPartitionMinimum

/-! Equality as equality of partial orders, not just of cross
comparison counts. The equivalence e chooses the chain labels. -/
namespace KiwiLean.P6b.Exact
noncomputable section

variable {V I : Type} [O : PartialOrder V] [Fintype I] [DecidableEq I]
  {m : I → ℕ} {a b : I} {i j s t d : ℕ}

theorem order_of_demand (e : Blocks m ≃ V) (hc : ChainBoxes e) (hab : a ≠ b)
    (he : demands e = rectangle a b i j) :
    O = rectangleOrder e hab i j := by
  apply PartialOrder.ext_lt
  intro x y
  obtain ⟨⟨c,u⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨f,v⟩,rfl⟩ := e.surjective y
  change e ⟨c,u⟩ < e ⟨f,v⟩ ↔ rectRel a b i j (e.symm (e ⟨c,u⟩)) (e.symm (e ⟨f,v⟩))
  rw [e.symm_apply_apply,e.symm_apply_apply]
  by_cases h : c = f
  · subst f
    constructor
    · exact fun h' ↦ Or.inl ⟨rfl,Fin.lt_def.mp ((hc c).lt_iff_lt.mp h')⟩
    · rintro (h'|h')
      · exact hc c (Fin.lt_def.mpr h'.2)
      · exact (hab (h'.1.symm.trans h'.2.1)).elim
  · have H : ((c,f),u.val+1,m f-v.val) ∈ rectangle a b i j ↔ e ⟨c,u⟩ < e ⟨f,v⟩ := by
      rw [← he,mem_demands,and_iff_right h]
    rw [← H,mem_rectangle]
    constructor
    · rintro ⟨rfl,rfl,_,hu,_,hv⟩
      exact Or.inr ⟨rfl,rfl,hu,hv⟩
    · rintro (h'|⟨ha,hb,hu,hv⟩)
      · exact (h h'.1).elim
      change c = a at ha
      change f = b at hb
      subst c f
      exact ⟨rfl,rfl,Nat.succ_pos _,hu,Nat.sub_pos_of_lt v.isLt,hv⟩

def BestChainOrder (e : Blocks m ≃ V) (s t d : ℕ) :=
  ∃ (a b : I) (hab : a ≠ b),
    ((O = rectangleOrder e hab 1 d ∧ BestOrientation (m a) (m b) s t d) ∨
     (O = rectangleOrder e hab d 1 ∧ BestOrientation (m b) (m a) s t d))

theorem best_iff_order (e : Blocks m ≃ V) (hc : ChainBoxes e) (hd : 1 ≤ d) (ht : d ≤ t)
    (hpair : LeastPair m s t) :
    BestDemand m (demands e) s t d ↔ BestChainOrder e s t d := by
  constructor
  · rintro ⟨a,b,hab,he⟩
    refine ⟨a,b,hab,?_⟩
    rcases he with ⟨he,h⟩|⟨he,h⟩
    · exact Or.inl ⟨order_of_demand e hc hab he,h⟩
    · exact Or.inr ⟨order_of_demand e hc hab he,h⟩
  · rintro ⟨a,b,hab,he⟩
    have hh := ht.trans (hpair a b hab).1
    have ha := hh.trans (min_le_left _ _)
    have hb := hh.trans (min_le_right _ _)
    refine ⟨a,b,hab,?_⟩
    rcases he with ⟨he,h⟩|⟨he,h⟩
    · left
      refine ⟨?_,h⟩
      rw [he]
      exact (rectangle_data e hab (hd.trans ha) hb).2
    · right
      refine ⟨?_,h⟩
      rw [he]
      exact (rectangle_data e hab ha (hd.trans hb)).2

#print axioms order_of_demand
#print axioms best_iff_order
end
end KiwiLean.P6b.Exact
