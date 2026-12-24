import KiwiLean.P6b.ExactStack
import KiwiLean.P6b.OrdinalOrientation
import KiwiLean.P6c.SparseSwap

/-! A complete cross join with few internal comparisons is ordinal.
Deleting its cross comparisons transfers the global star theorem to it. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6c KiwiLean.P6b.Spread Finset
open scoped Classical
noncomputable section

variable {V I : Type}

def Joined [PartialOrder V] (c : V → I) : Prop :=
  ∃ r : I → ℕ, Function.Injective r ∧
    ∀ x y, c x ≠ c y → (x < y ↔ r (c x) < r (c y))

def UpperStar [PartialOrder V] (c : V → I) : Prop :=
  ∃ z, (∀ x y, c x = c y → x < y → x = z) ∨
    (∀ x y, c x = c y → x < y → y = z)

theorem graph_count_eq {G B : SimpleGraph V} [a : Fintype G.edgeSet] [b : Fintype B.edgeSet]
    (he : G = B) : G.edgeFinset.card = B.edgeFinset.card := by
  subst B
  rw [Subsingleton.elim a b]

variable [Fintype V] [DecidableEq V] [P : PartialOrder V]

theorem joined_of_internal (c : V → I) (hd : missingCount (compGraph V) c = 0)
    (hs : ∀ i, 2*internalCount (compGraph V) c < sizes c i) : Joined c := by
  have hc := (missing_zero _ _).mp hd
  have hm (x : V) (i : I) : x ∈ colorPart c i ↔ c x = i := by simp [colorPart]
  have hu (x : V) (i : I) (hi : i ≠ c x) :
      (∀ a ∈ colorPart c i, a < x) ∨ (∀ a ∈ colorPart c i, x < a) := by
    refine uniform_external_orientation _ _ (fun a ha ↦ hc a x (by rwa [(hm _ _).mp ha])) (hs i) ?_
    intro a ha
    apply le_trans (card_le_card ?_) (internal_degree (compGraph V) c a)
    intro b hb
    obtain ⟨hb,h⟩ := mem_filter.mp hb
    exact mem_neighborsFor.mpr ⟨((hm _ _).mp hb).trans ((hm _ _).mp ha).symm,h⟩
  have hr (x y u v : V) (h : x < y) (hne : c x ≠ c y)
      (hx : c x = c u) (hy : c y = c v) : u < v := by
    have hu' := (hu y (c x) hne).resolve_right (fun g ↦ lt_asymm h (g x ((hm _ _).mpr rfl)))
    have hh := hu' u ((hm _ _).mpr hx.symm)
    exact ((hu u (c y) (by rwa [← hx,ne_comm])).resolve_left
      (fun g ↦ lt_asymm hh (g y ((hm _ _).mpr rfl)))) v ((hm _ _).mpr hy.symm)
  have he (i : I) : ∃ v, c v = i := by
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_lt_of_lt (hs i))
    exact ⟨v,(hm _ _).mp hv⟩
  choose v hv using he
  let r (i : I) := (univ.filter (fun y ↦ y < v i)).card
  have hlt (i j) (hij : v i < v j) : r i < r j := by
    apply card_lt_card
    refine ⟨fun _ hy ↦ mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hy).2).trans hij⟩,?_⟩
    intro he'
    exact (lt_irrefl (v i)) ((mem_filter.mp (he' (mem_filter.mpr ⟨mem_univ _,hij⟩))).2)
  have hf (x y : V) (hne : c x ≠ c y) (h : x < y) : r (c x) < r (c y) :=
    hlt _ _ (hr x y _ _ h hne (hv _).symm (hv _).symm)
  refine ⟨r,?_,fun x y h ↦ ⟨hf x y h,fun hh ↦ ?_⟩⟩
  · intro i j he'
    by_contra hn
    rcases hc (v i) (v j) (by rwa [hv,hv]) with h|h
    · exact (hlt i j h).ne he'
    · exact (hlt j i h).ne he'.symm
  · exact (hc x y h).resolve_right (fun hy ↦ lt_asymm hh (hf y x h.symm hy))

omit [DecidableEq V] in
private theorem comparison_api : comparisonCount V = comparisons V := by
  rw [comparisonCount,Fintype.card_subtype,comparisons]

omit [DecidableEq V] in
theorem parallel_count [Nonempty V] (c : V → I) :
    @comparisonCount V _ (parallelOrder P c) = internalCount (compGraph V) c := by
  rw [comparison_api (P := parallelOrder P c),← @compare_edges V _ (parallelOrder P c) _]
  apply graph_count_eq
  ext x y
  change ((c x = c y ∧ x < y) ∨ (c y = c x ∧ y < x)) ↔ ((x < y ∨ y < x) ∧ c x = c y)
  rw [show c y = c x ↔ c x = c y from eq_comm]
  tauto

omit [Fintype V] [DecidableEq V] in
theorem parallel_star [Nonempty V] (c : V → I) :
    @starComparisons V (parallelOrder P c) ↔ UpperStar c := by
  constructor
  · rintro (h|⟨z,h|h⟩)
    · obtain ⟨z⟩ := ‹Nonempty V›
      exact ⟨z,.inl fun x y he hxy ↦ (h x y ⟨he,hxy⟩).elim⟩
    · exact ⟨z,.inl fun x y he hxy ↦ h x y ⟨he,hxy⟩⟩
    · exact ⟨z,.inr fun x y he hxy ↦ h x y ⟨he,hxy⟩⟩
  · rintro ⟨z,h|h⟩
    · exact .inr ⟨z,.inl fun x y h' ↦ h x y h'.1 h'.2⟩
    · exact .inr ⟨z,.inr fun x y h' ↦ h x y h'.1 h'.2⟩

private theorem scale_upper {a b F N w : ℕ} (hF : 0 < F) (hN : 0 < N)
    (he : b*F = a*N) (hb : b*w ≤ N) :
    a*w ≤ F ∧ (a*w = F ↔ b*w = N) := by
  have hh : N*(a*w) = F*(b*w) := by
    rw [← mul_assoc,mul_comm N,← he,mul_comm b F,mul_assoc]
  refine ⟨le_of_mul_le_mul_left ?_ hN,?_⟩
  · rw [hh,mul_comm N F]
    exact Nat.mul_le_mul_left _ hb
  · constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hF (by rw [← hh,h,mul_comm])
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hN (by rw [hh,h,mul_comm])

variable [Nonempty V] [Fintype I] [LinearOrder I] [Nonempty I]

theorem joined_upper (c : V → I) (hs : ∀ i, 0 < sizes c i) (hj : Joined c) :
    extensions V * (internalCount (compGraph V) c + 1) ≤ (∏ i, (sizes c i).factorial) ∧
    (extensions V * (internalCount (compGraph V) c + 1) = (∏ i, (sizes c i).factorial) ↔
      UpperStar c) := by
  obtain ⟨r,hr,hcross⟩ := hj
  have he := stack_transfer c r hr hs (parallelOrder P c) P (fun _ _ h ↦ h.1) (by
    intro x y
    by_cases h : c x = c y
    · change x < y ↔ (c x = c y ∧ x < y) ∨ r (c x) < r (c y)
      simp [h]
    · change x < y ↔ (c x = c y ∧ x < y) ∨ r (c x) < r (c y)
      simp [h,hcross x y h])
  have hb := @sparse_comparison_bound V (parallelOrder P c) _ _
  have hh := @sparse_comparison_eq_iff V (parallelOrder P c) _ _
  rw [parallel_count] at hb hh
  rw [parallel_star] at hh
  obtain ⟨h₁,h₂⟩ := scale_upper (prod_pos fun _ _ ↦ Nat.factorial_pos _) (Nat.factorial_pos _) he hb
  exact ⟨h₁,h₂.trans hh⟩

#print axioms joined_of_internal
#print axioms parallel_count
#print axioms joined_upper
end
end KiwiLean.P6b.Exact
