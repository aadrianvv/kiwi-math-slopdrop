import KiwiLean.P25a.Exponential

/-! R407. Split the whole domain using only a finite sample W to
choose the cuts. A terminal region meets W in boundedly many points.
Within it every finite tuple move over one small guard is possible
while fixing an arbitrary finite part of the exterior. This property
survives intersection with either child at a new cut. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {k : ℕ} {F E : Finset α} {X Y : Set α}

def Region (G : GroupOn α) (F : Finset α) (Y : Set α) :=
  ∀ (V W : Finset α) (g : Equiv.Perm α), g ∈ residual (guard G F) →
    (∀ a ∈ V, a ∈ Y) → (∀ a ∈ V, g a ∈ Y) → (∀ a ∈ W, a ∉ Y) →
    ∃ f ∈ G, (∀ a ∈ V, f a = g a) ∧ ∀ a ∈ W, f a = a

theorem Region.top (cl : Closed G) : Region G ∅ Set.univ := by
  intro V W g hg _ _ out
  exact ⟨g,(residual_le (cl.fix _) hg).1,fun _ _ => rfl,
    fun a ha => (out a ha (Set.mem_univ _)).elim⟩

theorem Region.child (p : Region G F Y) (step : Independent G F E X) :
    Region G E (Y ∩ X) := by
  classical
  intro V W g hg vin gout ext
  obtain ⟨f,hf,move,off⟩ := step V g hg (fun a ha => (vin a ha).2)
    (fun a ha => (gout a ha).2)
  have fixed (a) (ha : a ∈ side W Y) : f a = a := by
    obtain ⟨aw,ay⟩ := mem_side.mp ha
    exact off a (fun ax => ext a aw ⟨ay,ax⟩)
  have small : ∀ a ∈ V ∪ side W Y, a ∈ Y :=
    fun a ha => (mem_union.mp ha).elim (fun h => (vin a h).1) (fun h => (mem_side.mp h).2)
  have target : ∀ a ∈ V ∪ side W Y, f a ∈ Y := by
    intro a ha
    rcases mem_union.mp ha with av|ay
    · rw [move a av]
      exact (gout a av).1
    rw [fixed a ay]
    exact (mem_side.mp ay).2
  obtain ⟨u,hu,act,fix⟩ := p _ (side W Yᶜ) f hf small target (fun _ h => (mem_side.mp h).2)
  refine ⟨u,hu,fun a ha => (act a (mem_union_left _ ha)).trans (move a ha),?_⟩
  intro a ha
  by_cases ay : a ∈ Y
  · have m := mem_side.mpr ⟨ha,ay⟩
    exact (act a (mem_union_right _ m)).trans (fixed a m)
  exact fix a (mem_side.mpr ⟨ha,ay⟩)

def SmallRegion (G : GroupOn α) (k : ℕ) (W : Finset α) (Y : Set α) : Prop :=
  (side W Y).card ≤ k ∧ ∃ F : Finset α, F.card ≤ k ∧ Region G F Y

private theorem combine (K : Set α → Prop) {l r : ℕ}
    (a : α → Fin l) (b : α → Fin r)
    (ha : ∀ i, K (Y ∩ X ∩ {z | a z = i})) (hb : ∀ i, K (Y ∩ Xᶜ ∩ {z | b z = i})) :
    ∃ f : α → Fin (l+r), ∀ i, K (Y ∩ {z | f z = i}) := by
  classical
  let f (z : α) := finSumFinEquiv (if z ∈ X then Sum.inl (a z) else Sum.inr (b z))
  refine ⟨f,fun i => ?_⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i|i
  · convert ha i using 1
    ext z
    simp only [Set.mem_inter_iff,Set.mem_ofPred,f,finSumFinEquiv.injective.eq_iff]
    by_cases hz : z ∈ X <;> simp [hz]
  · convert hb i using 1
    ext z
    simp only [Set.mem_inter_iff,Set.mem_ofPred,f,finSumFinEquiv.injective.eq_iff]
    by_cases hz : z ∈ X <;> simp [hz]

variable [DecidableEq α]

theorem Splits.partition (split : Splits G k) {Y : Set α} {F : Finset α} (p : Region G F Y) (hf : F.card ≤ k)
    (W : Finset α) :
    ∃ m ≤ budget k (side W Y).card F.card, ∃ f : α → Fin m,
      ∀ i, SmallRegion G k W (Y ∩ {z | f z = i}) := by
  classical
  by_cases small : (side W Y).card ≤ k
  · refine ⟨1,budget_pos ..,fun _ => 0,fun i => ?_⟩
    have eq : Y ∩ {z : α | (0 : Fin 1) = i} = Y := by simp [Subsingleton.elim (0 : Fin 1) i]
    rw [eq]
    exact ⟨small,F,hf,p⟩
  obtain ⟨E,D,X,U,V,eq,s,t,he,hd,l,r,_,left,right⟩ := split F _ hf (lt_of_not_ge small)
  have u : side W (Y ∩ X) = U := by
    ext a
    have aa : a ∈ side W Y ↔ a ∈ U ∨ a ∈ V := by rw [eq,mem_union]
    rw [mem_side] at aa
    rw [mem_side]
    exact ⟨fun h => (aa.mp ⟨h.1,h.2.1⟩).resolve_right (fun k => t k h.2.2),
      fun h => ⟨(aa.mpr (.inl h)).1,(aa.mpr (.inl h)).2,s h⟩⟩
  have v : side W (Y ∩ Xᶜ) = V := by
    ext a
    have aa : a ∈ side W Y ↔ a ∈ U ∨ a ∈ V := by rw [eq,mem_union]
    rw [mem_side] at aa
    rw [mem_side]
    exact ⟨fun h => (aa.mp ⟨h.1,h.2.1⟩).resolve_left (fun k => h.2.2 (s k)),
      fun h => ⟨(aa.mpr (.inr h)).1,(aa.mpr (.inr h)).2,t h⟩⟩
  have dis : Disjoint U V := disjoint_left.mpr fun _ a b => t b (s a)
  have card : (side W Y).card = U.card + V.card := by rw [eq,card_union_of_disjoint dis]
  have bd : 1 + budget k (side W (Y ∩ X)).card E.card + budget k (side W (Y ∩ Xᶜ)).card D.card
      ≤ budget k (side W Y).card F.card := by
    rw [u,v,card]
    exact budget_split he hd (by omega) l r
  obtain ⟨m,hm,a,ha⟩ := partition split (p.child left) he W
  obtain ⟨n,hn,b,hb⟩ := partition split (p.child right) hd W
  exact ⟨m+n,by omega,combine (SmallRegion G k W) a b ha hb⟩
termination_by budget k (side W Y).card F.card
decreasing_by all_goals omega

theorem Splits.regions (split : Splits G k) (cl : Closed G) (W : Finset α) :
    ∃ m ≤ (4*k+4)*(W.card+1), ∃ f : α → Fin m,
      ∀ i, SmallRegion G k W {z | f z = i} := by
  obtain ⟨m,hm,f,p⟩ := split.partition (Region.top cl) (Nat.zero_le _) W
  refine ⟨m,hm.trans ?_,f,fun i => by simpa using p i⟩
  by_cases pos : 0 < (side W Set.univ).card
  · exact (budget_linear (Nat.zero_le _) pos).trans
      (Nat.mul_le_mul_left _ ((side_le W Set.univ).trans (by omega)))
  simp only [budget,Nat.eq_zero_of_not_pos pos,↓reduceIte]
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

#print axioms Splits.regions
end KiwiLean.P25a
