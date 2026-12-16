import KiwiLean.R404.ShortcutInteriorPackets

/-! R404 SHORTCUTS §3: the exact maximum number of disjoint
wide intervals. It strictly decreases after a shortcut and
cannot increase under ordered loop erasure. -/

noncomputable section

open Set Function
open scoped Classical

namespace KiwiLean.R404

def shortcutPackingCount {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (n : ℕ) (a : ℝ) : ℕ :=
  Nat.findGreatest (fun m => ∃ Q : Finset Packet, Q.card = m ∧ ValidPacking path n a Q) n

private theorem validPacking_card_le {X : Type*} [PseudoMetricSpace X]
    {path : ℕ → X} {n : ℕ} {a : ℝ} {Q : Finset Packet} (hQ : ValidPacking path n a Q) :
    Q.card ≤ n := by
  have hi : Set.InjOn Prod.fst (Q : Set Packet) := by
    intro p hp q hq he
    by_contra hn
    have H := hQ.2 p hp q hq hn
    exact Set.disjoint_left.mp H (show p.1 ∈ Packet.points p from ⟨le_rfl,(hQ.1 p hp).1.le⟩)
      (show p.1 ∈ Packet.points q from he.symm ▸ (show q.1 ∈ Packet.points q from ⟨le_rfl,(hQ.1 q hq).1.le⟩))
  have hsub : Q.image Prod.fst ⊆ Finset.range n := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr ((hQ.1 p hp).1.trans (hQ.1 p hp).2.1)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hi,Finset.card_range] at hc

theorem shortcutPackingCount_spec {X : Type*} [PseudoMetricSpace X]
    (path : ℕ → X) (n : ℕ) (a : ℝ) :
    ∃ Q : Finset Packet, Q.card = shortcutPackingCount path n a ∧ ValidPacking path n a Q :=
  Nat.findGreatest_spec (P := fun m => ∃ Q : Finset Packet, Q.card = m ∧ ValidPacking path n a Q)
    (Nat.zero_le n) ⟨∅,rfl,by simp [ValidPacking]⟩

theorem packing_card_le_shortcutPackingCount {X : Type*} [PseudoMetricSpace X]
    {path : ℕ → X} {n : ℕ} {a : ℝ} {Q : Finset Packet}
    (hQ : ValidPacking path n a Q) : Q.card ≤ shortcutPackingCount path n a :=
  Nat.le_findGreatest (validPacking_card_le hQ) ⟨Q,rfl,hQ⟩

theorem shortcutPackingCount_strict_of_diameter_shortcut {X : Type*} [PseudoMetricSpace X]
    (old new : ℕ → X) {L S M R i j : ℕ} {a : ℝ} (ha : 0 < a)
    (hLeft : ∀ i < L, new i = old i)
    (hRight : ∀ i < R, new (L+S+i) = old (L+M+i))
    (hShort : ∀ i j, L ≤ i → i < L+S → L ≤ j → j < L+S → dist (new i) (new j) < a)
    (hi : L ≤ i) (hij : i ≤ j) (hj : j < L+M)
    (hStep : ∀ k, i ≤ k → k < j → dist (old k) (old (k+1)) ≤ a)
    (hFar : 12*a ≤ dist (old i) (old j)) :
    shortcutPackingCount new (L+S+R) a < shortcutPackingCount old (L+M+R) a := by
  obtain ⟨Q,hCard,hQ⟩ := shortcutPackingCount_spec new (L+S+R) a
  obtain ⟨Q',hlt,hQ'⟩ := exists_larger_old_packing_of_diameter_shortcut old new ha
    hLeft hRight hShort hi hij hj hStep hFar Q hQ
  rw [← hCard]
  exact hlt.trans_le (packing_card_le_shortcutPackingCount hQ')

private theorem orderedPacking_map {X : Type*} [PseudoMetricSpace X] {old new : ℕ → X} {n m : ℕ} {a : ℝ}
    (f : ℕ → ℕ) (hf₁ : ∀ i < n, f i < m) (hf₂ : ∀ i j, i < j → j < n → f i < f j)
    (hf₃ : ∀ i < n, new i = old (f i)) {Q : Finset Packet} (hQ : ValidPacking new n a Q) :
    ∃ Q' : Finset Packet, Q'.card = Q.card ∧ ValidPacking old m a Q' := by
  let F (p : Packet) : Packet := (f p.1,f p.2)
  have hV (p : Packet) (hp : p ∈ Q) : ValidPacket old m a (F p) := by
    obtain ⟨hp₁,hp₂,hp₃⟩ := hQ.1 p hp
    exact ⟨hf₂ _ _ hp₁ hp₂,hf₁ _ hp₂,by
      change a ≤ dist (old (f p.1)) (old (f p.2))
      rw [← hf₃ _ (hp₁.trans hp₂),← hf₃ _ hp₂]
      exact hp₃⟩
  have hD (p : Packet) (hp : p ∈ Q) (q : Packet) (hq : q ∈ Q) (hne : p ≠ q) :
      Disjoint (F p).points (F q).points := by
    obtain ⟨hp₁,hp₂,_⟩ := hQ.1 p hp
    obtain ⟨hq₁,hq₂,_⟩ := hQ.1 q hq
    have H := (packet_disjoint_iff hp₁.le hq₁.le).mp (hQ.2 p hp q hq hne)
    exact (packet_disjoint_iff (hV p hp).1.le (hV q hq).1.le).mpr
      (H.imp (fun h => hf₂ _ _ h (hq₁.trans hq₂)) (fun h => hf₂ _ _ h (hp₁.trans hp₂)))
  have hi : Set.InjOn F (Q : Set Packet) := by
    intro p hp q hq he
    by_contra hne
    have h := hD p hp q hq hne
    rw [← he] at h
    have H : (F p).1 ∈ (F p).points := ⟨le_rfl,(hV p hp).1.le⟩
    exact Set.disjoint_left.mp h H H
  refine ⟨Q.image F,Finset.card_image_of_injOn hi,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hV q hq
  · intro p hp q hq he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact hD u hu v hv (fun h => he (congrArg F h))

theorem shortcutPackingCount_mono_of_ordered_subsequence {X : Type*} [PseudoMetricSpace X]
    {old new : ℕ → X} {n m : ℕ} {a : ℝ}
    (f : ℕ → ℕ) (hf₁ : ∀ i < n, f i < m) (hf₂ : ∀ i j, i < j → j < n → f i < f j)
    (hf₃ : ∀ i < n, new i = old (f i)) :
    shortcutPackingCount new n a ≤ shortcutPackingCount old m a := by
  obtain ⟨Q,hCard,hQ⟩ := shortcutPackingCount_spec new n a
  obtain ⟨Q',hCard',hQ'⟩ := orderedPacking_map f hf₁ hf₂ hf₃ hQ
  rw [← hCard,← hCard']
  exact packing_card_le_shortcutPackingCount hQ'

#print axioms shortcutPackingCount_strict_of_diameter_shortcut
#print axioms shortcutPackingCount_mono_of_ordered_subsequence

end KiwiLean.R404
