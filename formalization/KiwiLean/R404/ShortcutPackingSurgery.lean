import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Card

/-! R404 SHORTCUTS §3: a shortcut surgery decreases the maximal
wide-interval packing. Only two new intervals can straddle joints;
every old interior packing of size three more than pays for these. -/

noncomputable section

open Set Function
open scoped Classical

namespace KiwiLean.R404

abbrev Packet := ℕ × ℕ

def Packet.points (p : Packet) : Set ℕ := Icc p.1 p.2

def ValidPacket {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (n : ℕ) (a : ℝ) (p : Packet) : Prop :=
  p.1 < p.2 ∧ p.2 < n ∧ a ≤ dist (path p.1) (path p.2)

def ValidPacking {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (n : ℕ) (a : ℝ)
    (Q : Finset Packet) : Prop :=
  (∀ p ∈ Q, ValidPacket path n a p) ∧
  ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint p.points q.points

theorem packet_disjoint_iff {p q : Packet} (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2) :
    Disjoint p.points q.points ↔ p.2 < q.1 ∨ q.2 < p.1 := by
  constructor
  · intro h
    by_contra! hh
    have H₁ : max p.1 q.1 ∈ p.points := ⟨le_max_left _ _,max_le hp hh.1⟩
    have H₂ : max p.1 q.1 ∈ q.points := ⟨le_max_right _ _,max_le hh.2 hq⟩
    exact Set.disjoint_left.mp h H₁ H₂
  · rintro (h|h)
    · exact Set.disjoint_left.mpr fun i hi hi' => (not_le_of_gt h) (hi'.1.trans hi.2)
    · exact Set.disjoint_left.mpr fun i hi hi' => (not_le_of_gt h) (hi.1.trans hi'.2)

private def moveRight (L S M : ℕ) (p : Packet) : Packet :=
  (L+M+(p.1-(L+S)),L+M+(p.2-(L+S)))

private def movePacket (L S M : ℕ) (P₀ P₁ p : Packet) : Packet :=
  if p.2 < L then p else
  if L+S ≤ p.1 then moveRight L S M p else
  if p.1 < L then P₀ else P₁

/-- Abstract indexed form of literal deletion of an old middle
block and insertion of a small shortcut. The premises identify
the retained prefix/suffix and three actual old disjoint interior
intervals. The conclusion constructs a larger old packing. -/
theorem exists_larger_old_packing_of_shortcut {X : Type*} [PseudoMetricSpace X]
    (old new : ℕ → X) {L S M R : ℕ} {a : ℝ}
    (hLeft : ∀ i < L, new i = old i)
    (hRight : ∀ i < R, new (L+S+i) = old (L+M+i))
    (hShort : ∀ i j, L ≤ i → i < L+S → L ≤ j → j < L+S → dist (new i) (new j) < a)
    (P₀ P₁ P₂ : Packet)
    (h₀ : ValidPacket old (L+M+R) a P₀) (h₁ : ValidPacket old (L+M+R) a P₁)
    (h₂ : ValidPacket old (L+M+R) a P₂)
    (hP₀ : L ≤ P₀.1) (hP₂ : P₂.2 < L+M)
    (h01 : P₀.2 < P₁.1) (h12 : P₁.2 < P₂.1)
    (Q : Finset Packet) (hQ : ValidPacking new (L+S+R) a Q) :
    ∃ Q' : Finset Packet, Q.card < Q'.card ∧ ValidPacking old (L+M+R) a Q' := by
  let f := movePacket L S M P₀ P₁
  have moveCases (p : Packet) (hp : p ∈ Q) :
      (f p = p ∧ p.2 < L) ∨
      (f p = moveRight L S M p ∧ L+S ≤ p.1) ∨
      (f p = P₀ ∧ p.1 < L ∧ L ≤ p.2) ∨
      (f p = P₁ ∧ p.1 < L+S ∧ L+S ≤ p.2) := by
    obtain ⟨hp0,_,hp2⟩ := hQ.1 p hp
    by_cases hL : p.2 < L
    · exact Or.inl ⟨by simp [f,movePacket,hL],hL⟩
    · by_cases hR : L+S ≤ p.1
      · exact Or.inr (Or.inl ⟨by simp [f,movePacket,hL,hR],hR⟩)
      · by_cases hA : p.1 < L
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [f,movePacket,hL,hR,hA],hA,le_of_not_gt hL⟩))
        · have hb : L+S ≤ p.2 := by
            by_contra! hn
            exact (not_lt_of_ge hp2) (hShort p.1 p.2 (le_of_not_gt hA) (lt_of_not_ge hR)
              (le_of_not_gt hL) hn)
          exact Or.inr (Or.inr (Or.inr ⟨by simp [f,movePacket,hL,hR,hA],lt_of_not_ge hR,hb⟩))
  have moveValid (p : Packet) (hp : p ∈ Q) : ValidPacket old (L+M+R) a (f p) := by
    obtain ⟨hpa,hpb,hpc⟩ := hQ.1 p hp
    rcases moveCases p hp with ⟨he,hL⟩|⟨he,hR⟩|⟨he,_,_⟩|⟨he,_,_⟩
    · rw [he]
      exact ⟨hpa,by omega,by rw [← hLeft _ (hpa.trans hL),← hLeft _ hL]; exact hpc⟩
    · rw [he]
      have hA : L+S+(p.1-(L+S)) = p.1 := by omega
      have hB : L+S+(p.2-(L+S)) = p.2 := by omega
      have hRA := hRight (p.1-(L+S)) (by omega)
      have hRB := hRight (p.2-(L+S)) (by omega)
      rw [hA] at hRA
      rw [hB] at hRB
      exact ⟨by dsimp [moveRight]; omega,by dsimp [moveRight]; omega,
        by simpa [moveRight,← hRA,← hRB] using hpc⟩
    · exact he.symm ▸ h₀
    · exact he.symm ▸ h₁
  have moveDisjoint (p : Packet) (hp : p ∈ Q) (q : Packet) (hq : q ∈ Q)
      (hpq : p ≠ q) : Disjoint (f p).points (f q).points := by
    have hp₁ := (hQ.1 p hp).1
    have hq₁ := (hQ.1 q hq).1
    have hp' := (moveValid p hp).1
    have hq' := (moveValid q hq).1
    have hOld := (packet_disjoint_iff hp₁.le hq₁.le).mp (hQ.2 p hp q hq hpq)
    have hP₀' := h₀.1
    have hP₁' := h₁.1
    have hP₂' := h₂.1
    apply (packet_disjoint_iff hp'.le hq'.le).2
    rcases moveCases p hp with ⟨he₁,hL₁⟩|⟨he₁,hR₁⟩|⟨he₁,hA₁,hAA₁⟩|⟨he₁,hB₁,hBB₁⟩ <;>
      rcases moveCases q hq with ⟨he₂,hL₂⟩|⟨he₂,hR₂⟩|⟨he₂,hA₂,hAA₂⟩|⟨he₂,hB₂,hBB₂⟩ <;>
      simp only [he₁,he₂,moveRight] <;> omega
  have inj : Set.InjOn f (↑Q : Set Packet) := by
    intro p hp q hq he
    by_contra hn
    have h := moveDisjoint p hp q hq hn
    rw [← he] at h
    exact Set.disjoint_left.mp h
      (show (f p).1 ∈ (f p).points from ⟨le_rfl,(moveValid p hp).1.le⟩)
      (show (f p).1 ∈ (f p).points from ⟨le_rfl,(moveValid p hp).1.le⟩)
  have lastDisjoint (p : Packet) (hp : p ∈ Q) : Disjoint P₂.points (f p).points := by
    have hp' := (moveValid p hp).1
    have hP₀' := h₀.1
    have hP₁' := h₁.1
    have hP₂' := h₂.1
    apply (packet_disjoint_iff hP₂'.le hp'.le).2
    rcases moveCases p hp with ⟨he,hL⟩|⟨he,hR⟩|⟨he,_,_⟩|⟨he,_,_⟩ <;>
      simp only [he,moveRight] <;> omega
  have hNew : P₂ ∉ Q.image f := by
    rintro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    have hd := lastDisjoint p hp
    rw [he] at hd
    exact Set.disjoint_left.mp hd (show P₂.1 ∈ P₂.points from ⟨le_rfl,h₂.1.le⟩)
      (show P₂.1 ∈ P₂.points from ⟨le_rfl,h₂.1.le⟩)
  refine ⟨insert P₂ (Q.image f),?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem hNew,Finset.card_image_of_injOn inj]
    exact Nat.lt_succ_self _
  · intro q hq
    rcases Finset.mem_insert.mp hq with he|he
    · exact he.symm ▸ h₂
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      exact moveValid p hp
  · intro p hp q hq hn
    have H₁ : p = P₂ ∨ p ∈ Q.image f := Finset.mem_insert.mp hp
    have H₂ : q = P₂ ∨ q ∈ Q.image f := Finset.mem_insert.mp hq
    rcases H₁ with e₁|hp <;> rcases H₂ with e₂|hq
    · exact (hn (e₁.trans e₂.symm)).elim
    · obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp hq
      rw [e₁,← heu]
      exact lastDisjoint u hu
    · obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp hp
      rw [e₂,← heu]
      exact (lastDisjoint u hu).symm
    · obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp hp
      obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp hq
      rw [← heu,← hev] at hn ⊢
      exact moveDisjoint u hu v hv (fun he => hn (congrArg f he))

#print axioms exists_larger_old_packing_of_shortcut

end KiwiLean.R404
