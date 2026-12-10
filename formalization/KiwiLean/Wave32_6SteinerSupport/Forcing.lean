import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

namespace KiwiLean.Wave32_6

open Finset

universe u

variable {V : Type u}

/-- Reachability avoiding a finite vertex set. -/
inductive Away (G : SimpleGraph V) (S : Finset V) : V → V → Prop
  | refl {u} : u ∉ S → Away G S u u
  | tail {u v w} : Away G S u v → G.Adj v w → w ∉ S → Away G S u w

theorem Away.start {G : SimpleGraph V} {S : Finset V} {u v : V} (h : Away G S u v) : u ∉ S := by
  induction h with
  | refl hu => exact hu
  | tail _ _ _ IH => exact IH

theorem Away.finish {G : SimpleGraph V} {S : Finset V} {u v : V} (h : Away G S u v) : v ∉ S := by
  cases h with
  | refl hu => exact hu
  | tail _ _ hw => exact hw

theorem Away.trans {G : SimpleGraph V} {S : Finset V} {u v w : V}
    (h : Away G S u v) (k : Away G S v w) : Away G S u w := by
  induction k with
  | refl => exact h
  | tail _ e hz IH => exact .tail IH e hz

theorem Away.symm {G : SimpleGraph V} {S : Finset V} {u v : V} (h : Away G S u v) : Away G S v u := by
  induction h with
  | refl hx => exact .refl hx
  | tail h e hy IH =>
    exact Away.trans (.tail (.refl hy) e.symm h.finish) IH

theorem Away.antitone {G : SimpleGraph V} {S T : Finset V} {u v : V}
    (h : Away G T u v) (hs : S ⊆ T) : Away G S u v := by
  induction h with
  | refl hu => exact .refl (fun H => hu (hs H))
  | tail _ e hv IH => exact .tail IH e (fun H => hv (hs H))

/-- A monotone component choice for cuts of size at most r, i.e. a haven of order r+1. -/
structure Haven (G : SimpleGraph V) (r : ℕ) where
  region : Finset V → Set V
  component : ∀ S, S.card ≤ r → ∃ u ∉ S, region S = {v | Away G S u v}
  mono_component : ∀ {S T}, S ⊆ T → T.card ≤ r → region T ⊆ region S

theorem Haven.nonempty {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    {S : Finset V} (hS : S.card ≤ r) : (H.region S).Nonempty := by
  obtain ⟨u,hu,he⟩ := H.component S hS
  exact ⟨u,he ▸ Away.refl hu⟩

theorem Haven.avoids {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    {S : Finset V} (hS : S.card ≤ r) {u : V} (hu : u ∈ H.region S) : u ∉ S := by
  obtain ⟨v,hv,he⟩ := H.component S hS
  rw [he] at hu
  exact Away.finish hu

theorem Haven.closed {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    {S : Finset V} (hS : S.card ≤ r) {u v : V} (hu : u ∈ H.region S)
    (e : G.Adj u v) (hv : v ∉ S) : v ∈ H.region S := by
  obtain ⟨a,ha,he⟩ := H.component S hS
  rw [he] at hu ⊢
  exact Away.tail hu e hv

theorem Haven.reachable {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    {S : Finset V} (hS : S.card ≤ r) {u v : V} (hu : u ∈ H.region S) (hv : v ∈ H.region S) :
    Away G S u v := by
  obtain ⟨a,ha,he⟩ := H.component S hS
  rw [he] at hu hv
  exact Away.trans (Away.symm hu) hv

theorem Haven.closed_walk {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    {S : Finset V} (hS : S.card ≤ r) {u v : V} (hu : u ∈ H.region S)
    (h : Away G S u v) : v ∈ H.region S := by
  induction h with
  | refl => exact hu
  | tail _ e hz IH => exact H.closed hS IH e hz

theorem Haven.reachable_avoids_blue {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    {S B : Finset V} (hS : S.card ≤ r) (hwhite : ∀ x ∈ H.region S, x ∉ B)
    {u v : V} (hu : u ∈ H.region S) (hv : v ∈ H.region S) : Away G B u v := by
  have h := H.reachable hS hu hv
  clear hv
  induction h with
  | refl => exact .refl (hwhite _ hu)
  | tail h e hz IH => exact .tail IH e (hwhite _ (H.closed hS (H.closed_walk hS hu h) e hz))

/-- A PSD forcing move uses a unique neighbour in the target white component. -/
def PSDMove (G : SimpleGraph V) (B : Finset V) (u w : V) : Prop :=
  u ∈ B ∧ w ∉ B ∧ G.Adj u w ∧
    ∀ x, Away G B w x → G.Adj u x → x = w

variable [DecidableEq V]

inductive PSDForces (G : SimpleGraph V) : Finset V → Finset V → Prop
  | start (B) : PSDForces G B B
  | step {A B} {u w : V} :
      PSDForces G A B → PSDMove G B u w → PSDForces G A (insert w B)

omit [DecidableEq V] in
theorem Haven.region_subset_of_closed {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    {S : Finset V} (hS : S.card ≤ r) {A : Set V} {u : V}
    (hu : u ∈ H.region S) (hAu : u ∈ A)
    (hA : ∀ v w, v ∈ A → G.Adj v w → w ∉ S → w ∈ A) :
    H.region S ⊆ A := by
  intro v hv
  have h := H.reachable hS hu hv
  clear hv
  induction h with
  | refl => exact hAu
  | tail _ e hw IH => exact hA _ _ IH e hw

theorem Haven.protects_PSD_move {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    (S B : Finset V) (hs : S.card < r) (hwhite : ∀ x ∈ H.region S, x ∉ B)
    {u w : V} (hmove : PSDMove G B u w) :
    ∃ T : Finset V, T.card < r ∧ ∀ x ∈ H.region T, x ∉ insert w B := by
  obtain ⟨hu,hw,huw,huniq⟩ := hmove
  by_cases hwr : w ∈ H.region S
  · have huS : u ∈ S := by
      by_contra hb
      exact (hwhite u (H.closed hs.le hwr huw.symm hb)) hu
    have hwS : w ∉ S := H.avoids hs.le hwr
    let T := insert w S
    let T' := insert w (S.erase u)
    have hT : T.card ≤ r := by
      dsimp [T]
      rw [Finset.card_insert_of_notMem hwS]
      omega
    have hT' : T'.card < r := by
      dsimp [T']
      rw [Finset.card_insert_of_notMem (fun H => hwS (Finset.mem_of_mem_erase H)),
        Finset.card_erase_of_mem huS]
      have h := Finset.card_pos.mpr ⟨u,huS⟩
      omega
    have hsub : T' ⊆ T := Finset.insert_subset_insert _ (Finset.erase_subset _ _)
    have hst : S ⊆ T := Finset.subset_insert _ _
    have HT := H.mono_component hst hT
    have HT' := H.mono_component hsub hT
    obtain ⟨v,hv⟩ := H.nonempty hT
    have heq : H.region T' ⊆ H.region T := by
      apply H.region_subset_of_closed hT'.le (HT' hv) hv
      intro a b ha hab hb
      by_cases hbu : b = u
      · subst b
        have hbw : Away G B w a := H.reachable_avoids_blue hs.le hwhite hwr (HT ha)
        have hw' := huniq a hbw hab.symm
        exact ((H.avoids hT ha) (hw' ▸ Finset.mem_insert_self _ _)).elim
      · apply H.closed hT ha hab
        intro hbad
        apply hb
        rcases Finset.mem_insert.mp hbad with he | he
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hbu,he⟩))
    refine ⟨T',hT',?_⟩
    intro x hx hxb
    have hrx := heq hx
    rcases Finset.mem_insert.mp hxb with he | hm
    · exact (H.avoids hT hrx) (he ▸ Finset.mem_insert_self _ _)
    · exact (hwhite x (HT hrx)) hm
  · exact ⟨S,hs,fun x hx hm =>
      (Finset.mem_insert.mp hm).elim (fun h => hwr (h ▸ hx)) (fun h => hwhite x hx h)⟩

theorem Haven.PSD_lower {G : SimpleGraph V} {r : ℕ} (H : Haven G r)
    {A B : Finset V} (hA : A.card < r) (h : PSDForces G A B) :
    ∃ v, v ∉ B := by
  have HInv : ∃ S : Finset V, S.card < r ∧ ∀ x ∈ H.region S, x ∉ B := by
    induction h with
    | start => exact ⟨A,hA,fun _ hv => H.avoids hA.le hv⟩
    | step _ hmove IH =>
      obtain ⟨S,hs,hwhite⟩ := IH
      exact H.protects_PSD_move S _ hs hwhite hmove
  obtain ⟨S,hs,hwhite⟩ := HInv
  obtain ⟨v,hv⟩ := H.nonempty hs.le
  exact ⟨v,hwhite v hv⟩

end KiwiLean.Wave32_6
