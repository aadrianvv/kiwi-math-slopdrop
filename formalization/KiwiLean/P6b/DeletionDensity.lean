import KiwiLean.P6a.Density
import Mathlib.Tactic

/-! P6b §3. Deletion identities using P6a's density, which samples
ordered pairs with replacement, and its actual induced graph dropVertex. -/
namespace KiwiLean.P6b.Deletion
open Finset KiwiLean.P6a
noncomputable section

variable {V : Type}

/-- Exactly the carrier used by P6a.dropVertex. -/
abbrev Rest (u : V) := ↥({v : V | v ≠ u} : Set V)

private theorem rest_count [DecidableEq V] (u : V)
    (S : Finset V) (T : Finset (Rest u)) (h : ∀ v, v ∈ T ↔ v.val ∈ S) :
    T.card = (S.erase u).card := by
  refine card_bij (fun v _ ↦ v.val) ?_ ?_ ?_
  · intro v hv
    exact mem_erase.mpr ⟨v.property,(h v).mp hv⟩
  · exact fun _ _ _ _ he ↦ Subtype.ext he
  · intro v hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    exact ⟨⟨v,hne⟩,(h _).mpr hv,rfl⟩

variable [Fintype V]

def missedBy (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  univ.filter (fun v ↦ ¬ G.Adj u v)

def closedNondegree (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  (missedBy G u).card

def orderedMiss (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  univ.filter (fun p ↦ ¬ G.Adj p.1 p.2)

@[simp] theorem mem_missedBy {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    v ∈ missedBy G u ↔ ¬ G.Adj u v := by simp [missedBy]

@[simp] theorem mem_orderedMiss {G : SimpleGraph V} [DecidableRel G.Adj] {p : V × V} :
    p ∈ orderedMiss G ↔ ¬ G.Adj p.1 p.2 := by simp [orderedMiss]

/-- Also valid for the empty graph, by totalized real division. -/
theorem density_scaled (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ)^2 * density G = ((orderedMiss G).card : ℝ) := by
  by_cases hn : Fintype.card V = 0
  · have hb := card_le_univ (orderedMiss G)
    rw [Fintype.card_prod,hn,mul_zero] at hb
    simp [hn,show (orderedMiss G).card = 0 by omega]
  · have hn' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn
    unfold density orderedMiss
    field_simp

variable [DecidableEq V]

theorem rest_card (u : V) : Fintype.card (Rest u) = Fintype.card V - 1 := by
  have hh := rest_count u univ univ (by simp)
  rwa [card_univ,card_erase_of_mem (mem_univ u),card_univ] at hh

theorem rest_card_real (u : V) :
    (Fintype.card (Rest u) : ℝ) = (Fintype.card V : ℝ)-1 := by
  let _ : Nonempty V := ⟨u⟩
  rw [rest_card,Nat.cast_sub (show 1 ≤ Fintype.card V from Fintype.card_pos),Nat.cast_one]

/-- Removing the row costs r entries, then the remaining part of the
column costs r−1. There is no adjacency inserted on the diagonal. -/
theorem ordered_delete (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (dropVertex G u).Adj] :
    (orderedMiss (dropVertex G u)).card + 2 * closedNondegree G u =
      (orderedMiss G).card + 1 := by
  let D := orderedMiss G
  let S := missedBy G u
  let A := D.filter (fun p ↦ ¬ p.1=u)
  have hu : u ∈ S := mem_missedBy.mpr (G.loopless.irrefl u)
  have hr : (D.filter (fun p ↦ p.1=u)).card = S.card := by
    refine card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      obtain ⟨h,he⟩ := mem_filter.mp h
      change x=u at he
      subst x
      exact mem_missedBy.mpr (mem_orderedMiss.mp h)
    · intro p hp q hq he
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
    · intro y hy
      exact ⟨(u,y),mem_filter.mpr ⟨mem_orderedMiss.mpr (mem_missedBy.mp hy),rfl⟩,rfl⟩
  have hc : (A.filter (fun p ↦ p.2=u)).card = (S.erase u).card := by
    refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      obtain ⟨h,he⟩ := mem_filter.mp h
      change y=u at he
      subst y
      obtain ⟨hd,hx⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨hx,mem_missedBy.mpr (fun hux ↦ mem_orderedMiss.mp hd hux.symm)⟩
    · intro p hp q hq he
      exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    · intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      have hd : (x,u) ∈ D := mem_orderedMiss.mpr (fun hxu ↦ mem_missedBy.mp hx hxu.symm)
      exact ⟨(x,u),mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hne⟩,rfl⟩,rfl⟩
  have hrest : (orderedMiss (dropVertex G u)).card =
      (A.filter (fun p ↦ ¬ p.2=u)).card := by
    refine card_bij (fun p _ ↦ (p.1.val,p.2.val)) ?_ ?_ ?_
    · intro p hp
      have hmiss : ¬ G.Adj p.1.val p.2.val :=
        (mem_orderedMiss (G := dropVertex G u) (p := p)).mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_orderedMiss (G := G) (p := (p.1.val,p.2.val))).mpr hmiss,
          p.1.property⟩,p.2.property⟩
    · intro p _ q _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_filter.mp h
      obtain ⟨hd,hx⟩ := mem_filter.mp hx
      let q : Rest u × Rest u := (⟨x,hx⟩,⟨y,hy⟩)
      have hmiss : ¬ (dropVertex G u).Adj q.1 q.2 :=
        (mem_orderedMiss (G := G) (p := (x,y))).mp hd
      exact ⟨q,(mem_orderedMiss (G := dropVertex G u) (p := q)).mpr hmiss,rfl⟩
  have h₁ := card_filter_add_card_filter_not (s := D) (fun p ↦ p.1=u)
  have h₂ := card_filter_add_card_filter_not (s := A) (fun p ↦ p.2=u)
  rw [hr] at h₁
  change S.card + A.card = D.card at h₁
  rw [hc,card_erase_of_mem hu,← hrest] at h₂
  have hp := card_pos.mpr (show S.Nonempty from ⟨u,hu⟩)
  change _ + 2 * S.card = D.card + 1
  omega

/-- The nondegree of a surviving vertex changes by exactly the missing
incidence with the deleted vertex. -/
theorem nondegree_delete (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (dropVertex G u).Adj] (v : Rest u) :
    closedNondegree (dropVertex G u) v + (if G.Adj v.val u then 0 else 1) =
      closedNondegree G v.val := by
  have h := rest_count u (missedBy G v.val) (missedBy (dropVertex G u) v)
    (fun z ↦ by
      rw [mem_missedBy,mem_missedBy]
      rfl)
  unfold closedNondegree
  rw [h]
  by_cases ha : G.Adj v.val u
  · have hu : u ∉ missedBy G v.val := fun hu ↦ mem_missedBy.mp hu ha
    rw [ite_eq_left ha,erase_eq_of_notMem hu,add_zero]
  · have hu : u ∈ missedBy G v.val := mem_missedBy.mpr ha
    rw [ite_eq_right ha,card_erase_of_mem hu]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨u,hu⟩)

/-- Exact identity without divisions, including n=1. -/
theorem density_delete_mul (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (dropVertex G u).Adj] :
    ((Fintype.card V : ℝ)-1)^2 * density (dropVertex G u) + 2 * closedNondegree G u =
      (Fintype.card V : ℝ)^2 * density G + 1 := by
  rw [← rest_card_real u,density_scaled,density_scaled]
  exact_mod_cast ordered_delete G u

theorem density_delete (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (dropVertex G u).Adj] (hn : 1 < Fintype.card V) :
    density (dropVertex G u) =
      ((Fintype.card V : ℝ)^2 * density G - 2*closedNondegree G u + 1) /
        ((Fintype.card V : ℝ)-1)^2 := by
  have hp : (0 : ℝ) < (Fintype.card V : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  apply (eq_div_iff (by positivity)).mpr
  linarith only [density_delete_mul G u]

/-- Exact two-vertex identity, with both degrees measured in the original
graph. The bounded correction equals 2 on an edge, 4 otherwise. -/
theorem density_delete_two (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (dropVertex G u).Adj] (v : Rest u)
    [DecidableRel (dropVertex (dropVertex G u) v).Adj] :
    ((Fintype.card V : ℝ)-2)^2 * density (dropVertex (dropVertex G u) v) +
      2*((closedNondegree G u : ℝ) + closedNondegree G v.val) =
      (Fintype.card V : ℝ)^2 * density G + 2 + 2*(if G.Adj v.val u then (0 : ℝ) else 1) := by
  have h₁ := density_delete_mul G u
  have h₂ := density_delete_mul (dropVertex G u) v
  rw [rest_card_real,show (Fintype.card V : ℝ)-1-1 = (Fintype.card V : ℝ)-2 by ring] at h₂
  have h₃ : (closedNondegree (dropVertex G u) v : ℝ) +
      (if G.Adj v.val u then (0 : ℝ) else 1) = closedNondegree G v.val := by
    have hm := nondegree_delete G u v
    by_cases h : G.Adj v.val u
    · rw [ite_eq_left h] at hm ⊢
      exact_mod_cast hm
    · rw [ite_eq_right h] at hm ⊢
      exact_mod_cast hm
  linarith only [h₁,h₂,h₃]

#print axioms ordered_delete
#print axioms density_delete
#print axioms density_delete_two
end
end KiwiLean.P6b.Deletion
