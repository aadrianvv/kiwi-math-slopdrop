import KiwiLean.S0009.Tick

/-! Renewal at the first positive-time visit to a two-site set.
The event `Twin a b` specifies that the site reached first is a. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

def Twin (a b : ℤ) := Tick {a} 1 ∩ {w | localCount w b = 0}

lemma twin_stop (a b : ℤ) : Stop (Twin a b) := (tick_stop _ _).subset inter_subset_left

lemma tick_one {w : Word} {z : ℤ} :
    w ∈ Tick {z} 1 ↔ localCount w z = 1 ∧ tip w = z :=
  ⟨fun h => ⟨h.1,(tick_pos h).2⟩,fun h => ⟨h.1,Or.inr h.2⟩⟩

lemma twin_mem {w : Word} {a b : ℤ} :
    w ∈ Twin a b ↔ localCount w a = 1 ∧ tip w = a ∧ localCount w b = 0 := by
  simp only [Twin,mem_inter_iff,tick_one,mem_ofPred_eq,and_assoc]

lemma twin_partition {a b : ℤ} (e : a ≠ b) : Tick {a,b} 1 = Twin a b ∪ Twin b a := by
  ext w
  rw [mem_union,twin_mem,twin_mem]
  constructor
  · intro h
    have H := h.1
    rw [arrivals_pair w e] at H
    obtain ⟨ne,p⟩ := tick_pos h
    rcases p with p|p
    · have R : 0 < localCount w a := arrivals_last (S := {a}) ne p
      exact Or.inl ⟨by omega,p,by omega⟩
    have R : 0 < localCount w b := arrivals_last (S := {b}) ne p
    exact Or.inr ⟨by omega,p,by omega⟩
  rintro (⟨u,v,g⟩|⟨u,v,g⟩)
  · exact ⟨by rw [arrivals_pair w e,u,g],Or.inr (by simp [v])⟩
  exact ⟨by rw [arrivals_pair w e,u,g],Or.inr (by simp [v])⟩

lemma twin_disjoint (a b : ℤ) : Disjoint (Twin a b) (Twin b a) := by
  apply Set.disjoint_left.mpr
  intro w u v
  have E := (twin_mem.mp u).1
  have F := (twin_mem.mp v).2.2
  omega

lemma tick_restart {u v : Word} {a b : ℤ} (e : a ≠ b) (q : u ∈ Twin b a) :
    u++v ∈ Tick {a} 1 ↔ v ∈ pass (a-b) := by
  rw [pass_tick (sub_ne_zero.mpr e),tick_one,tick_one,localCount_append,tip_append,
    (twin_mem.mp q).2.1,(twin_mem.mp q).2.2,zero_add]
  omega

lemma tick_cut {a b : ℤ} (e : a ≠ b) :
    Tick {a} 1 = Twin a b ∪ join (Twin b a) (pass (a-b)) := by
  ext w
  constructor
  · intro h
    have B : 1 ≤ arrivals w {a,b} := by
      rw [arrivals_pair w e,(tick_one.mp h).1]
      omega
    obtain ⟨u,q,v,rfl⟩ := tick_split B
    rw [twin_partition e] at q
    rcases q with q|q
    · have V := tick_stop {a} 1 u v q.1 h
      rw [V,List.append_nil]
      exact Or.inl q
    exact Or.inr ⟨u,q,v,(tick_restart e q).mp h,rfl⟩
  rintro (h|⟨u,q,v,g,rfl⟩)
  · exact h.1
  exact (tick_restart e q).mpr g

lemma tick_disjoint {a b : ℤ} :
    Disjoint (Twin a b) (join (Twin b a) (pass (a-b))) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨u,q,v,_,rfl⟩
  have H := (twin_mem.mp h).2.2
  rw [localCount_append,(twin_mem.mp q).1] at H
  omega

lemma Coin.tick_real (P : Coin) {a b : ℤ} (e : a ≠ b) :
    P.law.real (Tick {a} 1) = P.law.real (Twin a b) +
      P.law.real (Twin b a) * P.law.real (pass (a-b)) := by
  rw [tick_cut e,measureReal_union tick_disjoint (word_meas _)
    (P.finite (twin_stop _ _)) (P.finite ((twin_stop _ _).join (pass_stop _))),
    P.join_real (twin_stop _ _)]

end KiwiLean.S0009
