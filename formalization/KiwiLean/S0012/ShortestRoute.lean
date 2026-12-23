import KiwiLean.S0012.Visibility
import Mathlib.Data.Nat.Find

/-! Ties cause no loss of a stage: *each* chosen first child of a shortest
route has remaining distance exactly one less, even when the observation
budget is reapplied afresh at the next vertex. -/
namespace KiwiLean.S0012.Schedule
open Set
open scoped Classical
noncomputable section

variable (s : Schedule) (P : Tree → Prop) (n : ℕ)

def lengthWitness (T : Tree) (d : ℕ) := ∃ w : Address, w.length=d ∧ s.route P n T w

def routeDistance (T : Tree) : ℕ := by
  classical
  exact if h : ∃ d,s.lengthWitness P n T d then Nat.find h else 0

def shortPlan (T : Tree) (i : ℕ) : Prop := ∃ w : Address,
    (i::w).length≤s.depth n ∧ s.route P n T (i::w) ∧
      ∀ z : Address, s.route P n T z → (i::w).length ≤ z.length

theorem distance_witness {T : Tree} (h : ∃ w,s.route P n T w) :
    s.lengthWitness P n T (s.routeDistance P n T) := by
  have he : ∃ d,s.lengthWitness P n T d := by obtain ⟨w,hw⟩:=h; exact ⟨w.length,w,rfl,hw⟩
  simp only [routeDistance,he,dite_eq_left]; exact Nat.find_spec he

theorem distance_le {T : Tree} {w : Address} (h : s.route P n T w) : s.routeDistance P n T≤w.length := by
  have he : ∃ d,s.lengthWitness P n T d := ⟨w.length,w,rfl,h⟩
  simp only [routeDistance,he,dite_eq_left]; exact Nat.find_min' he ⟨w,rfl,h⟩

theorem distance_eq_zero_iff {T : Tree} (h : ∃ w, s.route P n T w) :
    s.routeDistance P n T=0 ↔ T []=s.marker n := by
  constructor
  · intro hn; obtain ⟨w,hw,hh⟩:=s.distance_witness P n h
    have he := List.length_eq_zero_iff.mp (hw.trans hn); subst w; exact hh
  · intro hd; exact Nat.eq_zero_of_le_zero (s.distance_le P n (w := []) hd)

theorem eligible_shortPlan_exists {T : Tree} (h : s.eligible P n T) (hd : T [] ≠ s.marker n) :
    ∃ i<T [],s.shortPlan P n T i := by
  obtain ⟨u,hu,hr⟩ := h
  obtain ⟨w,hw,hh⟩ := s.distance_witness P n ⟨u,hr⟩
  have hb : w.length ≤ s.depth n := (hw.trans_le (s.distance_le P n hr)).trans hu
  cases w with
  | nil => exact False.elim (hd hh)
  | cons i w => exact ⟨i,hh.1,w,hb,hh,fun z hz => hw.trans_le (s.distance_le P n hz)⟩

theorem shortPlan_decreases {T : Tree} {i : ℕ} (h : s.shortPlan P n T i) :
    s.eligible P n (below T [i]) ∧ s.routeDistance P n (below T [i])+1=s.routeDistance P n T := by
  obtain ⟨w,hw,hr,hmin⟩ := h
  have hchild := hr.2.2.2
  have hx : s.routeDistance P n (below T [i])=w.length := by
    apply le_antisymm (s.distance_le P n hchild)
    obtain ⟨z,hz,hv⟩ := s.distance_witness P n ⟨w,hchild⟩
    have hp : s.route P n T (i::z) := ⟨hr.1,hr.2.1,hr.2.2.1,hv⟩
    have hb := hmin (i::z) hp
    simpa [hz] using hb
  have hy : s.routeDistance P n T = (i::w).length := by
    apply le_antisymm (s.distance_le P n hr)
    obtain ⟨z,hz,hv⟩ := s.distance_witness P n ⟨i::w,hr⟩
    exact (hmin z hv).trans_eq hz
  exact ⟨⟨w,(by simpa using Nat.le_of_succ_le hw),hchild⟩,by rw [hx,hy]; rfl⟩

#print axioms eligible_shortPlan_exists
#print axioms shortPlan_decreases
end
end KiwiLean.S0012.Schedule
