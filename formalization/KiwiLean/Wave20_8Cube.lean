import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-! # Ku's Conjecture 5.6 on the ternary cube

Coordinates are numbered 0, 1, 2. The three points of a line form a
nonconstant coordinatewise arithmetic progression: its step automatically
belongs to {-1,0,1} in each coordinate. Every line may contain at most one
occupied point when k = 3.
-/

namespace KiwiLean.Wave20_8Cube
open Finset

abbrev Word (d : ℕ) := Fin d → Fin 3

def Mid {d} (a b c : Word d) : Prop := ∀ i, (a i).val + (c i).val = 2*(b i).val

def Feasible {d} (s : Finset (Word d)) : Prop :=
  ∀ a b c, a ≠ c → Mid a b c →
    ¬ (a ∈ s ∧ b ∈ s) ∧ ¬ (a ∈ s ∧ c ∈ s) ∧ ¬ (b ∈ s ∧ c ∈ s)

def middleSupport {d} (w : Word d) : Finset (Fin d) := univ.filter fun i => w i = 1

theorem ternary_bound {d} (s : Finset (Word d)) (h : Feasible s) : s.card ≤ 2^d := by
  have inj : Set.InjOn middleSupport (s : Set (Word d)) := by
    intro a ha c hc he
    by_contra hne
    let b : Word d := fun i => if a i = c i then a i else 1
    have hm : Mid a b c := by
      intro i
      have hi : a i = 1 ↔ c i = 1 := by
        simpa [middleSupport] using (Finset.ext_iff.mp he i)
      exact (show ∀ u v : Fin 3, (u = 1 ↔ v = 1) →
        u.val + v.val = 2 * (if u = v then u else (1 : Fin 3)).val by decide) _ _ hi
    exact (h a b c hne hm).2.1 ⟨ha,hc⟩
  calc
    s.card = (s.image middleSupport).card := (card_image_of_injOn inj).symm
    _ ≤ Fintype.card (Finset (Fin d)) := card_le_univ _
    _ = 2^d := by simp

/-- Whether two distinct points occur on a common geometric three-line.
The endpoint/midpoint cases test existence of the third coordinate separately. -/
private def share {d} (a b : Word d) : Prop :=
  (∀ i, ∃ t : Fin 3, (a i).val + (b i).val = 2*t.val) ∨
  (∀ i, ∃ t : Fin 3, (a i).val + t.val = 2*(b i).val) ∨
  (∀ i, ∃ t : Fin 3, (b i).val + t.val = 2*(a i).val)

private instance {d} : DecidableRel (@share d) := fun a b => by unfold share; infer_instance

private lemma pairwise_iff {d} (s : Finset (Word d)) :
    Feasible s ↔ (s : Set (Word d)).Pairwise (fun a b => ¬ share a b) := by
  classical
  constructor
  · intro hs a ha b hb hn h
    rcases h with h | h | h
    · choose t ht using h
      exact (hs a t b hn ht).2.1 ⟨ha,hb⟩
    · choose t ht using h
      have ne : a ≠ t := by
        rintro rfl
        apply hn
        funext i
        apply Fin.ext
        have := ht i
        omega
      exact (hs a b t ne ht).1 ⟨ha,hb⟩
    · choose t ht using h
      have ne : b ≠ t := by
        rintro rfl
        apply hn
        funext i
        apply Fin.ext
        have := ht i
        omega
      exact (hs b a t ne ht).1 ⟨hb,ha⟩
  · intro hp a b c hac hm
    have hab : a ≠ b := by
      rintro rfl; apply hac; funext i; apply Fin.ext; have := hm i; omega
    have hbc : b ≠ c := by
      rintro rfl; apply hac; funext i; apply Fin.ext; have := hm i; omega
    exact ⟨fun ⟨ha,hb⟩ => hp ha hb hab (Or.inr (Or.inl fun i => ⟨c i,hm i⟩)),
      fun ⟨ha,hc⟩ => hp ha hc hac (Or.inl fun i => ⟨b i,hm i⟩),
      fun ⟨hb,hc⟩ => hp hb hc hbc (Or.inr (Or.inr fun i => ⟨a i,by simpa [Nat.add_comm] using hm i⟩))⟩

set_option wf.preprocess false in
/-- Check the two cases for the first candidate vertex. In the inclusion case
only compatible vertices remain, and the remaining budget drops by one. -/
private def bounded {V : Type*} (ok : V → V → Bool) (xs : List V) (k : ℕ) : Bool :=
  match xs,k with
  | [],_ => true
  | _::_,0 => false
  | x::ys,n+1 => if ys.length ≤ n then true else
      bounded ok ys (n+1) && bounded ok (ys.filter (ok x)) n
termination_by xs.length
decreasing_by
  all_goals simp_wf
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma bounded_sound {V : Type*} [DecidableEq V] (ok : V → V → Bool)
    (xs : List V) (k : ℕ) (h : bounded ok xs k = true) (s : Finset V)
    (hs : ∀ v ∈ s, v ∈ xs) (hp : (s : Set V).Pairwise fun a b => ok a b = true) :
    s.card ≤ k := by
  induction xs, k using bounded.induct ok generalizing s with
  | case1 k =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by simpa using hs v hv
    simp [he]
  | case2 => simp [bounded] at h
  | case3 x ys n hlen =>
    exact (Finset.card_le_card (t := (x::ys).toFinset) fun v hv => List.mem_toFinset.mpr (hs v hv)).trans
      ((List.toFinset_card_le (x::ys)).trans (by simpa using hlen))
  | case4 x ys n hlen ih1 ih2 =>
    simp only [bounded,ite_eq_right hlen,Bool.and_eq_true] at h
    by_cases hx : x ∈ s
    · have hsub : s.erase x ⊆ s := erase_subset _ _
      have hys (v) (hv : v ∈ s.erase x) : v ∈ ys.filter (ok x) := by
        have hn := ne_of_mem_erase hv
        exact List.mem_filter.mpr ⟨(List.mem_cons.mp (hs v (hsub hv))).resolve_left hn,
          hp hx (hsub hv) hn.symm⟩
      have hh := ih2 h.2 (s.erase x) hys (hp.mono hsub)
      rw [card_erase_of_mem hx] at hh
      omega
    · exact ih1 h.1 s (fun v hv => (List.mem_cons.mp (hs v hv)).resolve_left (by grind)) hp


private def triple (a b c : Fin 3) : Word 3 := fun i =>
  if i = 0 then a else if i = 1 then b else c

private def vertices : List (Word 3) := List.ofFn fun i : Fin 27 =>
  triple (Fin.ofNat 3 (i.val / 9)) (Fin.ofNat 3 (i.val / 3)) (Fin.ofNat 3 i.val)

/-- A maximum feasible configuration in the three-dimensional ternary cube. -/
def six : Finset (Word 3) :=
  {triple 0 0 1, triple 0 1 0, triple 1 0 0, triple 1 1 2, triple 1 2 1, triple 2 1 1}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cube_optimum : Feasible six ∧ six.card = 6 ∧
    ∀ s : Finset (Word 3), Feasible s → s.card ≤ 6 := by
  refine ⟨(pairwise_iff _).mpr ?_,by decide +kernel,?_⟩
  · change ∀ x ∈ six, ∀ y ∈ six, x ≠ y → ¬ share x y
    decide +kernel
  · intro s hs
    let ok (a b : Word 3) := decide (¬ share a b)
    have checked : bounded ok vertices 6 = true := by decide +kernel
    apply bounded_sound ok vertices 6 checked s (fun v _ => ?_)
    · exact fun x hx y hy hxy => decide_eq_true ((pairwise_iff _).mp hs hx hy hxy)
    · exact (show ∀ w : Word 3, w ∈ vertices by decide +kernel) v

/-- Ku takes the maximum over inclusion-maximal feasible configurations.
The six-point witness is saturated because it already attains the upper bound. -/
theorem conjecture_5_6_counterexample :
    Maximal Feasible six ∧
    IsGreatest {r : ℚ | ∃ s : Finset (Word 3), Maximal Feasible s ∧
      r = (s.card : ℚ) / Fintype.card (Word 3)} (2/9) ∧
    (2/9 : ℚ) < 1-2/3 := by
  obtain ⟨hs,hsize,hbound⟩ := cube_optimum
  have hm : Maximal Feasible six := by
    refine ⟨hs,fun t ht hst => ?_⟩
    have hle := hbound t ht
    exact (eq_of_subset_of_card_le hst (hsize ▸ hle)).ge
  have hc : Fintype.card (Word 3) = 27 := by decide
  refine ⟨hm,⟨⟨six,hm,by rw [hc,hsize]; norm_num⟩,?_⟩,by norm_num⟩
  rintro _ ⟨s,h,rfl⟩
  rw [hc]
  have h6 := hbound s h.1
  apply (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr
  exact_mod_cast (show s.card * 9 ≤ 2*27 by omega)

#print axioms ternary_bound
#print axioms cube_optimum
#print axioms conjecture_5_6_counterexample
end KiwiLean.Wave20_8Cube
