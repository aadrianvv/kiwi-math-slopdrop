import KiwiLean.S0009.Pass
import KiwiLean.S0009.Duration

/-! Return-time composition for finite sets of marked sites. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

lemma tick_one_branch (b : Bool) :
    branch (Tick {0} 1) b = pass (-(step b)) := by
  have E : step b ≠ 0 := by cases b <;> simp [step]
  rw [pass_tick (neg_ne_zero.mpr E)]
  ext w
  have H (S : Set ℤ) : w = [] → arrivals w S = 1 → False := by rintro rfl; simp
  simp only [branch,Tick,mem_ofPred_eq,arrivals_cons,mem_singleton_iff,
    ite_eq_right E,zero_add,shifted_singleton,zero_sub,List.cons_ne_nil,false_or,tip_cons]
  constructor
  · exact fun ⟨a,t⟩ => ⟨a,Or.inr (by omega)⟩
  rintro ⟨a,t⟩
  have := t.resolve_left (fun q => H _ q a)
  exact ⟨a,by omega⟩

lemma tick_pos {w : Word} {S : Set ℤ} {k : ℕ} (h : w ∈ Tick S (k+1)) :
    w ≠ [] ∧ tip w ∈ S := by
  have q : w ≠ [] := by intro e; have := h.1; simp [e] at this
  exact ⟨q,h.2.resolve_left q⟩

lemma tick_chain (k l : ℕ) (S : Set ℤ) :
    Tick S (k+l) = chain (Tick S k) (fun u => Tick (shifted S (tip u)) l) := by
  ext w
  constructor
  · intro h
    obtain ⟨u,hu,v,rfl⟩ := tick_split (show k ≤ arrivals w S by rw [h.1];omega)
    have E := h.1
    rw [arrivals_append,hu.1] at E
    refine ⟨u,hu,v,⟨by omega,?_⟩,rfl⟩
    rcases h.2 with q|q
    · exact Or.inl (List.append_eq_nil_iff.mp q).2
    exact Or.inr (by change tip u+tip v ∈ S; rw [←tip_append];exact q)
  rintro ⟨u,hu,v,hv,rfl⟩
  refine ⟨by rw [arrivals_append,hu.1,hv.1],?_⟩
  rcases hv.2 with rfl|e
  · simpa only [List.append_nil] using hu.2
  exact Or.inr (by rw [tip_append];exact e)

lemma tick_join {k : ℕ} (l : ℕ) (z : ℤ) :
    Tick {z} (k+1+l) = join (Tick {z} (k+1)) (Tick {0} l) := by
  rw [tick_chain (k+1)]
  have F (w : Word) (h : w ∈ Tick {z} (k+1)) : shifted {z} (tip w) = {0} := by
    rw [shifted_singleton,show tip w = z from (tick_pos h).2,sub_self]
  ext w
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact ⟨u,hu,v,by simpa only [F u hu] using hv,rfl⟩
  rintro ⟨u,hu,v,hv,rfl⟩
  exact ⟨u,hu,v,by simpa only [F u hu] using hv,rfl⟩

@[simp] lemma tick_zero (S : Set ℤ) : Tick S 0 = {[]} :=
  stop_empty (tick_stop _ _) ⟨rfl,Or.inl rfl⟩

lemma Coin.return_law (P : Coin) (n : ℕ) :
    P.law.real (Tick {0} n) = (P.law.real (Tick {0} 1))^n := by
  induction n with
  | zero => simp [measureReal_def]
  | succ n ih =>
    rw [Nat.add_comm n,show 1+n = (0+1)+n by omega,tick_join,P.join_real (tick_stop _ _),ih,
      pow_add,pow_one]

lemma Coin.visit_law (P : Coin) (z : ℤ) (n : ℕ) :
    P.law.real (Tick {z} (n+1)) =
      P.law.real (Tick {z} 1)*(P.law.real (Tick {0} 1))^n := by
  rw [Nat.add_comm n,show 1+n = (0+1)+n by omega,tick_join,P.join_real (tick_stop _ _),
    P.return_law]

end KiwiLean.S0009
