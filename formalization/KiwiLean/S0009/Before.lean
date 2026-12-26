import KiwiLean.S0009.DriftPeak

/-! A favourite candidate is sampled before the terminal crossing.
An exact geometric tail follows by retaining just the excursions
which do not hit the terminal level. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

def Before (a h : ℕ) (n : ℕ) : Set Word :=
  Tick {↑a} (n+1) ∩ {w | localCount w h = 0}

lemma before_stop (a h n : ℕ) : Stop (Before a h n) :=
  (tick_stop _ _).subset inter_subset_left

lemma before_base {a h : ℕ} (p : 0 < a) (q : a < h) :
    Before a h 0 = pass a := by
  ext w
  constructor
  · intro g
    rw [pass_tick (by positivity : (a:ℤ) ≠ 0)]
    exact g.1
  intro g
  refine ⟨by rw [←pass_tick (by positivity : (a:ℤ) ≠ 0)];exact g,?_⟩
  exact Nat.eq_zero_of_not_pos fun e => (show (a:ℤ) < h by exact_mod_cast q).not_ge
    (pass_ceiling g e)

lemma before_next (a h n : ℕ) :
    Before a h (n+1) = join (Before a h n) (Twin 0 (h-a)) := by
  ext w
  rw [Before,tick_join]
  constructor
  · rintro ⟨⟨u,hu,v,hv,rfl⟩,g⟩
    change localCount _ _ = 0 at g
    rw [localCount_append,show tip u = a from (tick_pos hu).2] at g
    exact ⟨u,⟨hu,(Nat.add_eq_zero_iff.mp g).1⟩,v,⟨hv,(Nat.add_eq_zero_iff.mp g).2⟩,rfl⟩
  rintro ⟨u,hu,v,hv,rfl⟩
  refine ⟨⟨u,hu.1,v,hv.1,rfl⟩,?_⟩
  change localCount (u++v) h = 0
  rw [localCount_append,show tip u = a from (tick_pos hu.1).2,
    show localCount u h = 0 from hu.2,show localCount v (h-a) = 0 from hv.2,zero_add]

lemma before_extend {a h : ℕ} (p : 0 < a) (q : a < h) (n : ℕ) :
    join (Before a h n) (pass (h-a)) ⊆ {w | n+1 ≤ localCount w a} ∩ pass h := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  have E : tip u = a := (tick_pos hu.1).2
  have F : localCount u h = 0 := hu.2
  have G : localCount u a = n+1 := hu.1.1
  rw [pass_tick (by omega : (h:ℤ)-(a:ℤ) ≠ 0),tick_one] at hv
  refine ⟨by change n+1 ≤ localCount _ _;rw [localCount_append,G];omega,?_⟩
  rw [pass_tick (by omega : (h:ℤ) ≠ 0),tick_one,tip_append,E,
    localCount_append,E,F,hv.1,hv.2]
  exact ⟨rfl,by omega⟩

namespace Tilt
variable (V : Tilt)

lemma drift_stay {z : ℤ} (e : z ≠ 0) : V.drift.law.real (Twin 0 z) = 1-V.escape z := by
  have H := V.twin_stay e
  rw [V.law_real (z := 0) (fun _ hw => (twin_mem.mp hw).2.1),zpow_zero,one_mul] at H
  exact H

lemma before_price {a h : ℕ} (p : 0 < a) (q : a < h) (n : ℕ) :
    V.drift.law.real (Before a h n) = (1-V.escape (h-a))^n := by
  induction n with
  | zero => rw [before_base p q,V.drift_pass,pow_zero]
  | succ n ih =>
    rw [before_next,Coin.join_real _ (before_stop _ _ _),V.drift_stay (by omega),ih,pow_succ]

lemma visits_before {a h : ℕ} (p : 0 < a) (q : a < h) (n : ℕ) :
    (1-V.escape (h-a))^n ≤ (V.through h).real {w | n+1 ≤ localCount w a} := by
  rw [through,measureReal_def,Measure.restrict_apply (word_meas _)]
  have F := V.drift.finite ((pass_stop h).subset (inter_subset_right
    (s := {w | n+1 ≤ localCount w a})))
  apply le_trans _ (measureReal_mono (before_extend p q n) F)
  rw [V.drift.join_real (before_stop _ _ _),V.before_price p q,
    show (h:ℤ)-(a:ℤ) = ↑(h-a:ℕ) by omega,V.drift_pass,mul_one]

end Tilt
end KiwiLean.S0009
