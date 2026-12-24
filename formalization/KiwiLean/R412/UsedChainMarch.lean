import KiwiLean.R412.UsedInterpolation

/-! A consecutive sequence of distinct named fine edges is traversed
at unit coordinates across the concatenated interval. The parameter
is exact on each old fine edge, not just at its endpoints. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive
namespace March

variable {E Y : Type*} [MetricSpace Y] (T : Host Y E) (g : ℕ → E)

def runningCost (k : ℕ) : ℝ := ∑ i∈range k,T.length (g i)

@[simp] theorem prefix_zero : runningCost T g 0=0 := by simp [runningCost]

theorem prefix_succ (k : ℕ) : runningCost T g (k+1)=runningCost T g k+T.length (g k) := sum_range_succ _ _

theorem prefix_mono (nn : ∀ i, 0≤T.length (g i)) : Monotone (runningCost T g) :=
  monotone_nat_of_le_succ (fun i => by rw [prefix_succ]; exact le_add_of_nonneg_right (nn i))

theorem prefix_nonneg (nn : ∀ i, 0≤T.length (g i)) (k : ℕ) : 0≤runningCost T g k := by
  simpa only [prefix_zero] using prefix_mono T g nn (Nat.zero_le k)

theorem prefix_strictMono (pos : ∀ i, 0<T.length (g i)) : StrictMono (runningCost T g) :=
  strictMono_nat_of_lt_succ (fun i => by rw [prefix_succ]; exact lt_add_of_pos_right _ (pos i))

theorem prefix_cover (_nn : ∀ i, 0≤T.length (g i)) {n : ℕ} (hn : 0<n) {s : ℝ}
    (hs : s∈Set.Icc 0 (runningCost T g n)) :
    ∃ i<n, ∃ t∈Set.Icc 0 (T.length (g i)), s=runningCost T g i+t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : s < runningCost T g n
    · have hp : 0<n := by
        by_contra! h0
        have h1 : n=0 := by omega
        rw [h1,prefix_zero] at h
        exact (not_lt_of_ge hs.1) h
      obtain ⟨i,hi,t,ht,hEq⟩ := ih hp ⟨hs.1,h.le⟩
      exact ⟨i,hi.trans (Nat.lt_succ_self _),t,ht,hEq⟩
    refine ⟨n,Nat.lt_succ_self _,s-runningCost T g n,⟨sub_nonneg.mpr (le_of_not_gt h),?_⟩,by ring⟩
    have hu := hs.2
    rw [prefix_succ] at hu
    linarith only [hu]

def directBetween {e : E} (nn : 0≤T.length e) {x y : Y}
    (a : T.atPos e 0=x) (b : T.atPos e (T.length e)=y) : March T x y (T.length e) where
  run := T.atPos e
  pieces := {(e,false)}
  coord _ t := t
  nn := nn
  start := a
  finish := b
  lip := (March.direct e nn).lip
  speed _ _ _ := rfl
  cover := (March.direct e nn).cover

theorem chain {n : ℕ} (v : ℕ → Y) (nn : ∀ i, 0≤T.length (g i))
    (start : ∀ i<n, T.atPos (g i) 0=v i)
    (finish : ∀ i<n, T.atPos (g i) (T.length (g i))=v (i+1))
    (distinct : ∀ i<n, ∀ j<n, g i=g j → i=j) :
    ∃ J : March T (v 0) (v n) (runningCost T g n),
      (∀ p∈J.pieces, ∃ i<n, p.1=g i) ∧
      ∀ i<n, ∀ s∈Set.Icc 0 (T.length (g i)), J.run (runningCost T g i+s)=T.atPos (g i) s := by
  induction n with
  | zero =>
    rw [prefix_zero]
    exact ⟨March.stay T (v 0),by simp [March.stay],by simp⟩
  | succ n ih =>
    obtain ⟨P,hP,hC⟩ := ih (fun i h => start i (h.trans (Nat.lt_succ_self _)))
      (fun i h => finish i (h.trans (Nat.lt_succ_self _)))
      (fun i h j k => distinct i (h.trans (Nat.lt_succ_self _)) j (k.trans (Nat.lt_succ_self _)))
    let Q := directBetween T (nn n) (start n (Nat.lt_succ_self _)) (finish n (Nat.lt_succ_self _))
    have off : Disjoint P.pieces Q.pieces := by
      apply disjoint_left.mpr
      intro q hq hq'
      obtain ⟨i,hi,eq⟩ := hP q hq
      have hh : q=(g n,false) := mem_singleton.mp hq'
      have h := distinct i (hi.trans (Nat.lt_succ_self _)) n (Nat.lt_succ_self _)
        (eq.symm.trans (congrArg Prod.fst hh))
      omega
    rw [prefix_succ]
    refine ⟨P.join Q off,?_,?_⟩
    · intro p hp
      change p∈P.pieces ∪ Q.pieces at hp
      rcases mem_union.mp hp with hp|hp
      · obtain ⟨i,hi,eq⟩ := hP p hp
        exact ⟨i,hi.trans (Nat.lt_succ_self _),eq⟩
      · have hh : p=(g n,false) := mem_singleton.mp hp
        exact ⟨n,Nat.lt_succ_self _,congrArg Prod.fst hh⟩
    · intro i hi s hs
      change P.switchAt Q (runningCost T g i+s)=_
      by_cases h : i=n
      · subst i
        rw [P.switch_right Q (le_add_of_nonneg_right hs.1),add_sub_cancel_left]
        rfl
      · have hlt : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h
        have hle : runningCost T g i+s ≤ runningCost T g n :=
          (add_le_add_right hs.2 _).trans
          ((prefix_succ T g i).symm.le.trans (prefix_mono T g nn (Nat.succ_le_of_lt hlt)))
        exact (P.switch_left Q hle).trans (hC i hlt s hs)

#print axioms chain
#print axioms prefix_cover

end March
end KiwiLean.R412.Routing

