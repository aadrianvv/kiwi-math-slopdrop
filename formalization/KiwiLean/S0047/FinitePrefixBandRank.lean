import KiwiLean.S0047.FinitePrefixBand
import KiwiLean.S0047.FinitePrefixRank

/-! A cut test for every completion of a prefix after reserving a fixed lower band. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape
  Twist Finset TripleCap
set_option maxHeartbeats 1500000

def fitsBand : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | i::b,j::r => decide (i ≤ j) && fitsBand b r

def debit : List ℕ → List ℕ → List ℕ
  | [],r => r
  | _::_,[] => []
  | i::b,j::r => (j-i)::debit b r

theorem debit_append {b r : List ℕ} (ys : List ℕ) (fits : fitsBand b r = true) :
    fitsBand b (r++ys) = true ∧ debit b (r++ys) = debit b r ++ ys := by
  induction b generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons i b ih =>
    cases r with
    | nil => contradiction
    | cons j r =>
      rw [fitsBand,Bool.and_eq_true] at fits
      obtain ⟨h,e⟩ := ih fits.2
      simp only [List.cons_append,fitsBand,fits.1,h,Bool.and_self,debit,e,and_self]

theorem debit_fit {b r : List ℕ} (fits : fitsBand b r = true) (t : ℕ) :
    b.length ≤ r.length ∧ (∀ j, bottom r b j ≤ r.get j) ∧
    (∑j, min (r.get j - bottom r b j) t) = clipped (debit b r) t := by
  induction r generalizing b with
  | nil => cases b <;> first | contradiction | simp [clipped,debit]
  | cons j r ih =>
    cases b with
    | nil =>
      obtain ⟨_,h,e⟩ := ih (b:=[]) rfl
      refine ⟨Nat.zero_le _,?_,?_⟩
      · intro k
        refine Fin.cases ?_ (fun l => ?_) k
        · exact Nat.zero_le _
        exact h l
      change (∑k : Fin (r.length+1), min ((j::r).get k - bottom (j::r) [] k) t) = _
      rw [Fin.sum_univ_succ]
      change min (j-0) t + (∑k, min (r.get k - bottom r [] k) t) = _
      rw [e,min_comm]
      rfl
    | cons i b =>
      rw [fitsBand,Bool.and_eq_true,decide_eq_true_eq] at fits
      obtain ⟨le,h,e⟩ := ih fits.2
      have step (k : Fin r.length) : bottom (j::r) (i::b) k.succ = bottom r b k := by
        unfold TripleCap.bottom pad
        rw [show (j::r).length - (i::b).length = r.length-b.length from
          Nat.succ_sub_succ_eq_sub _ _]
        rfl
      refine ⟨Nat.succ_le_succ le,?_,?_⟩
      · intro k
        refine Fin.cases ?_ (fun l => ?_) k
        · exact fits.1
        rw [step]
        exact h l
      change (∑k : Fin (r.length+1), min ((j::r).get k - bottom (j::r) (i::b) k) t) = _
      rw [Fin.sum_univ_succ]
      simp only [step]
      change min (j-i) t + (∑k, min (r.get k - bottom r b k) t) = _
      rw [e,min_comm]
      rfl

def bandCheck (ds b r : List ℕ) (cap n : ℕ) : Bool :=
  decide (0 < cap) && fitsBand b r &&
    (List.range (ds.length+1)).all fun t => decide (exactCutBound ds t ≤
      clipped (debit b r) t + concentrated cap (min t cap) n)

theorem band_sound {k : ℕ} {i : Fin 55} {ds l : List ℕ} {a : ℕ} (good : Prefix.Band k i ds a l)
    {n cap : ℕ} {r ys : List ℕ} {μ : YoungDiagram}
    (area : μ.card = i.val+10) (rows : μ.rowLens = r++ys)
    (size : ys.sum = n) (bound : ∀ i ∈ ys, i ≤ cap)
    (pass : bandCheck ds (a::l) r cap n = true) : Both (finiteSource i) μ := by
  rw [bandCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  obtain ⟨⟨pos,fit⟩,ok⟩ := pass
  obtain ⟨fits,e⟩ := debit_append ys fit
  obtain ⟨le,h,_⟩ := debit_fit fits 0
  refine good.transfer area rows ⟨le,h,?_⟩
  intro t ht
  have H := of_decide_eq_true (ok t ht)
  have clip := clipped_finset (univ : Finset (Fin ys.length)) ys.get pos (min_le_right t cap)
    (fun j _=>bound _ (ys.get_mem j))
    (by rw [Demand.sum_get,size] : n ≤ ∑ j,ys.get j)
  have cut : concentrated cap (min t cap) n ≤ clipped ys t := by
    rw [show clipped ys t = ∑j : Fin ys.length,min t (ys.get j) by
      rw [←List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map ys (min t)).symm]
    refine clip.trans (le_of_eq ?_)
    apply sum_congr rfl
    intro j _
    rw [min_assoc,min_eq_right (bound _ (ys.get_mem j))]
  rw [(debit_fit fits t).2.2,e]
  unfold clipped at H cut ⊢
  rw [List.map_append,List.sum_append]
  omega

#print axioms band_sound
end
end KiwiLean.S0047.FiniteCore.Prefix
