import KiwiLean.S0047.NarrowWidthReserve
import KiwiLean.S0047.CyclicBaseStrips
import KiwiLean.S0047.NarrowRoutedCore
namespace KiwiLean.S0047.BaseCert
open Finset OAI.Saxl NarrowGate
open scoped BigOperators
noncomputable section

def minusHook (f:ℕ→ℕ)(j i:ℕ):ℕ:=
  f i-(if i=0 then j else if i<j.choose 2+1 then 1 else 0)
theorem minusHook_mono {f g:ℕ→ℕ}{j i:ℕ}(le:f i≤g i):minusHook f j i≤minusHook g j i:=Nat.sub_le_sub_right le _

def needRank (m j t:ℕ):ℕ:=let k:=if t<j-1 then t else t+1;k*m-k.choose 2

def kernelFits (m j:ℕ)(lo hi:ℕ→ℕ):Bool:=
  decide (2≤j ∧ 2*j≤m ∧ 0<tri m ∧ j.choose 2<tri m ∧ j≤lo 0 ∧ 0<lo (j.choose 2)) &&
  (List.range (m-j)).all fun t=>decide (t=0) ||
    decide (needRank m j t≤mass (tri m) (fun i=>min (minusHook lo j i) t)) ||
    decide (needRank m j t+mass (tri m) (fun i=>minusHook hi j i-t)≤tri m-j-j.choose 2)

theorem padded_sum {μ:YoungDiagram}{n:ℕ} (hn:μ.card≤n) (g:ℕ→ℕ) (zero:∀i,μ.colLen 0 ≤ i→g i=0):
    mass n g=∑i:Fin (μ.colLen 0),g i.val:=by
  rw [mass_eq,Fin.sum_univ_eq_sum_range]
  apply Eq.symm;apply sum_subset (range_mono ((height_le_area μ).trans hn))
  intro i _ hi;exact zero i (by simpa only [mem_range,not_lt] using hi)
theorem padded_res {μ:YoungDiagram}{n j:ℕ}(hn:μ.card≤n):
    mass n (minusHook μ.rowLen j)=∑i:Fin (μ.colLen 0),residualHeight μ j i:=by
  apply padded_sum hn
  intro i hi
  have E:μ.rowLen i=0:=by
    by_contra! no
    have H:(i,0)∈μ:=YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have :=YoungDiagram.mem_iff_lt_colLen.mp H;omega
  simp [minusHook,E]
theorem padded_min {μ:YoungDiagram}{n j t:ℕ}(hn:μ.card≤n):
    mass n (fun i=>min (minusHook μ.rowLen j i) t)=∑i:Fin (μ.colLen 0),min (residualHeight μ j i) t:=by
  apply padded_sum hn
  intro i hi
  have E:μ.rowLen i=0:=by
    by_contra! no
    have H:(i,0)∈μ:=YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have :=YoungDiagram.mem_iff_lt_colLen.mp H;omega
  simp [minusHook,E]

theorem mass_cut (n t:ℕ) (f:ℕ→ℕ):
    mass n (fun i=>min (f i) t)+mass n (fun i=>f i-t)=mass n f:=by
  rw [mass_eq,mass_eq,mass_eq,←sum_add_distrib]
  exact sum_congr rfl fun i _=>by omega

theorem kernel_of_checked {m j:ℕ}{μ:YoungDiagram}(a:Tableau (staircase m).card μ)
    {lo hi:ℕ→ℕ}(b:Between (tri m) μ.rowLen lo hi)(ok:kernelFits m j lo hi=true):
    ∀p,HasSignedCyclic a p:=by
  have E:μ.card=(staircase m).card:=by simpa using (Fintype.card_congr a).symm
  have N:μ.card=tri m:=E.trans (staircase_card _)
  have degree:μ.card=demandPrefix m m:=by
    have X:=staircase_card_double m;have Y:=twice_triangle m
    rw [Nat.mul_add,Nat.mul_one] at X;omega
  simp only [kernelFits,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨jp,fit,pos,room,width,height⟩,ranks⟩:=ok
  have W:j≤μ.rowLen 0:=width.trans (b 0 pos).1
  have H:j.choose 2+1≤μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (height.trans_le (b _ room).1):(_,0)∈μ)
  have A:=residual_area μ (by omega:0<j) W H
  rw [←padded_res N.le] at A
  have all(k:ℕ)(kp:0<k)(kl:k≤m-j-1):needRank m j k≤∑i,min (residualHeight μ j i) k:=by
    have test:=List.all_eq_true.mp ranks k (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at test
    rw [←padded_min N.le]
    rcases test with (hz|small)|big
    · omega
    · exact small.trans (mass_mono (fun i high=>min_le_min_right _ (minusHook_mono (b i high).1)))
    · have C:=mass_cut (tri m) k (minusHook μ.rowLen j)
      have V:=mass_mono (n:=tri m) (f:=fun i=>minusHook μ.rowLen j i-k) (g:=fun i=>minusHook hi j i-k)
        (fun i high=>Nat.sub_le_sub_right (minusHook_mono (b i high).2) k)
      omega
  apply geometric_narrow_both μ a jp fit degree W H
  · intro k kp bound
    simpa [needRank,bound] using all k kp (by omega)
  · intro k low bound
    simpa [needRank,not_lt.mpr low] using all k (by omega) bound
#print axioms kernel_of_checked
end
end KiwiLean.S0047.BaseCert
