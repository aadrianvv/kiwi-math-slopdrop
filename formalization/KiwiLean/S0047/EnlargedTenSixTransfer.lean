import KiwiLean.S0047.EnlargedTenLastProfiles

/-! Exact-capacity signed transfer at bottom six. The four leading
staircase columns and the parity column are fixed in advance. This
uses only a single signed cyclic shape, avoiding a universal base. -/
namespace KiwiLean.S0047.TenWide.Six
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ShortTail Greedy
open Shape Shape.ArmPacket TwelveResidual ColumnLR Finset Contraction

def Stair (l : List ℕ) : Prop :=
  ∃ t : Tableau (staircase 6).card (columnShape l), ∀ p, HasSignedCyclic t p

def ds (r : ℕ) := Demand.palette 10 6 r
def need (r t : ℕ) := bound (ds r) [9,9,9,8,4,4,4,3] t

theorem packed (r : ℕ) (L : List (ℕ × ℕ))
    (mass : (ds r).sum = (L.map (fun v => v.1-v.2)).sum)
    (cut : ∀ t, t ≤ 8 → need r t ≤ ((L.map (fun v => v.1-v.2)).map (min t)).sum) :
    ∃ V : Fin L.length → Finset (Fin (ds r).length),
      Counts (bitsOf V) 0 (ds r) ∧ ∀ j, (V j).card = residual L j := by
  have bal : 0+(∑ i, (ds r).get i) = ∑ j, residual L j := by
    rw [zero_add,Demand.sum_get,mass]
    simpa using (Medium.residual_entries L id).symm
  have C : ∀ T : Finset (Fin (ds r).length),
      (∑ i ∈ T, (ds r).get i) ≤ ∑ j, min (residual L j) T.card := by
    intro T
    have H := T.card_le_univ
    rw [Fintype.card_fin] at H
    apply (sum_bound (ds r) [9,9,9,8,4,4,4,3] T).trans
    apply (cut T.card H).trans
    rw [←Medium.residual_entries]
    exact le_of_eq (sum_congr rfl fun _ _ => min_comm ..)
  obtain ⟨V,dem,cap,_,zero⟩ := reserve_slots (residual L) ∅ (ds r).get bal C (by simp)
  refine ⟨V,counts_from_matrix _ _ _ ?_,?_⟩
  · intro i
    simpa only [Nat.zero_add,bits_mass] using dem i
  intro j
  have E := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero j (mem_univ j)
  have := cap j
  omega

set_option maxHeartbeats 600000 in
theorem transfer {r z : ℕ} (L : List (ℕ × ℕ)) (bot ys : List ℕ)
    (pos : r%2 ≤ z) (allow : ∀ v ∈ L, v.2 ≤ v.1)
    (start : L.map Prod.snd = bot++ys) (cyc : Stair ((z-r%2)::bot))
    (U : ∀ i ∈ ys, i ≤ 4)
    (arm : SomeSign (armShape (r/2) (1+r%2)) (tailDiagram ys))
    (mass : (ds r).sum = (L.map (fun v => v.1-v.2)).sum)
    (cut : ∀ t, t ≤ 8 → need r t ≤ ((L.map (fun v => v.1-v.2)).map (min t)).sum) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega))
      (columnShape (z::L.map Prod.fst)) := by
  let σ := armShape (r/2) (1+r%2)
  let D := 30+2*r+(staircase 6).colLen 0+σ.colLen 0+(hAdd (staircase 6) σ).colLen 0
  let a : Fin (L.length+1) → ℕ := Fin.cases (z-r%2) (fun j => (L.get j).2)
  obtain ⟨V,C,sat⟩ := packed r L mass cut
  have eq : layout a = hAdd (columnShape ((z-r%2)::bot)) (tailDiagram ys) := by
    unfold layout a
    rw [List.ofFn_succ]
    simp only [Fin.cases_zero,Fin.cases_succ]
    rw [show List.ofFn (fun j => (L.get j).2) = L.map Prod.snd from List.ofFn_getElem_eq_map L Prod.snd,start,←pile_short ys U]
    apply eq_of_rows
    intro i
    simp only [hAdd_row,columnShape_rowLen,List.countP_cons,List.countP_append]
    omega
  have first : ∀ p, Masked (bottomLetters 6 D) (hAdd (staircase 6) σ) (layout a) p := by
    obtain ⟨t,P⟩ := cyc
    rw [eq]
    have room : σ.colLen 0 ≤ 2 := twoRow_height ..
    exact enlarged_bottom_packet (by dsimp only [D];omega) le_rfl (by dsimp only [D];omega)
      (by omega) (by dsimp only [D];omega) t P arm
  have actual := entire_signed_palette (m:=10) (k:=6) (r:=r) (by decide) (by decide) (by decide)
    (by dsimp only [D];omega) _ _ _ (bits_bound V) (bits_zero V) C first
  have out : (fun j => a j + blockLoad (bitsOf V) 0 (ds r).length j + extra 0 r j)
      = Fin.cases z (fun j => (L.get j).1) := by
    funext j
    refine Fin.cases ?_ (fun u => ?_) j
    · simp only [a,Fin.cases_zero,bits_total_zero,extra,ite_true];omega
    · simp only [a,Fin.cases_succ,bits_total_succ,extra,Fin.succ_ne_zero,ite_false]
      have A := allow _ (List.get_mem L u)
      rw [sat,Greedy.residual]
      omega
  change Both _ (layout fun j => a j + blockLoad (bitsOf V) 0 (ds r).length j + extra 0 r j) at actual
  rw [out,layout,List.ofFn_succ] at actual
  simp only [Fin.cases_zero,Fin.cases_succ] at actual
  rw [show List.ofFn (fun j => (L.get j).1) = L.map Prod.fst from List.ofFn_getElem_eq_map L Prod.fst] at actual
  exact actual

#print axioms transfer
end
end KiwiLean.S0047.TenWide.Six
