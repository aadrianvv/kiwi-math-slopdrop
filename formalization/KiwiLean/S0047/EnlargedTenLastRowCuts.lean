import KiwiLean.S0047.EnlargedTenDepthThreeCuts
import KiwiLean.S0047.EnlargedTenLastRowTable

/-! Endpoint reduction for the five short loads at the last two
radii. Four rows have length at least four and the fifth is nonempty. -/
namespace KiwiLean.S0047.TenWide.Third
open Adaptive ShortTail TwelveResidual

theorem last_bounds {r h : ℕ} (rp : 16 ≤ r) (ru : r ≤ 17) (hp : 1 ≤ h) :
    penultimate r h ≤ 4 ∧ lastLoad r h ≤ 4 ∧ lastLoad r h ≤ h ∧
    12+penultimate r h+lastLoad r h = r ∧
    (r%2=1 ∨ ∀ j, 1 ≤ j → j ≤ 3 → [4,4,4,penultimate r h,lastLoad r h].count j%2 = 0) := by
  unfold lastLoad penultimate
  split
  · refine ⟨by decide,by omega,by omega,by omega,Or.inr ?_⟩
    intro j jp ju
    rw [show r=16 by omega]
    interval_cases j <;> decide
  refine ⟨by decide,by omega,by omega,by omega,?_⟩
  interval_cases r
  · right;intro j jp ju;interval_cases j <;> decide
  · exact Or.inl rfl

set_option maxHeartbeats 600000 in
private theorem small {r b x y z w h t : ℕ} (l : List ℕ)
    (rp : 16 ≤ r) (ru : r ≤ 17) (bl : 8 ≤ b) (bu : b ≤ 9)
    (xb : x ≤ b) (yx : y ≤ x) (zy : z ≤ y) (wz : w ≤ z) (wp : 4 ≤ w)
    (hw : h ≤ w) (hp : 1 ≤ h) (mass : 55+2*r ≤ budget b+x+y+z+w+h+l.sum)
    (cap : ∀ i ∈ l, i ≤ h) (ht : t ≤ 7) :
    ask r t ≤ min t (first b) + 3*t + min t (x-4) + min t (y-4) +
      min t (z-4) + min t (w-penultimate r h) + min t (h-lastLoad r h) +
      (l.map (min t)).sum := by
  have U : 4 ≤ max 4 h := le_max_left _ _
  have P := (last_bounds rp ru hp).1
  obtain ⟨X,hX,eX,cX,pX⟩ := endpoint (x:=x) (b:=b) t 4 U (by omega) (by omega) (by decide) (by omega)
  obtain ⟨Y,hY,eY,cY,pY⟩ := endpoint (x:=y) (b:=X) t 4 U (by omega) (by omega) (by decide) (by omega)
  obtain ⟨Z,hZ,eZ,cZ,pZ⟩ := endpoint (x:=z) (b:=Y) t 4 U (by omega) (by omega) (by decide) (by omega)
  obtain ⟨W,hW,_,cW,pW⟩ := endpoint (x:=w) (b:=Z) t _ U (by omega) (by omega) P (by omega)
  have T := last_check ⟨r-16,by omega⟩ ⟨b-8,by omega⟩ ⟨h-1,by omega⟩ ⟨t,by omega⟩
  simp only [Nat.sub_add_cancel rp,Nat.sub_add_cancel bl,Nat.sub_add_cancel hp] at T
  apply (T (by omega) _ hX _ hY _ hZ _ hW).trans
  have C := clip_le ((x-X)::(y-Y)::(z-Z)::(w-W)::l) (q:=max 4 h) (t:=t)
    (M:=55+2*r-budget b-X-Y-Z-W-h)
    (by omega) (by intro i hi;simp only [List.mem_cons] at hi
                   rcases hi with rfl|rfl|rfl|rfl|hi <;>
                     first | assumption | exact (cap i hi).trans (le_max_right _ _))
    (by simp only [List.sum_cons,Nat.sub_le_iff_le_add];omega -splitMinMax)
  simp only [List.map_cons,List.sum_cons] at C
  unfold lastQuote
  have P₁ := min_le_right t (x-X)
  have P₂ := min_le_right t (y-Y)
  have P₃ := min_le_right t (z-Z)
  have P₄ := min_le_right t (w-W)
  omega -splitMinMax -splitNatSub

set_option maxHeartbeats 600000 in
theorem last_cuts {r f b c q v x y z w h : ℕ} (l : List ℕ)
    (rp : 16 ≤ r) (ru : r ≤ 17) (fb : f+b ≤ 18) (bf : b ≤ f)
    (cb : c ≤ b) (qc : q ≤ c) (vq : v ≤ q) (vl : 7 ≤ v)
    (xv : x ≤ v) (yx : y ≤ x) (zy : z ≤ y) (wz : w ≤ z) (wp : 4 ≤ w)
    (hw : h ≤ w) (hp : 1 ≤ h)
    (mass : f+b+c+q+v+x+y+z+w+h+l.sum = 55+2*r) (cap : ∀ i ∈ l, i ≤ h)
    (a k : ℕ) (ha : a ≤ 4) (hk : k ≤ (Demand.other 10).length) :
    RowCuts r f b c q v ((x-4)::(y-4)::(z-4)::(w-penultimate r h)::(h-lastLoad r h)::l) a k := by
  obtain ⟨A,B,D,R,_⟩ := last_bounds rp ru hp
  refine block_cuts _ (by omega) ru fb bf cb qc vq vl ?_ ?_ ?_ a k ha hk
  · simp only [List.sum_cons]
    omega
  · intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|hi <;> first | omega | exact (cap i hi).trans (by omega)
  intro t ht
  have H := small (b:=max b 8) (x:=x) (y:=y) (z:=z) l rp ru (by omega) (by omega)
    (by omega) yx zy wz wp hw hp (by unfold budget;split <;> omega) cap ht
  simp only [List.map_cons,List.sum_cons]
  omega -splitMinMax -splitNatSub

#print axioms last_cuts
end KiwiLean.S0047.TenWide.Third
