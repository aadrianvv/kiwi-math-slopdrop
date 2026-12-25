import KiwiLean.S0047.EnlargedTenDepthThreeTable

/-! Reduction of genuine row cuts to the endpoint checks. Replacing
a partially seen row by the last leading length adds the difference
to the clipped tail. A fully seen cut can instead raise the row
to eight without increasing the amount required from the tail. -/
namespace KiwiLean.S0047.TenWide.Third
open Adaptive ShortTail TwelveResidual

theorem clip_le (l : List ℕ) {q t M : ℕ} (pos : 0 < q)
    (bounds : ∀ i ∈ l, i ≤ q) (mass : M ≤ l.sum) : clip q t M ≤ (l.map (min t)).sum := by
  unfold clip
  split
  · exact clipped_area_bound l pos (by assumption) bounds mass
  · have eq : l.map (min t) = l := by
      conv_rhs => rw [←List.map_id l]
      exact List.map_congr_left (fun i hi => min_eq_right ((bounds i hi).trans (by omega)))
    rwa [eq]

theorem endpoint {x w b : ℕ} (t a : ℕ) (wp : 4 ≤ w) (wx : w ≤ x) (xu : x ≤ 9)
    (ab : a ≤ 4) (nine : x = 9 → b = 9) :
    ∃ X ∈ edges b w, (x = 9 → X = 9) ∧ x-X ≤ w ∧
        min t (X-a) + (x-X) ≤ min t (x-a) := by
  by_cases eq : x = 9
  · refine ⟨9,?_,by simp,by omega,by omega⟩
    simp [edges,nine eq]
    split <;> simp
  have E : edges b w = if b = 9 then [9,8,w] else [8,w] := by simp [edges,show w ≠ 9 by omega]
  by_cases room : x-a ≤ t
  · exact ⟨w,by rw [E];split <;> simp,by omega,by omega,by omega⟩
  · exact ⟨8,by rw [E];split <;> simp,by omega,by omega,by omega⟩

theorem load_bounds {r : ℕ} (rp : 10 ≤ r) (ru : r ≤ 15) :
    loadY r ≤ 4 ∧ loadZ r ≤ 4 ∧ loadW r ≤ 4 ∧ 4+loadY r+loadZ r+loadW r = r ∧
    (r%2=1 ∨ ∀ j, 1 ≤ j → j ≤ 3 → [4,loadY r,loadZ r,loadW r].count j%2 = 0) := by
  interval_cases r <;> refine ⟨by decide,by decide,by decide,by decide,?_⟩
  all_goals first | exact Or.inl (by decide) | (right;intro j jp ju;interval_cases j <;> decide)

set_option maxHeartbeats 600000 in
private theorem small {r b x y z w t : ℕ} (l : List ℕ)
    (rp : 10 ≤ r) (ru : r ≤ 15) (bl : 8 ≤ b) (bu : b ≤ 9)
    (xb : x ≤ b) (yx : y ≤ x) (zy : z ≤ y) (wz : w ≤ z) (wp : 4 ≤ w)
    (mass : 55+2*r ≤ budget b+x+y+z+w+l.sum)
    (cap : ∀ i ∈ l, i ≤ w) (ht : t ≤ 7) :
    ask r t ≤ min t (first b) + 3*t + min t (x-4) + min t (y-loadY r) +
      min t (z-loadZ r) + min t (w-loadW r) + (l.map (min t)).sum := by
  obtain ⟨A,B,_⟩ := load_bounds rp ru
  obtain ⟨X,hX,eX,cX,pX⟩ := endpoint (x:=x) (b:=b) t 4 wp (by omega) (by omega) (by decide) (by omega)
  obtain ⟨Y,hY,eY,cY,pY⟩ := endpoint (x:=y) (b:=X) t _ wp (by omega) (by omega) A (by omega)
  obtain ⟨Z,hZ,_,cZ,pZ⟩ := endpoint (x:=z) (b:=Y) t _ wp wz (by omega) B (by omega)
  have T := vertex_check ⟨r-10,by omega⟩ ⟨b-8,by omega⟩ ⟨w-4,by omega⟩ ⟨t,by omega⟩
  simp only [Nat.sub_add_cancel rp,Nat.sub_add_cancel bl,Nat.sub_add_cancel wp] at T
  apply (T (by omega) _ hX _ hY _ hZ).trans
  have C := clip_le ((x-X)::(y-Y)::(z-Z)::l) (q:=w) (t:=t) (M:=55+2*r-budget b-X-Y-Z-w)
    (by omega) (by intro i hi;simp only [List.mem_cons] at hi
                   rcases hi with rfl|rfl|rfl|hi <;> first | assumption | exact cap i hi)
    (by simp only [List.sum_cons,Nat.sub_le_iff_le_add];omega -splitMinMax)
  simp only [List.map_cons,List.sum_cons] at C
  unfold quoteCut
  have P₁ := min_le_right t (x-X)
  have P₂ := min_le_right t (y-Y)
  have P₃ := min_le_right t (z-Z)
  omega -splitMinMax -splitNatSub

set_option maxHeartbeats 600000 in
theorem block_cuts {r f b c q v : ℕ} (rem : List ℕ)
    (rp : 10 ≤ r) (ru : r ≤ 17) (fb : f+b ≤ 18) (bf : b ≤ f)
    (cb : c ≤ b) (qc : q ≤ c) (vq : v ≤ q) (vl : 7 ≤ v)
    (mass : f+b+c+q+v+rem.sum = 55+r) (cap : ∀ i ∈ rem, i ≤ 9)
    (test : ∀ t, t ≤ 7 → ask r t ≤ min t (first (max b 8)) + 3*t + (rem.map (min t)).sum)
    (a k : ℕ) (ha : a ≤ 4) (hk : k ≤ (Demand.other 10).length) :
    RowCuts r f b c q v rem a k := by
  change k ≤ 9 at hk
  have K := requests ⟨r-10,by omega⟩ ⟨a,by omega⟩ ⟨k,by omega⟩
  simp only [Nat.sub_add_cancel rp] at K
  have I := min_le_min_left k (by omega : 6 ≤ v-r%2)
  by_cases low : a+k ≤ 7
  · apply (K.1 low).trans
    have H := test _ low
    have E : first (max b 8) ≤ f-6 := by unfold first;split <;> omega
    rw [min_eq_left (by omega : a+k ≤ b),min_eq_left (by omega : a+k ≤ c),
      min_eq_left (by omega : a+k ≤ q)]
    have J := min_le_min_left (a+k) E
    omega -splitMinMax -splitNatSub
  by_cases eight : a+k = 8
  · apply (K.2.1 eight).trans
    have S := clip_le ((f-6)::b::c::q::rem) (by decide : 0 < 9) (t:=a+k)
      (by intro i hi;simp only [List.mem_cons] at hi
          rcases hi with rfl|rfl|rfl|rfl|hi <;> first | omega | exact cap i hi)
      (by simp only [List.sum_cons];omega : 40+r ≤ ((f-6)::b::c::q::rem).sum)
    simp only [List.map_cons,List.sum_cons] at S
    omega -splitMinMax -splitNatSub
  apply (K.2.2 (by omega)).trans
  have eq : rem.map (min (a+k)) = rem := by
    conv_rhs => rw [←List.map_id rem]
    exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by omega)))
  rw [eq,min_eq_right (by omega : f-6 ≤ a+k),min_eq_right (by omega : b ≤ a+k),
    min_eq_right (by omega : c ≤ a+k),min_eq_right (by omega : q ≤ a+k)]
  omega

set_option maxHeartbeats 600000 in
theorem cuts {r f b c q v x y z w : ℕ} (l : List ℕ)
    (rp : 10 ≤ r) (ru : r ≤ 15) (fb : f+b ≤ 18) (bf : b ≤ f)
    (cb : c ≤ b) (qc : q ≤ c) (vq : v ≤ q) (vl : 7 ≤ v)
    (xv : x ≤ v) (yx : y ≤ x) (zy : z ≤ y) (wz : w ≤ z) (wp : 4 ≤ w)
    (mass : f+b+c+q+v+x+y+z+w+l.sum = 55+2*r) (cap : ∀ i ∈ l, i ≤ w)
    (a k : ℕ) (ha : a ≤ 4) (hk : k ≤ (Demand.other 10).length) :
    RowCuts r f b c q v ((x-4)::(y-loadY r)::(z-loadZ r)::(w-loadW r)::l) a k := by
  obtain ⟨A,B,D,R,_⟩ := load_bounds rp ru
  refine block_cuts _ rp (by omega) fb bf cb qc vq vl ?_ ?_ ?_ a k ha hk
  · simp only [List.sum_cons]
    omega
  · intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|rfl|hi <;> first | omega | exact (cap i hi).trans (by omega)
  intro t ht
  have H := small (b:=max b 8) (x:=x) (y:=y) (z:=z) l rp ru (by omega) (by omega)
    (by omega) yx zy wz wp (by unfold budget;split <;> omega) cap ht
  simp only [List.map_cons,List.sum_cons]
  omega -splitMinMax -splitNatSub

#print axioms cuts
end KiwiLean.S0047.TenWide.Third
