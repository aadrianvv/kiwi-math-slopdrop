import KiwiLean.S0047.EnlargedTenResidualSigned

/-! When the fourth column has height eight, at least 69 cells
are in the first eight rows. At odd radius, place three short loads
of three after the first five rows. The tail has width at most three,
so cuts of size at least four see it in full. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram ShortTail TwelveResidual

private def lower (r a k : ℕ) :=
  let t := a+k
  min t 3 + 3*min t 9 + min k 8 +
    if t ≤ 3 then 3*t+concentrated 3 t (r-8) else 10+r-3*(6-t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : ∀ i : Fin 5, ∀ a : Fin 5, ∀ k : Fin 10,
    let r := 9+2*i.val
    bound (Demand.marked 10 r) (Demand.marked 10 r) a +
      bound (Demand.other 10) [8,4,3,3,3,3,2,2,2] k ≤ lower r a k := by decide +kernel

private theorem cuts {r x y z : ℕ} (rem : List ℕ)
    (rp : 9 ≤ r) (ru : r ≤ 17) (odd : r%2 = 1)
    (xu : x ≤ 9) (yx : y ≤ x) (zy : z ≤ y) (zl : 6 ≤ z)
    (mass : x+y+z+rem.sum = 19+r) (cap : ∀ i ∈ rem, i ≤ 3)
    (a k : ℕ) (ha : a ≤ 4) (hk : k ≤ (Demand.other 10).length) :
    RowCuts r 9 9 9 9 9 ((x-3)::(y-3)::(z-3)::rem) a k := by
  change k ≤ 9 at hk
  have K := table ⟨(r-9)/2,by omega⟩ ⟨a,by omega⟩ ⟨k,by omega⟩
  simp only [show 9+2*((r-9)/2) = r by omega] at K
  apply K.trans
  dsimp only [lower]
  simp only [List.map_cons,List.sum_cons,odd]
  split
  · have T := clipped_area_bound rem (by decide : 0 < 3)
      (by assumption : a+k ≤ 3) cap (by omega : r-8 ≤ rem.sum)
    omega
  · have eq : rem.map (min (a+k)) = rem := by
      conv_rhs => rw [←List.map_id rem]
      exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by omega)))
    rw [eq]
    omega

set_option maxHeartbeats 600000 in
theorem eight_tall_rows {r : ℕ} {μ : YoungDiagram}
    (area : μ.card = 55+2*r) (low : rowPrefix μ 2 ≤ 18)
    (head : μ.colLen 0+μ.colLen 1+μ.colLen 2 ≤ 2*r+10)
    (height : μ.colLen 3 = 8) :
    ∃ (x y z : ℕ) (l : List ℕ), μ.rowLens = 9::9::9::9::9::x::y::z::l ∧
      x ≤ 9 ∧ y ≤ x ∧ z ≤ y ∧ 6 ≤ z ∧ x+y+z+l.sum = 10+2*r ∧ ∀ i ∈ l, i ≤ 3 := by
  have Q := corner_equality μ 3
  rw [height] at Q
  have H := μ.colLen_anti 0 3 (by decide)
  have R₀ := μ.rowLen_anti 0 1 (by decide)
  have R₁ := μ.rowLen_anti 1 2 (by decide)
  have R₂ := μ.rowLen_anti 2 3 (by decide)
  have R₃ := μ.rowLen_anti 3 4 (by decide)
  have R₄ := μ.rowLen_anti 4 5 (by decide)
  have R₅ := μ.rowLen_anti 5 6 (by decide)
  have R₆ := μ.rowLen_anti 6 7 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose]
    at Q low
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (by omega : 8 ≤ μ.colLen 0)
  let l := (List.range n).map (fun i => μ.rowLen (8+i))
  have rows : μ.rowLens = 9::9::9::9::9::μ.rowLen 5::μ.rowLen 6::μ.rowLen 7::l := by
    unfold YoungDiagram.rowLens
    rw [hn,List.range_add,List.map_append,List.map_map]
    change μ.rowLen 0::μ.rowLen 1::μ.rowLen 2::μ.rowLen 3::μ.rowLen 4::
      μ.rowLen 5::μ.rowLen 6::μ.rowLen 7::l = _
    rw [show μ.rowLen 0 = 9 by omega,show μ.rowLen 1 = 9 by omega,show μ.rowLen 2 = 9 by omega,
      show μ.rowLen 3 = 9 by omega,show μ.rowLen 4 = 9 by omega]
  have total := μ.sum_rowLens_eq_card
  rw [rows,area] at total
  simp only [List.sum_cons] at total
  refine ⟨_,_,_,_,rows,by omega,R₅,R₆,by omega,by omega,?_⟩
  intro i hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  by_contra! h
  have M : (8+k,3) ∈ μ := mem_iff_lt_rowLen.mpr h
  have := mem_iff_lt_colLen.mp M
  omega

theorem odd_rows {r : ℕ} {μ : YoungDiagram} (rp : 9 ≤ r) (ru : r ≤ 17)
    (odd : r%2 = 1) (area : μ.card = 55+2*r) (low : rowPrefix μ 2 ≤ 18)
    (head : μ.colLen 0+μ.colLen 1+μ.colLen 2 ≤ 2*r+10)
    (height : μ.colLen 3 = 8) : Rows μ r := by
  obtain ⟨x,y,z,l,rows,xu,yx,zy,zl,total,cap⟩ := eight_tall_rows area low head height
  have E : l.map (min 4) = l := by
    conv_rhs => rw [←List.map_id l]
    exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by decide)))
  obtain ⟨ys,F,M⟩ := loose_fill (l.map (min 4)) (r-9) (by rw [E];omega)
  have U := F.bounded (k:=4) (by intro i hi;obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi;exact min_le_left _ _)
  obtain ⟨mass,bound⟩ := remain_data F 3 cap
  refine ⟨9,9,9,9,9,x::y::z::l,3::3::3::ys,rows,by decide,by decide,?_,?_,?_,Or.inl odd,?_⟩
  · exact .cons (by omega) (.cons (by omega) (.cons (by omega) F))
  · simp only [List.sum_cons];omega
  · intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|hi <;> first | decide | exact U i hi
  · exact cuts _ rp ru odd xu yx zy zl (by omega) bound

#print axioms odd_rows
end
end KiwiLean.S0047.TenWide
