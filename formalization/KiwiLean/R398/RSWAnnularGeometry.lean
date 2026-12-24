import KiwiLean.R398.RSWCorner
import KiwiLean.R398.WindingCircuit

/-! Four overlapping open side crossings of a square produce a
true surrounding open lattice circuit, not just a closed walk. -/

namespace KiwiLean.R404.Triangular

open Set SimpleGraph PlaneCell LatticeWalkGraph
open scoped Classical
noncomputable section

def squareSideTests (r k : ℕ) : Set Config :=
  horizontalRect (-(r:ℤ)) (-(r:ℤ)) (2*r) k ∩
    (horizontalRect (-(r:ℤ)) ((r:ℤ)-(k:ℤ)) (2*r) k ∩
      (verticalRect (-(r:ℤ)) (-(r:ℤ)) k (2*r) ∩
        verticalRect ((r:ℤ)-(k:ℤ)) (-(r:ℤ)) k (2*r)))

theorem squareSideTests_surrounds {r k : ℕ} (hk : 0 < k) (hm : k < r)
    {ω : Config} (h : ω ∈ squareSideTests r k) :
    ∃ C : LatticeCycle, C.Surrounds 0 ∧
      ∀ z ∈ C.vertices, r-k ≤ latticeDist 0 z ∧ latticeDist 0 z ≤ r ∧ ω z = true := by
  let m : ℤ := r
  let d : ℤ := k
  let B := openSites ω ∩ axisRectangle (-m) (-m) (2*r) k
  let T := openSites ω ∩ axisRectangle (-m) (m-d) (2*r) k
  let L := openSites ω ∩ axisRectangle (-m) (-m) k (2*r)
  let R := openSites ω ∩ axisRectangle (m-d) (-m) k (2*r)
  obtain ⟨⟨bl₀,br₀,hbl₀,hbr₀,bw⟩,⟨tl₀,tr₀,htl₀,htr₀,tw⟩,
    ⟨lb₀,lt₀,hlb₀,hlt₀,lw⟩,⟨rb₀,rt₀,hrb₀,hrt₀,rw⟩⟩ := h
  have ebr : br₀.1 = -m+((2*r:ℕ):ℤ) := hbr₀
  have etr : tr₀.1 = -m+((2*r:ℕ):ℤ) := htr₀
  have elt : lt₀.2 = -m+((2*r:ℕ):ℤ) := hlt₀
  have ert : rt₀.2 = -m+((2*r:ℕ):ℤ) := hrt₀
  have lo : -m ≤ m-d := by dsimp [m,d]; omega
  have left_width : -m+d ≤ -m+((2*r:ℕ):ℤ) := by dsimp [m,d]; omega
  have right_width : m-d+d ≤ -m+((2*r:ℕ):ℤ) := by dsimp [m,d]; omega
  have onlyBottom {z : Site} (hz : z ∈ B) : z.2 ≤ -m+d := hz.2.2.2
  have onlyTop {z : Site} (hz : z ∈ T) : m-d ≤ z.2 := hz.2.2.1
  have onlyLeft {z : Site} (hz : z ∈ L) : z.1 ≤ -m+d := hz.2.1.2
  have onlyRight {z : Site} (hz : z ∈ R) : m-d ≤ z.1 := hz.2.1.1
  obtain ⟨bl,blB,blL⟩ := rectangular_walks_meet_in_corner hk hk le_rfl left_width le_rfl left_width
    (A := B) (B := L) inter_subset_right inter_subset_right hbl₀ ebr hlb₀ elt bw lw
  obtain ⟨br,brB,brR⟩ := rectangular_walks_meet_in_corner hk hk lo right_width le_rfl left_width
    (A := B) (B := R) inter_subset_right inter_subset_right hbl₀ ebr hrb₀ ert bw rw
  obtain ⟨tl,tlT,tlL⟩ := rectangular_walks_meet_in_corner hk hk le_rfl left_width lo right_width
    (A := T) (B := L) inter_subset_right inter_subset_right htl₀ etr hlb₀ elt tw lw
  obtain ⟨tr,trT,trR⟩ := rectangular_walks_meet_in_corner hk hk lo right_width lo right_width
    (A := T) (B := R) inter_subset_right inter_subset_right htl₀ etr hrb₀ ert tw rw
  obtain ⟨pB,qB⟩ := walk_with_support ((R398.Arm.walk_reverse blB).trans brB)
  obtain ⟨pR,qR⟩ := walk_with_support ((R398.Arm.walk_reverse brR).trans trR)
  obtain ⟨pT,qT⟩ := walk_with_support ((R398.Arm.walk_reverse trT).trans tlT)
  obtain ⟨pL,qL⟩ := walk_with_support ((R398.Arm.walk_reverse tlL).trans blL)
  let p := pB.append (pR.append (pT.append pL))
  let S := B ∪ (R ∪ (T ∪ L))
  have pS (z : Site) (hz : z ∈ p.support) : z ∈ S := by
    simp only [p,SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hh|hh|hh|hh
    · exact Or.inl (qB _ hh)
    · exact Or.inr (Or.inl (qR _ hh))
    · exact Or.inr (Or.inr (Or.inl (qT _ hh)))
    · exact Or.inr (Or.inr (Or.inr (qL _ hh)))
  have diff : (((r-k:ℕ):ℤ)) = m-d := by dsimp [m,d]; omega
  have margin : 0 < m-d := by dsimp [m,d]; omega
  have sB : scan pB 0 0 = 0 := scan_of_below pB (fun z hz => by
    have e := onlyBottom (qB z hz)
    omega)
  have sT : scan pT 0 0 = 0 := scan_of_above pT (fun z hz => margin.trans_le (onlyTop (qT z hz)))
  have sR : scan pR 0 0 = 0 := scan_of_right pR (fun z hz => margin.trans_le (onlyRight (qR z hz)))
  have sL : scan pL 0 0 = -1 := by
    rw [scan_of_left pL (fun z hz => by have e := onlyLeft (qL z hz); omega)]
    have hb : ¬ 0 < bl.2 := by have e := onlyBottom blB.target_mem; omega
    have ht : 0 < tl.2 := margin.trans_le (onlyTop tlT.target_mem)
    simp [DartLoop.mark,hb,ht]
  have sp : scan p 0 0 ≠ 0 := by
    simp [p,scan_append,sB,sT,sR,sL]
  have rect_box {x y : ℤ} {W H : ℕ}
      (lx : -m ≤ x) (ux : x+(W:ℤ) ≤ m) (ly : -m ≤ y) (uy : y+(H:ℤ) ≤ m) :
      axisRectangle x y W H ⊆ boxAround 0 r := by
    intro z hz
    simp only [boxAround_eq_prod, mem_prod, mem_Icc, Prod.fst_zero, Prod.snd_zero,zero_add,zero_sub]
    exact ⟨⟨lx.trans hz.1.1,hz.1.2.trans ux⟩,⟨ly.trans hz.2.1,hz.2.2.trans uy⟩⟩
  have hh : -m+((2*r:ℕ):ℤ) ≤ m := by dsimp [m]; omega
  have sd : -m+d ≤ m := by dsimp [m,d]; omega
  have se : m-d+d ≤ m := by omega
  have box : S ⊆ boxAround 0 r := by
    intro z hz
    rcases hz with hz|hz|hz|hz
    · exact rect_box le_rfl hh le_rfl sd hz.2
    · exact rect_box lo se le_rfl hh hz.2
    · exact rect_box le_rfl hh lo se hz.2
    · exact rect_box le_rfl sd le_rfl hh hz.2
  have far (z : Site) (hz : z ∈ S) : r-k ≤ latticeDist 0 z := by
    change r-k ≤ max (z-0).1.natAbs (z-0).2.natAbs
    simp only [sub_zero]
    rcases hz with hz|hz|hz|hz
    · exact (show r-k ≤ z.2.natAbs by have v := onlyBottom hz; omega).trans (le_max_right _ _)
    · exact (show r-k ≤ z.1.natAbs by have v := onlyRight hz; omega).trans (le_max_left _ _)
    · exact (show r-k ≤ z.2.natAbs by have v := onlyTop hz; omega).trans (le_max_right _ _)
    · exact (show r-k ≤ z.1.natAbs by have v := onlyLeft hz; omega).trans (le_max_left _ _)
  have no0 : (0:Site) ∉ S := by
    intro hz
    have v := far 0 hz
    rw [latticeDist,sub_zero,siteRadius_zero] at v
    omega
  obtain ⟨C,cS,cSur⟩ := exists_surrounding_cycle box no0 p pS sp
  refine ⟨C,cSur,fun z hz => ⟨far z (cS hz),box (cS hz),?_⟩⟩
  rcases cS hz with hh|hh|hh|hh <;> exact hh.1

#print axioms squareSideTests_surrounds

end
end KiwiLean.R404.Triangular

