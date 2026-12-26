import KiwiLean.R404.Dec26RankedRoadExteriorRays

/-! Four first Euclidean disk exits, one on each of the four physical
separated roads, have alternating last contacts in the strong sense:
no two disjoint opposite pairs of walks exist INSIDE the actual disk.
The supporting continuations leave the disk and are genuinely disjoint. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock KiwiLean.R398.Arm
open scoped Classical

private theorem extended_pair {a t h:ℕ}{R:ℝ}(small:h≤a)(l z:Fin 4→Site)
    (edge:∀i,adjacent (l i) (z i))(support:∀i,z i∈rayRoad a t h i)
    (far:∀i,R≤euclideanRadius (z i)){A:Set Site}{i j:Fin 4}(P:Walk A (l i) (l j)):
    Walk (A∪(outsideRoad R a t h i∪outsideRoad R a t h j)) (roadTip a t i (z i)) (roadTip a t j (z j)):=by
  let T:=A∪(outsideRoad R a t h i∪outsideRoad R a t h j)
  have tail' (k:Fin 4)(b: k=i∨k=j)(start:l k∈A):Walk T (l k) (roadTip a t k (z k)):=by
    have inclusion:outsideRoad R a t h k⊆T:=by
      rcases b with rfl|rfl
      · exact fun _ h=>Or.inr (Or.inl h)
      exact fun _ h=>Or.inr (Or.inr h)
    exact ((Walk.refl (show l k∈T from Or.inl start)).tail (edge k)
      (inclusion ⟨support k,far k⟩)).trans ((outer_road_walk small k (support k) (far k)).mono inclusion)
  exact ((tail' i (Or.inl rfl) P.1).symm.trans (P.mono subset_union_left)).trans (tail' j (Or.inr rfl) P.target_mem)

theorem roads_forbid_disk_pair {a t h:ℕ}{R:ℝ}(small:h<a)(enclose:2*R≤(a:ℝ)+t)
    (l z:Fin 4→Site)(edge:∀i,adjacent (l i) (z i))(support:∀i,z i∈rayRoad a t h i)
    (far:∀i,R≤euclideanRadius (z i)):
    ¬∃ A B:Set Site,A⊆{x|euclideanRadius x<R} ∧ B⊆{x|euclideanRadius x<R} ∧
       Disjoint A B ∧ Walk A (l 0) (l 2) ∧ Walk B (l 1) (l 3):=by
  rintro ⟨A,B,asub,bsub,d,p,q⟩
  let U:=outsideRoad R a t h
  let H:=B∪(U 1∪U 3)
  let V:=A∪(U 0∪U 2)
  let N:=a+t
  have axis {z:Site}(mem:z∈boxAround 0 N):z∈axisRectangle (-(N:ℤ)) (-(N:ℤ)) (2*N) (2*N):=by
    change max (z.1-0).natAbs (z.2-0).natAbs≤N at mem
    change (-(N:ℤ)≤z.1 ∧ z.1≤ -(N:ℤ)+((2*N:ℕ):ℤ)) ∧ (-(N:ℤ)≤z.2 ∧ z.2≤ -(N:ℤ)+((2*N:ℕ):ℤ))
    omega
  have disk {x:Site}(old:euclideanRadius x<R): x∈boxAround 0 N:=by
    have lower:=latticeRadius_le_twice_euclidean x
    have lhs:(siteRadius x:ℝ)≤((a+t:ℕ):ℝ):=by push_cast;linarith
    change siteRadius (x-0)≤N
    rw [sub_zero]
    exact_mod_cast lhs
  have road (i:Fin 4):U i⊆boxAround 0 N:=fun x hx=>ray_bounds small.le i x hx.1
  have base {E:Set Site}(es:E⊆{x|euclideanRadius x<R})(i j:Fin 4):
      E∪(U i∪U j)⊆axisRectangle (-(N:ℤ)) (-(N:ℤ)) (2*N) (2*N):=by
    intro x h'
    rcases h' with left|lft|rgt
    · exact axis (disk (es left))
    · exact axis (road i lft)
    exact axis (road j rgt)
  have aU (i:Fin 4):Disjoint A (U i):=disjoint_left.mpr fun x hx hy=>(show euclideanRadius x<R from asub hx).not_ge (show R≤euclideanRadius x from hy.2)
  have bU (i:Fin 4):Disjoint B (U i):=disjoint_left.mpr fun x hx hy=>(show euclideanRadius x<R from bsub hx).not_ge (show R≤euclideanRadius x from hy.2)
  have apart {i j:Fin 4}(ne:i≠j):Disjoint (U i) (U j):=(roads_apart small t ne).mono inter_subset_left inter_subset_left
  have hv:Disjoint H V:=by
    simp only [H,V,disjoint_union_left,disjoint_union_right]
    exact ⟨⟨d.symm,(aU 1).symm,(aU 3).symm⟩,⟨bU 0,apart (by decide),apart (by decide)⟩,
      bU 2,apart (by decide),apart (by decide)⟩
  have hN:0<2*N:=by dsimp only [N];omega
  obtain ⟨west,east,south,north⟩:=roadTips_on_four_faces a t z
  have xL:(roadTip a t 3 (z 3)).1= -(N:ℤ):=by simpa only [N,Nat.cast_add] using west
  have yD:(roadTip a t 0 (z 0)).2= -(N:ℤ):=by simpa only [N,Nat.cast_add] using south
  have xR:(roadTip a t 1 (z 1)).1= -(N:ℤ)+((2*N:ℕ):ℤ):=by dsimp only [N];omega
  have yU:(roadTip a t 2 (z 2)).2= -(N:ℤ)+((2*N:ℕ):ℤ):=by dsimp only [N];omega
  obtain ⟨w,wh,wv⟩:=perpendicular_walks_meet hN (base bsub 1 3) (base asub 0 2) xL xR yD yU
    (extended_pair small.le l z edge support far q).symm (extended_pair small.le l z edge support far p)
  exact disjoint_left.mp hv wh.target_mem wv.target_mem

#print axioms roads_forbid_disk_pair
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
