import KiwiLean.R404.TriangularRepresentativeDisjoint

/-! Literal side contacts of the closed horizontal rectangle-crossing
trace. The only contacts with either vertical wall are its actual
specified terminal sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RectangleCrossing
open Set Function
open scoped Classical
variable {s : ℕ} (r : RectangleCrossing s)

theorem trace_vertical_bounds {p : Plane} (hp : p ∈ r.trace) :
    -(3*(s:ℝ)) ≤ p.2 ∧ p.2 ≤ 3*(s:ℝ) := by
  obtain ⟨i,⟨t,ht,rfl⟩⟩ := mem_iUnion.mp hp
  have a : -(3*(s:ℝ)) ≤ ((r.path i.castSucc).2:ℝ) ∧ ((r.path i.castSucc).2:ℝ) ≤ 3*(s:ℝ) := by exact_mod_cast (r.inside i.castSucc).2
  have b : -(3*(s:ℝ)) ≤ ((r.path i.succ).2:ℝ) ∧ ((r.path i.succ).2:ℝ) ≤ 3*(s:ℝ) := by exact_mod_cast (r.inside i.succ).2
  change -(3*(s:ℝ)) ≤ ((r.path i.castSucc).2:ℝ)+t*((r.path i.succ).2-(r.path i.castSucc).2) ∧ ((r.path i.castSucc).2:ℝ)+t*((r.path i.succ).2-(r.path i.castSucc).2) ≤ 3*(s:ℝ)
  constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr b.1),
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr a.1),
    mul_nonneg ht.1 (sub_nonneg.mpr b.2),mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr a.2)]

private theorem left_index (hs : 0 < s) {i : Fin (r.length+2)} (h : (r.path i).1 = (s:ℤ)) : i = 0 := by
  rcases r.sideOnly i (Or.inl h) with h0|h1
  · exact h0
  · rw [h1,r.right] at h
    omega

private theorem right_index (hs : 0 < s) {i : Fin (r.length+2)} (h : (r.path i).1 = 2*(s:ℤ)) :
    i = Fin.last (r.length+1) := by
  rcases r.sideOnly i (Or.inr h) with h0|h1
  · rw [h0,r.left] at h
    omega
  · exact h1

theorem trace_left_contact (hs : 0 < s) {p : Plane} (hp : p ∈ r.trace) (h : p.1 = (s:ℝ)) :
    p = sitePoint (r.path 0) := by
  obtain ⟨i,⟨t,ht,rfl⟩⟩ := mem_iUnion.mp hp
  let x : ℝ := (r.path i.castSucc).1
  let y : ℝ := (r.path i.succ).1
  have hx : (s:ℝ) ≤ x := by dsimp [x]; exact_mod_cast (r.inside i.castSucc).1.1
  have hy : (s:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (r.inside i.succ).1.1
  change x+t*(y-x) = s at h
  have A : 0 ≤ (1-t)*(x-s) := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx)
  have B : 0 ≤ t*(y-s) := mul_nonneg ht.1 (sub_nonneg.mpr hy)
  have sum : (1-t)*(x-s)+t*(y-s)=0 := by linarith only [h,show (1-t)*(x-s)+t*(y-s) = x+t*(y-x)-s by ring]
  by_cases t0 : t = 0
  · have eq : x = s := by rw [t0] at h; linarith
    have I := r.left_index (i:=i.castSucc) hs (by dsimp [x] at eq; exact_mod_cast eq)
    rw [t0,edgePoint_zero,I]
  by_cases t1 : t = 1
  · have eq : y = s := by rw [t1] at h; linarith
    have I := r.left_index (i:=i.succ) hs (by dsimp [y] at eq; exact_mod_cast eq)
    rw [t1,edgePoint_one,I]
  have AZ : (1-t)*(x-s)=0 := le_antisymm ((le_add_of_nonneg_right B).trans_eq sum) A
  have BZ : t*(y-s)=0 := le_antisymm ((le_add_of_nonneg_left A).trans_eq sum) B
  have X : x = s := sub_eq_zero.mp ((mul_eq_zero.mp AZ).resolve_left (sub_ne_zero.mpr (Ne.symm t1)))
  have Y : y = s := sub_eq_zero.mp ((mul_eq_zero.mp BZ).resolve_left t0)
  have ix := r.left_index (i:=i.castSucc) hs (by dsimp [x] at X; exact_mod_cast X)
  have iy := r.left_index (i:=i.succ) hs (by dsimp [y] at Y; exact_mod_cast Y)
  exact (by have E : i.val+1=0 := congrArg Fin.val iy; omega : False).elim

theorem trace_right_contact (hs : 0 < s) {p : Plane} (hp : p ∈ r.trace) (h : p.1 = 2*(s:ℝ)) :
    p = sitePoint (r.path (Fin.last (r.length+1))) := by
  obtain ⟨i,⟨t,ht,rfl⟩⟩ := mem_iUnion.mp hp
  let x : ℝ := (r.path i.castSucc).1
  let y : ℝ := (r.path i.succ).1
  have hx : x ≤ 2*(s:ℝ) := by dsimp [x]; exact_mod_cast (r.inside i.castSucc).1.2
  have hy : y ≤ 2*(s:ℝ) := by dsimp [y]; exact_mod_cast (r.inside i.succ).1.2
  change x+t*(y-x) = 2*s at h
  have A : 0 ≤ (1-t)*(2*s-x) := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx)
  have B : 0 ≤ t*(2*s-y) := mul_nonneg ht.1 (sub_nonneg.mpr hy)
  have sum : (1-t)*(2*s-x)+t*(2*s-y)=0 := by linarith only [h,show (1-t)*(2*s-x)+t*(2*s-y)=2*s-(x+t*(y-x)) by ring]
  by_cases t0 : t = 0
  · have eq : x = 2*s := by rw [t0] at h; linarith
    have I := r.right_index (i:=i.castSucc) hs (by dsimp [x] at eq; exact_mod_cast eq)
    rw [t0,edgePoint_zero,I]
  by_cases t1 : t = 1
  · have eq : y = 2*s := by rw [t1] at h; linarith
    have I := r.right_index (i:=i.succ) hs (by dsimp [y] at eq; exact_mod_cast eq)
    rw [t1,edgePoint_one,I]
  have AZ : (1-t)*(2*s-x)=0 := le_antisymm ((le_add_of_nonneg_right B).trans_eq sum) A
  have BZ : t*(2*s-y)=0 := le_antisymm ((le_add_of_nonneg_left A).trans_eq sum) B
  have X : x = 2*s := (sub_eq_zero.mp ((mul_eq_zero.mp AZ).resolve_left (sub_ne_zero.mpr (Ne.symm t1)))).symm
  have Y : y = 2*s := (sub_eq_zero.mp ((mul_eq_zero.mp BZ).resolve_left t0)).symm
  have ix := r.right_index (i:=i.castSucc) hs (by dsimp [x] at X; exact_mod_cast X)
  have iy := r.right_index (i:=i.succ) hs (by dsimp [y] at Y; exact_mod_cast Y)
  exact (by have E : i.val=r.length+1 := congrArg Fin.val ix; omega : False).elim

#print axioms trace_left_contact
#print axioms trace_right_contact
#print axioms trace_vertical_bounds
end KiwiLean.R404.Triangular.RectangleCrossing
end
