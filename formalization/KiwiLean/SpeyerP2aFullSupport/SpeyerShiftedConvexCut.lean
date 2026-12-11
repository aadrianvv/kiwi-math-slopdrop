module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerConvexCut

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]

theorem eval_shifted_mix_mass {A : Type*} [Fintype A] (p : A → ℝ) (v : A → V)
    (L : V →ₗ[ℝ] ℝ) (l : ℝ) (f : A → Bool) (hp1 : ∑ a, p a = 1)
    (h : ∀ a, l+L (v a) = if f a = true then 1 else 0) :
    l+L (∑ a, p a • v a) = layerMass p f true := by
  calc
    _ = ∑ a, p a * (l+L (v a)) := by
      rw [map_sum]
      simp only [map_smul,smul_eq_mul,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hp1,one_mul]
    _ = _ := by
      simp only [h,mul_ite,mul_one,mul_zero,←Finset.sum_filter,layerMass]
theorem shifted_product_binary_cut_mem {S : Set V} {T : Set W} (L : V →ₗ[ℝ] ℝ) (P : W →ₗ[ℝ] ℝ) (l r : ℝ) (hS : ∀ x ∈ S, (l+L x) = 0 ∨ (l+L x) = 1)
    (hT : ∀ y ∈ T, (r+P y) = 0 ∨ (r+P y) = 1)
    {x : V} {y : W} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T)
    {u : ℝ} (hu : 0 ≤ u) (huL : u ≤ (l+L x)) (huP : u ≤ (r+P y))
    (huC : (l+L x) + (r+P y) ≤ 1 + u) :
    (x,y) ∈ convexHull ℝ {z | z.1 ∈ S ∧ z.2 ∈ T ∧
      binaryTable ((l+L x)) ((r+P y)) u (decide ((l+L z.1) = 1)) (decide ((r+P z.2) = 1)) ≠ 0} := by
  obtain ⟨A,_,p,v,hp,hp1,hv,hx'⟩ := mem_convexHull_iff_exists_fintype.mp hx
  obtain ⟨B,_,q,w,hq,hq1,hw,hy'⟩ := mem_convexHull_iff_exists_fintype.mp hy
  let f (a : A) : Bool := decide ((l+L (v a)) = 1)
  let g (b : B) : Bool := decide ((r+P (w b)) = 1)
  have hL : (l+L x) = layerMass p f true := by
    rw [← hx']
    apply eval_shifted_mix_mass _ _ _ _ _ hp1
    intro a
    rcases hS _ (hv a) with h | h <;> simp [f,h]
  have hP : (r+P y) = layerMass q g true := by
    rw [← hy']
    apply eval_shifted_mix_mass _ _ _ _ _ hq1
    intro b
    rcases hT _ (hw b) with h | h <;> simp [g,h]
  rw [hL] at huL
  rw [hP] at huP
  rw [hL,hP] at huC
  obtain ⟨c,hc,hr,hcl,hzero⟩ := binaryCoupling p q f g hp hq hp1 hq1 hu huL huP huC
  rw [← hx',← hy',← product_mix_from_marginals p q v w c hr hcl]
  refine convexHull_mem_of_supported_mix _ _ (fun ab => hc ab.1 ab.2) ?_ ?_
  · rw [Fintype.sum_prod_type]
    simpa only [hr] using hp1
  · intro ab hab
    refine ⟨hv _,hw _,?_⟩
    rw [hx',hy',hL,hP]
    exact fun h => hab (hzero _ _ h)

#print axioms shifted_product_binary_cut_mem

theorem shifted_bool_on_convexHull {S : Set V} (L : V →ₗ[ℝ] ℝ) (l : ℝ)
    (hS : ∀ x ∈ S, (l+L x) = 0 ∨ (l+L x) = 1) {x : V} (hx : x ∈ convexHull ℝ S) :
    0 ≤ (l+L x) ∧ (l+L x) ≤ 1 := by
  obtain ⟨A,_,p,v,hp,hp1,hv,hx'⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have he (a) : 0 ≤ (l+L (v a)) ∧ (l+L (v a)) ≤ 1 := by
    rcases hS _ (hv a) with h | h <;> simp [h]
  rw [← hx',map_sum]
  simp only [map_smul,smul_eq_mul]
  have J : l+(∑ i, p i*L (v i)) = ∑ i,p i*(l+L (v i)) := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hp1,one_mul]
  rw [J]
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (he a).1
  · rw [← hp1]
    exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hp a) (he a).2

theorem shifted_product_binary_cut_le {S : Set V} {T : Set W} (L : V →ₗ[ℝ] ℝ) (P : W →ₗ[ℝ] ℝ) (l r : ℝ) (hS : ∀ x ∈ S, (l+L x) = 0 ∨ (l+L x) = 1)
    (hT : ∀ y ∈ T, (r+P y) = 0 ∨ (r+P y) = 1)
    {x : V} {y : W} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T)
    (hxy : (l+L x) + (r+P y) ≤ 1) :
    (x,y) ∈ convexHull ℝ {z | z.1 ∈ S ∧ z.2 ∈ T ∧ (l+L z.1) + (r+P z.2) ≤ 1} := by
  apply convexHull_mono _ (shifted_product_binary_cut_mem L P l r hS hT hx hy
    (u:=0) le_rfl (shifted_bool_on_convexHull L l hS hx).1
    (shifted_bool_on_convexHull P r hT hy).1 (by simpa using hxy))
  rintro z ⟨hz,hz',hn⟩
  refine ⟨hz,hz',?_⟩
  rcases hS _ hz with h | h <;> rcases hT _ hz' with h' | h'
  · simp [h,h']
  · simp [h,h']
  · simp [h,h']
  · exact False.elim (hn (by simp [h,h',binaryTable]))

theorem shifted_product_binary_cut_ge {S : Set V} {T : Set W} (L : V →ₗ[ℝ] ℝ) (P : W →ₗ[ℝ] ℝ) (l r : ℝ) (hS : ∀ x ∈ S, (l+L x) = 0 ∨ (l+L x) = 1)
    (hT : ∀ y ∈ T, (r+P y) = 0 ∨ (r+P y) = 1)
    {x : V} {y : W} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T)
    (hxy : 1 ≤ (l+L x) + (r+P y)) :
    (x,y) ∈ convexHull ℝ {z | z.1 ∈ S ∧ z.2 ∈ T ∧ 1 ≤ (l+L z.1) + (r+P z.2)} := by
  have huL := (shifted_bool_on_convexHull P r hT hy).2
  have huP := (shifted_bool_on_convexHull L l hS hx).2
  apply convexHull_mono _ (shifted_product_binary_cut_mem L P l r hS hT hx hy
    (u:=(l+L x)+(r+P y)-1) (by linarith) (by linarith) (by linarith) (by linarith))
  rintro z ⟨hz,hz',hn⟩
  refine ⟨hz,hz',?_⟩
  rcases hS _ hz with h | h <;> rcases hT _ hz' with h' | h'
  · exact False.elim (hn (by simp [h,h',binaryTable]; ring))
  · simp [h,h']
  · simp [h,h']
  · simp [h,h']

theorem shifted_product_binary_cut_eq {S : Set V} {T : Set W} (L : V →ₗ[ℝ] ℝ) (P : W →ₗ[ℝ] ℝ) (l r : ℝ) (hS : ∀ x ∈ S, (l+L x) = 0 ∨ (l+L x) = 1)
    (hT : ∀ y ∈ T, (r+P y) = 0 ∨ (r+P y) = 1)
    {x : V} {y : W} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T)
    (hxy : (l+L x) + (r+P y) = 1) :
    (x,y) ∈ convexHull ℝ {z | z.1 ∈ S ∧ z.2 ∈ T ∧ (l+L z.1) + (r+P z.2) = 1} := by
  apply convexHull_mono _ (shifted_product_binary_cut_mem L P l r hS hT hx hy
    (u:=0) le_rfl (shifted_bool_on_convexHull L l hS hx).1
    (shifted_bool_on_convexHull P r hT hy).1 (by simp [hxy]))
  rintro z ⟨hz,hz',hn⟩
  refine ⟨hz,hz',?_⟩
  rcases hS _ hz with h | h <;> rcases hT _ hz' with h' | h'
  · exact False.elim (hn (by simp [h,h',binaryTable]; linarith))
  · simp [h,h']
  · simp [h,h']
  · exact False.elim (hn (by simp [h,h',binaryTable]))

#print axioms shifted_product_binary_cut_le
#print axioms shifted_product_binary_cut_ge
#print axioms shifted_product_binary_cut_eq
end KiwiLean.Speyer.Structure
