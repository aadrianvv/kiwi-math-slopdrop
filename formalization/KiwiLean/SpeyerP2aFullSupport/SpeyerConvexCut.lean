module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLayerCoupling
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]

theorem convexHull_mem_of_supported_mix {A : Type*} [Fintype A] {S : Set V}
    (p : A → ℝ) (v : A → V) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hS : ∀ a, p a ≠ 0 → v a ∈ S) :
    (∑ a, p a • v a) ∈ convexHull ℝ S := by
  let s := Finset.univ.filter (fun a => p a ≠ 0)
  have hsub : s ⊆ Finset.univ := Finset.filter_subset _ _
  have h₀ (a) (ha : a ∉ s) : p a = 0 := by
    by_contra! h
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hsum : ∑ a ∈ s, p a = ∑ a, p a :=
    Finset.sum_subset hsub (fun a _ h => h₀ a h)
  have hsv : ∑ a ∈ s, p a • v a = ∑ a, p a • v a :=
    Finset.sum_subset hsub (fun a _ h => by rw [h₀ a h,zero_smul])
  rw [← hsv,← Finset.centerMass_eq_of_sum_1 _ _ (hsum.trans hp1)]
  exact s.centerMass_mem_convexHull (fun a _ => hp a) (by rw [hsum,hp1]; exact zero_lt_one)
    (fun a ha => hS a (Finset.mem_filter.mp ha).2)

theorem eval_mix_mass {A : Type*} [Fintype A] (p : A → ℝ) (v : A → V)
    (L : V →ₗ[ℝ] ℝ) (f : A → Bool)
    (h : ∀ a, L (v a) = if f a = true then 1 else 0) :
    L (∑ a, p a • v a) = layerMass p f true := by
  rw [map_sum]
  simp only [map_smul, smul_eq_mul,h,mul_ite,mul_one,mul_zero,← Finset.sum_filter,layerMass]

theorem product_mix_from_marginals {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (v : A → V) (w : B → W) (c : A → B → ℝ)
    (hr : ∀ a, ∑ b, c a b = p a) (hc : ∀ b, ∑ a, c a b = q b) :
    (∑ ab : A×B, c ab.1 ab.2 • (v ab.1,w ab.2)) =
      (∑ a, p a • v a,∑ b, q b • w b) := by
  apply Prod.ext
  · change (LinearMap.fst ℝ V W) _ = _
    rw [map_sum]
    simp only [map_smul,LinearMap.fst_apply]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_smul,hr]
  · change (LinearMap.snd ℝ V W) _ = _
    rw [map_sum]
    simp only [map_smul,LinearMap.snd_apply]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [← Finset.sum_smul,hc]

theorem product_binary_cut_mem {S : Set V} {T : Set W} (L : V →ₗ[ℝ] ℝ)
    (P : W →ₗ[ℝ] ℝ) (hS : ∀ x ∈ S, L x = 0 ∨ L x = 1)
    (hT : ∀ y ∈ T, P y = 0 ∨ P y = 1)
    {x : V} {y : W} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T)
    {u : ℝ} (hu : 0 ≤ u) (huL : u ≤ L x) (huP : u ≤ P y)
    (huC : L x + P y ≤ 1 + u) :
    (x,y) ∈ convexHull ℝ {z | z.1 ∈ S ∧ z.2 ∈ T ∧
      binaryTable (L x) (P y) u (decide (L z.1 = 1)) (decide (P z.2 = 1)) ≠ 0} := by
  obtain ⟨A,_,p,v,hp,hp1,hv,hx'⟩ := mem_convexHull_iff_exists_fintype.mp hx
  obtain ⟨B,_,q,w,hq,hq1,hw,hy'⟩ := mem_convexHull_iff_exists_fintype.mp hy
  let f (a : A) : Bool := decide (L (v a) = 1)
  let g (b : B) : Bool := decide (P (w b) = 1)
  have hL : L x = layerMass p f true := by
    rw [← hx']
    apply eval_mix_mass
    intro a
    rcases hS _ (hv a) with h | h <;> simp [f,h]
  have hP : P y = layerMass q g true := by
    rw [← hy']
    apply eval_mix_mass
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

#print axioms product_binary_cut_mem

theorem bool_valued_on_convexHull {S : Set V} (L : V →ₗ[ℝ] ℝ)
    (hS : ∀ x ∈ S, L x = 0 ∨ L x = 1) {x : V} (hx : x ∈ convexHull ℝ S) :
    0 ≤ L x ∧ L x ≤ 1 := by
  obtain ⟨A,_,p,v,hp,hp1,hv,hx'⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have he (a) : 0 ≤ L (v a) ∧ L (v a) ≤ 1 := by
    rcases hS _ (hv a) with h | h <;> simp [h]
  rw [← hx',map_sum]
  simp only [map_smul,smul_eq_mul]
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (he a).1
  · rw [← hp1]
    exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hp a) (he a).2

theorem product_binary_cut_le {S : Set V} {T : Set W} (L : V →ₗ[ℝ] ℝ)
    (P : W →ₗ[ℝ] ℝ) (hS : ∀ x ∈ S, L x = 0 ∨ L x = 1)
    (hT : ∀ y ∈ T, P y = 0 ∨ P y = 1)
    {x : V} {y : W} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T)
    (hxy : L x + P y ≤ 1) :
    (x,y) ∈ convexHull ℝ {z | z.1 ∈ S ∧ z.2 ∈ T ∧ L z.1 + P z.2 ≤ 1} := by
  apply convexHull_mono _ (product_binary_cut_mem L P hS hT hx hy
    (u:=0) le_rfl (bool_valued_on_convexHull L hS hx).1
    (bool_valued_on_convexHull P hT hy).1 (by simpa using hxy))
  rintro z ⟨hz,hz',hn⟩
  refine ⟨hz,hz',?_⟩
  rcases hS _ hz with h | h <;> rcases hT _ hz' with h' | h'
  · simp [h,h']
  · simp [h,h']
  · simp [h,h']
  · exact False.elim (hn (by simp [h,h',binaryTable]))

theorem product_binary_cut_ge {S : Set V} {T : Set W} (L : V →ₗ[ℝ] ℝ)
    (P : W →ₗ[ℝ] ℝ) (hS : ∀ x ∈ S, L x = 0 ∨ L x = 1)
    (hT : ∀ y ∈ T, P y = 0 ∨ P y = 1)
    {x : V} {y : W} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T)
    (hxy : 1 ≤ L x + P y) :
    (x,y) ∈ convexHull ℝ {z | z.1 ∈ S ∧ z.2 ∈ T ∧ 1 ≤ L z.1 + P z.2} := by
  have huL := (bool_valued_on_convexHull P hT hy).2
  have huP := (bool_valued_on_convexHull L hS hx).2
  apply convexHull_mono _ (product_binary_cut_mem L P hS hT hx hy
    (u:=L x+P y-1) (by linarith) (by linarith) (by linarith) (by linarith))
  rintro z ⟨hz,hz',hn⟩
  refine ⟨hz,hz',?_⟩
  rcases hS _ hz with h | h <;> rcases hT _ hz' with h' | h'
  · exact False.elim (hn (by simp [h,h',binaryTable]; ring))
  · simp [h,h']
  · simp [h,h']
  · simp [h,h']

theorem product_binary_cut_eq {S : Set V} {T : Set W} (L : V →ₗ[ℝ] ℝ)
    (P : W →ₗ[ℝ] ℝ) (hS : ∀ x ∈ S, L x = 0 ∨ L x = 1)
    (hT : ∀ y ∈ T, P y = 0 ∨ P y = 1)
    {x : V} {y : W} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T)
    (hxy : L x + P y = 1) :
    (x,y) ∈ convexHull ℝ {z | z.1 ∈ S ∧ z.2 ∈ T ∧ L z.1 + P z.2 = 1} := by
  apply convexHull_mono _ (product_binary_cut_mem L P hS hT hx hy
    (u:=0) le_rfl (bool_valued_on_convexHull L hS hx).1
    (bool_valued_on_convexHull P hT hy).1 (by simp [hxy]))
  rintro z ⟨hz,hz',hn⟩
  refine ⟨hz,hz',?_⟩
  rcases hS _ hz with h | h <;> rcases hT _ hz' with h' | h'
  · exact False.elim (hn (by simp [h,h',binaryTable]; linarith))
  · simp [h,h']
  · simp [h,h']
  · exact False.elim (hn (by simp [h,h',binaryTable]))

#print axioms product_binary_cut_le
#print axioms product_binary_cut_ge
#print axioms product_binary_cut_eq
end KiwiLean.Speyer.Structure
