import KiwiLean.Wave3_7LocalPlacement
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Pi

/-! A lattice host with any prescribed finite number of smooth corners.
The planar factor has a lower chain of consecutive triangular-number
vertices. The remaining factors are lattice intervals. -/

namespace KiwiLean.Wave3_7
open Set
noncomputable section

/-- Two planar coordinates and one further coordinate per interval factor. -/
abbrev HostAxis (d : ℕ) := Fin 2 ⊕ Fin d

private def planarPoint {K : Type*} (x y : K) : Fin 2 → K :=
  fun i => if i = 0 then x else y

@[simp] private theorem planar_zero {K : Type*} (x y : K) : planarPoint x y 0 = x := rfl
@[simp] private theorem planar_one {K : Type*} (x y : K) : planarPoint x y 1 = y := rfl

private theorem planar_ext {K : Type*} {x y : Fin 2 → K}
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- The triangular numbers, stored as integers for the lattice chart. -/
def chainHeight : ℕ → ℤ
  | 0 => 0
  | j+1 => chainHeight j + j

private theorem chainHeight_twice (j : ℕ) : 2*chainHeight j = j*((j:ℤ)-1) := by
  induction j with
  | zero => norm_num [chainHeight]
  | succ j ih =>
    rw [chainHeight,Nat.cast_succ]
    linear_combination ih

private def inwardCoordinates (K : Type*) [CommRing K] (d j : ℕ) :
    (HostAxis d → K) →ₗ[K] (HostAxis d → K) where
  toFun x := Sum.elim (planarPoint (x (.inl 1)-(j:K)*x (.inl 0))
    (x (.inl 1)-((j:K)-1)*x (.inl 0))) (x ∘ Sum.inr)
  map_add' x y := by
    funext a
    cases a with
    | inl i => fin_cases i <;> simp <;> ring
    | inr i => rfl
  map_smul' c x := by
    funext a
    cases a with
    | inl i => fin_cases i <;> simp <;> ring
    | inr i => rfl

private def fromInwardCoordinates (K : Type*) [CommRing K] (d j : ℕ) :
    (HostAxis d → K) →ₗ[K] (HostAxis d → K) where
  toFun x := Sum.elim (planarPoint (x (.inl 1)-x (.inl 0))
    ((j:K)*x (.inl 1)-((j:K)-1)*x (.inl 0))) (x ∘ Sum.inr)
  map_add' x y := by
    funext a
    cases a with
    | inl i => fin_cases i <;> simp <;> ring
    | inr i => rfl
  map_smul' c x := by
    funext a
    cases a with
    | inl i => fin_cases i <;> simp <;> ring
    | inr i => rfl

private def chartEquiv (K : Type*) [CommRing K] (d j : ℕ) :
    (HostAxis d → K) ≃ₗ[K] (HostAxis d → K) :=
  LinearEquiv.ofLinearMap (inwardCoordinates K d j) (fromInwardCoordinates K d j)
    (by ext x a; cases a with
        | inl i => fin_cases i <;> simp [inwardCoordinates,fromInwardCoordinates] <;> ring
        | inr i => rfl)
    (by ext x a; cases a with
        | inl i => fin_cases i <;> simp [inwardCoordinates,fromInwardCoordinates] <;> ring
        | inr i => rfl)

/-- The two incoming ray directions at vertex j form a unimodular basis.
This is the chart from ambient displacements to orthant coordinates. -/
def lowerChainChart (d j : ℕ) : LatticeLinearEquiv (HostAxis d) where
  integer := chartEquiv ℤ d j
  rational := chartEquiv ℚ d j
  real := chartEquiv ℝ d j
  int_cast z := by
    funext a
    cases a with
    | inl i =>
      fin_cases i <;> simp [chartEquiv,inwardCoordinates,castPoint]
    | inr i => rfl
  rat_cast z := by
    funext a
    cases a with
    | inl i =>
      fin_cases i <;> simp [chartEquiv,inwardCoordinates,rationalPoint]
    | inr i => rfl

/-- Lattice vertex j in the T-dilate, with every interval coordinate zero. -/
def lowerChainApex (d T j : ℕ) : HostAxis d → ℤ :=
  Sum.elim (planarPoint ((T:ℤ)*j) ((T:ℤ)*chainHeight j)) 0

private def scaledVertex (T j : ℕ) : Fin 2 → ℝ :=
  planarPoint ((T:ℝ)*j) ((T:ℝ)*(chainHeight j:ℝ))

/-- The convex hull of lower-chain vertices and a box of side length T. -/
def lowerChainHost (d N T : ℕ) : Set (HostAxis d → ℝ) :=
  {x | (fun i => x (.inl i)) ∈
      convexHull ℝ (range fun q : Fin (N+3) => scaledVertex T q) ∧
    ∀ i : Fin d, x (.inr i) ∈ Icc 0 (T:ℝ)}

private def boxEnds (T : ℕ) (b : Bool) : ℝ := if b then T else 0

private theorem box_is_hull (d T : ℕ) :
    convexHull ℝ (range fun b : Fin d → Bool => fun i => boxEnds T (b i)) =
      univ.pi (fun _ : Fin d => Icc 0 (T:ℝ)) := by
  have he : (range fun b : Fin d → Bool => fun i => boxEnds T (b i)) =
      univ.pi (fun _ => ({0,(T:ℝ)} : Set ℝ)) := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      intro i _
      cases h : b i <;> simp [boxEnds,h]
    · intro hx
      refine ⟨fun i => decide (x i = (T:ℝ)),?_⟩
      funext i
      have hi := hx i (mem_univ i)
      rcases (show x i = 0 ∨ x i = (T:ℝ) from by simpa using hi) with h | h
      · by_cases hz : x i = (T:ℝ)
        · simp [boxEnds,hz]
        · simp [boxEnds,hz]
          exact h.symm
      · simp [boxEnds,h]
  rw [he,convexHull_pi]
  congr 1
  funext i
  rw [convexHull_pair,segment_eq_Icc (Nat.cast_nonneg T)]

/-- The dilated host is an integral polytope, with explicit vertex list. -/
theorem lowerChainHost_integral (d N T : ℕ) :
    IsIntegralPolytope (lowerChainHost d N T) := by
  classical
  let V (i : Fin (N+3) × (Fin d → Bool)) : HostAxis d → ℤ :=
    Sum.elim (planarPoint ((T:ℤ)*i.1.val) ((T:ℤ)*chainHeight i.1))
      (fun j => if i.2 j then T else 0)
  refine ⟨Finset.univ.image V,?_⟩
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin d) ℝ ℝ
  let A := range fun q : Fin (N+3) => scaledVertex T q
  let B := range fun b : Fin d → Bool => fun i => boxEnds T (b i)
  have he : castPoint '' (↑(Finset.univ.image V) : Set (HostAxis d → ℤ)) = e.symm '' (A ×ˢ B) := by
    have vertex (i : Fin (N+3) × (Fin d → Bool)) :
        castPoint (V i) = e.symm (scaledVertex T i.1,fun j => boxEnds T (i.2 j)) := by
      funext j
      cases j with
      | inl j =>
        fin_cases j <;> simp [V,e,castPoint,scaledVertex]
      | inr j => cases h : i.2 j <;> simp [V,boxEnds,h,e,castPoint]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨_,⟨⟨i.1,rfl⟩,⟨i.2,rfl⟩⟩,(vertex i).symm⟩
    · rintro ⟨⟨x,y⟩,⟨⟨i,rfl⟩,⟨b,rfl⟩⟩,rfl⟩
      exact ⟨V (i,b),Finset.mem_image_of_mem V (Finset.mem_univ _),vertex _⟩
  rw [he]
  change _ = convexHull ℝ (⇑e.symm.toLinearMap '' (A ×ˢ B))
  rw [← e.symm.toLinearMap.image_convexHull,convexHull_prod,box_is_hull]
  ext x
  constructor
  · intro hx
    refine ⟨e x,?_ ,e.symm_apply_apply x⟩
    exact ⟨hx.1,fun i _ => hx.2 i⟩
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    exact ⟨hu,fun i => hv i (mem_univ _)⟩

/-- Convexity of the host follows from its finite integral vertex hull. -/
theorem lowerChainHost_convex (d N T : ℕ) : Convex ℝ (lowerChainHost d N T) := by
  obtain ⟨V,hV⟩ := lowerChainHost_integral d N T
  rw [hV]
  exact convex_convexHull _ _

/-- The affine placement of local orthant coordinates at the dilated corner. -/
def lowerChainPlace (d T j : ℕ) :
    (HostAxis d → ℝ) ≃ᵃ[ℝ] (HostAxis d → ℝ) :=
  (lowerChainChart d j).place (lowerChainApex d T j)

private theorem lowerChainPlace_left (d T j : ℕ) (x : HostAxis d → ℝ) :
    lowerChainPlace d T j x (.inl 0) = (T:ℝ)*j+x (.inl 1)-x (.inl 0) := by
  simp [lowerChainPlace,LatticeLinearEquiv.place_apply,lowerChainApex,lowerChainChart,castPoint,
    chartEquiv,fromInwardCoordinates]
  ring

private theorem lowerChainPlace_right (d T j : ℕ) (x : HostAxis d → ℝ) :
    lowerChainPlace d T j x (.inl 1) =
      (T:ℝ)*(chainHeight j:ℝ)+(j:ℝ)*x (.inl 1)-((j:ℝ)-1)*x (.inl 0) := by
  simp [lowerChainPlace,LatticeLinearEquiv.place_apply,lowerChainApex,lowerChainChart,castPoint,
    chartEquiv,fromInwardCoordinates]
  ring

private theorem lowerChainPlace_interval (d T j : ℕ) (x : HostAxis d → ℝ) (i : Fin d) :
    lowerChainPlace d T j x (.inr i) = x (.inr i) := by
  simp [lowerChainPlace,LatticeLinearEquiv.place_apply,lowerChainApex,lowerChainChart,castPoint,
    chartEquiv,fromInwardCoordinates]

private theorem lowerChainPlace_inv_left (d T j : ℕ) (x : HostAxis d → ℝ) :
    (lowerChainPlace d T j).symm x (.inl 0) = x (.inl 1)-(j:ℝ)*x (.inl 0) -
      (T:ℝ)*((chainHeight j:ℝ)-(j:ℝ)*j) := by
  simp [lowerChainPlace,LatticeLinearEquiv.place_symm_apply,lowerChainApex,lowerChainChart,castPoint,
    chartEquiv,inwardCoordinates]
  ring

private theorem lowerChainPlace_inv_right (d T j : ℕ) (x : HostAxis d → ℝ) :
    (lowerChainPlace d T j).symm x (.inl 1) = x (.inl 1)-((j:ℝ)-1)*x (.inl 0) -
      (T:ℝ)*((chainHeight j:ℝ)-((j:ℝ)-1)*j) := by
  simp [lowerChainPlace,LatticeLinearEquiv.place_symm_apply,lowerChainApex,lowerChainChart,castPoint,
    chartEquiv,inwardCoordinates]
  ring

private theorem lowerChainPlace_inv_interval (d T j : ℕ) (x : HostAxis d → ℝ) (i : Fin d) :
    (lowerChainPlace d T j).symm x (.inr i) = x (.inr i) := by
  simp [lowerChainPlace,LatticeLinearEquiv.place_symm_apply,lowerChainApex,lowerChainChart,castPoint,
    chartEquiv,inwardCoordinates]

private theorem consecutive_product_nonneg (z : ℤ) : 0 ≤ z*(z-1) := by
  by_cases h : z ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem chord_bound (j q : ℕ) (e : ℤ) (he : e=0 ∨ e=1) :
    chainHeight j - ((j:ℤ)-e)*j ≤ chainHeight q - ((j:ℤ)-e)*q := by
  have hhq := chainHeight_twice q
  have hhj := chainHeight_twice j
  rcases he with rfl | rfl
  · have h := consecutive_product_nonneg ((q:ℤ)-j)
    have h' : (q:ℤ)*q-(q:ℤ)-((j:ℤ)*j-(j:ℤ))-2*(j:ℤ)*q+2*(j:ℤ)*j =
        ((q:ℤ)-j)*(((q:ℤ)-j)-1) := by ring
    rw [← h'] at h
    linarith only [h,hhq,hhj]
  · have h := consecutive_product_nonneg ((j:ℤ)-q)
    have h' : (q:ℤ)*q-(q:ℤ)-((j:ℤ)*j-(j:ℤ))-2*((j:ℤ)-1)*q+2*((j:ℤ)-1)*j =
        ((j:ℤ)-q)*(((j:ℤ)-q)-1) := by ring
    rw [← h'] at h
    linarith only [h,hhq,hhj]

private theorem planar_host_above_chord (N T j : ℕ) (e : ℤ) (he : e=0 ∨ e=1)
    {y : Fin 2 → ℝ} (hy : y ∈ convexHull ℝ (range fun q : Fin (N+3) => scaledVertex T q)) :
    (T:ℝ)*((chainHeight j:ℝ)-((j:ℝ)-(e:ℝ))*j) ≤
      y 1-((j:ℝ)-(e:ℝ))*y 0 := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1-((j:ℝ)-(e:ℝ)) • LinearMap.proj 0
  have hconv : Convex ℝ {y | (T:ℝ)*((chainHeight j:ℝ)-((j:ℝ)-(e:ℝ))*j) ≤ f y} :=
    convex_halfSpace_ge f.isLinear _
  apply convexHull_min _ hconv hy
  rintro y ⟨q,rfl⟩
  have h : (chainHeight j:ℝ)-((j:ℝ)-(e:ℝ))*j ≤
       (chainHeight q:ℝ)-((j:ℝ)-(e:ℝ))*q := by
    exact_mod_cast chord_bound j q e he
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) T)
  change _ ≤ f (scaledVertex T q)
  simp [f,scaledVertex]
  linarith only [hm]

/-- Every dilated host lies in the translated orthant of each lower-chain
vertex. The two planar chart inequalities hold on every lattice vertex. -/
theorem lowerChainHost_in_orthant (d N T j : ℕ) :
    lowerChainHost d N T ⊆ lowerChainPlace d T j '' closedOrthant (HostAxis d) := by
  intro x hx
  refine ⟨(lowerChainPlace d T j).symm x,?_,AffineEquiv.apply_symm_apply _ _⟩
  intro a
  cases a with
  | inl i =>
    have hl := planar_host_above_chord N T j 0 (Or.inl rfl) hx.1
    have hr := planar_host_above_chord N T j 1 (Or.inr rfl) hx.1
    fin_cases i
    · change 0 ≤ (lowerChainPlace d T j).symm x (.inl 0)
      rw [lowerChainPlace_inv_left]
      push_cast at hl
      linarith only [hl]
    · change 0 ≤ (lowerChainPlace d T j).symm x (.inl 1)
      rw [lowerChainPlace_inv_right]
      push_cast at hr
      linarith only [hr]
  | inr i => rw [lowerChainPlace_inv_interval]; exact (hx.2 i).1

/-- The lower-chain box starts at the lattice origin. -/
theorem lowerChainHost_zero (d N T : ℕ) : (0 : HostAxis d → ℝ) ∈ lowerChainHost d N T := by
  refine ⟨?_,fun i ↦ ⟨le_rfl,by positivity⟩⟩
  apply subset_convexHull ℝ _
  refine ⟨(0 : Fin (N+3)),?_⟩
  funext i
  fin_cases i <;> simp [scaledVertex,chainHeight]

/-- Every point of the original host has nonnegative horizontal coordinate
and height at most a simple integral bound. -/
theorem lowerChainHost_xy_bounds (d N T : ℕ) {x : HostAxis d → ℝ} (hx : x ∈ lowerChainHost d N T) :
    0 ≤ x (.inl 0) ∧ x (.inl 1) ≤ (T:ℝ)*(N+3)^2 := by
  constructor
  · let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    have hh : convexHull ℝ (range fun q : Fin (N+3) => scaledVertex T q) ⊆
        {x : Fin 2 → ℝ | 0 ≤ f x} := by
      apply convexHull_min _ (convex_halfSpace_ge f.isLinear _)
      rintro _ ⟨q,rfl⟩
      change 0 ≤ (T:ℝ)*q.val
      positivity
    exact hh hx.1
  · let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    have hh : convexHull ℝ (range fun q : Fin (N+3) => scaledVertex T q) ⊆
        {x : Fin 2 → ℝ | f x ≤ (T:ℝ)*(N+3)^2} := by
      apply convexHull_min _ (convex_halfSpace_le f.isLinear _)
      rintro _ ⟨q,rfl⟩
      change (T:ℝ)*(chainHeight q:ℝ) ≤ _
      have hq : (q.val:ℝ) ≤ (N:ℝ)+3 := by exact_mod_cast q.isLt.le
      have hh : 2*(chainHeight q:ℝ) = (q.val:ℝ)*((q.val:ℝ)-1) := by
        exact_mod_cast chainHeight_twice q.val
      have hsq : (q.val:ℝ)^2 ≤ ((N:ℝ)+3)^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq _
      exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) q.val]) (by positivity)
    exact hh hx.1

/-- An upper-left displacement from the origin, with nonnegative interval
coordinates, belongs to every positively indexed lower corner chart. -/
theorem lowerChain_upper_left_in_orthant (d N T j : ℕ) (hj : 0 < j) {x : HostAxis d → ℝ}
    (hx : x (.inl 0) ≤ 0) (hy : 0 ≤ x (.inl 1)) (hrest : ∀ i, 0 ≤ x (.inr i)) :
    x ∈ lowerChainPlace d T j '' closedOrthant (HostAxis d) := by
  have hzero := lowerChainHost_in_orthant d N T j (lowerChainHost_zero d N T)
  obtain ⟨z,hz,hz0⟩ := hzero
  have he : z = (lowerChainPlace d T j).symm (0 : HostAxis d → ℝ) := by
    rw [← hz0,AffineEquiv.symm_apply_apply]
  rw [he] at hz
  refine ⟨(lowerChainPlace d T j).symm x,?_,AffineEquiv.apply_symm_apply _ _⟩
  intro i
  rcases i with i | i
  · fin_cases i
    · change 0 ≤ (lowerChainPlace d T j).symm x (.inl 0)
      have h := hz (.inl 0)
      rw [lowerChainPlace_inv_left] at h ⊢
      have hm := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) hx
      simp only [Pi.zero_apply,mul_zero,sub_zero] at h
      linarith
    · change 0 ≤ (lowerChainPlace d T j).symm x (.inl 1)
      have h := hz (.inl 1)
      rw [lowerChainPlace_inv_right] at h ⊢
      have hj' : 0 ≤ (j:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hj)
      have hm := mul_nonpos_of_nonneg_of_nonpos hj' hx
      simp only [Pi.zero_apply,mul_zero,sub_zero] at h
      linarith
  · rw [lowerChainPlace_inv_interval]
    exact hrest i

private theorem scaledVertex_prev (T j : ℕ) (hj : 0<j) :
    (scaledVertex T (j-1)) 0 = (T:ℝ)*j-T ∧
    (scaledVertex T (j-1)) 1 = (T:ℝ)*(chainHeight j:ℝ)-(T:ℝ)*((j:ℝ)-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp [scaledVertex,chainHeight]
  constructor <;> ring

private theorem scaledVertex_next (T j : ℕ) :
    (scaledVertex T (j+1)) 0 = (T:ℝ)*j+T ∧
    (scaledVertex T (j+1)) 1 = (T:ℝ)*(chainHeight j:ℝ)+(T:ℝ)*j := by
  simp [scaledVertex,chainHeight]
  constructor <;> ring

/-- At each internal chain vertex, the two adjacent lattice vertices and
the vertex itself fill the local triangle with coordinate sum at most T. -/
theorem lowerChainHost_local_triangle (d N T j : ℕ) (hj : 0<j) (hjN : j+1 < N+3)
    (hT : 0<T) {x : HostAxis d → ℝ} (hx : x ∈ closedOrthant (HostAxis d))
    (hxy : x (.inl 0)+x (.inl 1) ≤ T) (hbox : ∀ i : Fin d, x (.inr i) ≤ T) :
    lowerChainPlace d T j x ∈ lowerChainHost d N T := by
  have hTR : (0:ℝ)<T := Nat.cast_pos.mpr hT
  let l := x (.inl 0)
  let r := x (.inl 1)
  let w : Fin 3 → ℝ := ![l/(T:ℝ),1-l/(T:ℝ)-r/(T:ℝ),r/(T:ℝ)]
  let v : Fin 3 → Fin 2 → ℝ := ![scaledVertex T (j-1),scaledVertex T j,scaledVertex T (j+1)]
  refine ⟨?_,fun i => ?_⟩
  · refine mem_convexHull_of_exists_fintype w v ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact div_nonneg (hx (.inl 0)) hTR.le
      · have hb := div_le_div_of_nonneg_right hxy hTR.le
        change 0 ≤ 1-l/(T:ℝ)-r/(T:ℝ)
        rw [add_div,div_self hTR.ne'] at hb
        linarith only [hb]
      · exact div_nonneg (hx (.inl 1)) hTR.le
    · rw [Fin.sum_univ_three]
      change l/(T:ℝ)+(1-l/(T:ℝ)-r/(T:ℝ))+r/(T:ℝ) = 1
      ring
    · intro i
      fin_cases i
      · exact ⟨⟨j-1,by omega⟩,rfl⟩
      · exact ⟨⟨j,by omega⟩,rfl⟩
      · exact ⟨⟨j+1,hjN⟩,rfl⟩
    · have hprev := scaledVertex_prev T j hj
      have hnext := scaledVertex_next T j
      apply planar_ext
      · rw [Fin.sum_univ_three,lowerChainPlace_left]
        change l/(T:ℝ)*(scaledVertex T (j-1)) 0 +
          (1-l/(T:ℝ)-r/(T:ℝ))*(scaledVertex T j) 0 +
          r/(T:ℝ)*(scaledVertex T (j+1)) 0 = (T:ℝ)*j+r-l
        rw [hprev.1,hnext.1]
        simp only [scaledVertex,planar_zero]
        field_simp
        ring
      · rw [Fin.sum_univ_three,lowerChainPlace_right]
        change l/(T:ℝ)*(scaledVertex T (j-1)) 1 +
          (1-l/(T:ℝ)-r/(T:ℝ))*(scaledVertex T j) 1 +
          r/(T:ℝ)*(scaledVertex T (j+1)) 1 =
          (T:ℝ)*(chainHeight j:ℝ)+(j:ℝ)*r-((j:ℝ)-1)*l
        rw [hprev.2,hnext.2]
        simp only [scaledVertex,planar_one]
        field_simp
        ring
  · rw [lowerChainPlace_interval]
    exact ⟨hx (.inr i),hbox i⟩

/-- The nonnegative coordinate box of size B in a local orthant. -/
def lowerChainBox (d B : ℕ) : Set (HostAxis d → ℝ) :=
  {x | ∀ a, 0 ≤ x a ∧ x a ≤ (B:ℝ)}

/-- The corresponding closed neighborhood in global coordinates. -/
def lowerChainNeighborhood (d T B j : ℕ) : Set (HostAxis d → ℝ) :=
  lowerChainPlace d T j '' lowerChainBox d B

/-- At each of N designated sites, the whole local B-box is inside the
host after dilation by at least 2B. -/
theorem lowerChain_neighborhood_subset (d N T B : ℕ) (s : Fin N)
    (hT : 0<T) (hTB : 2*B ≤ T) :
    lowerChainNeighborhood d T B (s.val+1) ⊆ lowerChainHost d N T := by
  rintro _ ⟨x,hx,rfl⟩
  have hBs : (2:ℝ)*B ≤ T := by exact_mod_cast hTB
  refine lowerChainHost_local_triangle d N T (s.val+1) (by omega) (by omega)
    hT (fun a => (hx a).1) ?_ (fun a => (hx (.inr a)).2.trans (by linarith))
  linarith [(hx (.inl 0)).2,(hx (.inl 1)).2]

private theorem lowerChain_neighborhood_left_bounds (d T B j : ℕ)
    {x : HostAxis d → ℝ} (hx : x ∈ lowerChainNeighborhood d T B j) :
    (T:ℝ)*j-B ≤ x (.inl 0) ∧ x (.inl 0) ≤ (T:ℝ)*j+B := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [lowerChainPlace_left]
  constructor <;> linarith [(hy (.inl 0)).1,(hy (.inl 0)).2,(hy (.inl 1)).1,(hy (.inl 1)).2]

/-- At a common dilation strictly greater than 2B the closed B-boxes are
disjoint. The first coordinate already separates any two distinct sites. -/
theorem lowerChain_neighborhood_disjoint (d T B j k : ℕ)
    (hTB : 2*B<T) (hjk : j ≠ k) :
    Disjoint (lowerChainNeighborhood d T B j) (lowerChainNeighborhood d T B k) := by
  have main (a b : ℕ) (hab : a<b) :
      Disjoint (lowerChainNeighborhood d T B a) (lowerChainNeighborhood d T B b) := by
    refine Set.disjoint_left.mpr fun x ha hb => ?_
    have hAB : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast hab
    have hg := mul_le_mul_of_nonneg_left hAB (Nat.cast_nonneg (α := ℝ) T)
    have h1 := (lowerChain_neighborhood_left_bounds d T B a ha).2
    have h2 := (lowerChain_neighborhood_left_bounds d T B b hb).1
    have hTB' : (2:ℝ)*B < T := by exact_mod_cast hTB
    linarith only [hg,h1,h2,hTB']
  rcases Nat.lt_or_gt_of_ne hjk with h | h
  · exact main _ _ h
  · exact (main _ _ h).symm

/-- An open subset near the endpoint is retained by every graft and cut
confined to the designated B-boxes. This preserves full dimension. -/
theorem lowerChain_protected_open (d N T B : ℕ) (hTB : 2*B<T) :
    ∃ G : Set (HostAxis d → ℝ), IsOpen G ∧ G.Nonempty ∧ G ⊆ lowerChainHost d N T ∧
      ∀ s : Fin N, Disjoint G (lowerChainNeighborhood d T B (s.val+1)) := by
  have hT : 0<T := by omega
  have hTR : (0:ℝ)<T := Nat.cast_pos.mpr hT
  let G : Set (HostAxis d → ℝ) := {x |
    (0:ℝ)<x (.inl 1) ∧ (2:ℝ)*x (.inl 1)<x (.inl 0) ∧ x (.inl 0)<(T:ℝ)/2 ∧
      ∀ i : Fin d, (0:ℝ)<x (.inr i) ∧ x (.inr i)<T}
  refine ⟨G,?_,?_,?_,?_⟩
  · have he : G =
       {x | (0:ℝ)<x (.inl 1)} ∩
        ({x | (2:ℝ)*x (.inl 1)<x (.inl 0)} ∩
         ({x | x (.inl 0)<(T:ℝ)/2} ∩
           ⋂ i : Fin d, {x | (0:ℝ)<x (.inr i)} ∩ {x | x (.inr i)<(T:ℝ)})) := by
        ext x
        simp [G]
    rw [he]
    have h₀ : Continuous (fun x : HostAxis d → ℝ => x (.inl 0)) := continuous_apply _
    have h₁ : Continuous (fun x : HostAxis d → ℝ => x (.inl 1)) := continuous_apply _
    have h₂ : Continuous (fun x : HostAxis d → ℝ => (2:ℝ)*x (.inl 1)) := continuous_const.mul h₁
    exact (isOpen_lt continuous_const h₁).inter ((isOpen_lt h₂ h₀).inter
      ((isOpen_lt h₀ continuous_const).inter
      (isOpen_iInter_of_finite fun i : Fin d =>
        (isOpen_lt continuous_const (continuous_apply (Sum.inr i))).inter
          (isOpen_lt (continuous_apply (Sum.inr i)) continuous_const))))
  · refine ⟨Sum.elim (planarPoint ((T:ℝ)/4) ((T:ℝ)/16)) (fun _ => (T:ℝ)/4),?_⟩
    change 0<(T:ℝ)/16 ∧ 2*((T:ℝ)/16)<(T:ℝ)/4 ∧ (T:ℝ)/4<(T:ℝ)/2 ∧
      ∀ i : Fin d, 0<(T:ℝ)/4 ∧ (T:ℝ)/4<T
    exact ⟨by linarith,by linarith,by linarith,fun _ => ⟨by linarith,by linarith⟩⟩
  · intro x hx
    let y := (lowerChainPlace d T 1).symm x
    have hx' : lowerChainPlace d T 1 y = x := AffineEquiv.apply_symm_apply _ _
    rw [← hx']
    have hy₀ : y (.inl 0) = x (.inl 1)-x (.inl 0)+(T:ℝ) := by
      dsimp only [y]
      rw [lowerChainPlace_inv_left]
      simp [chainHeight]
    have hy₁ : y (.inl 1) = x (.inl 1) := by
      dsimp only [y]
      rw [lowerChainPlace_inv_right]
      simp [chainHeight]
    change 0<x (.inl 1) ∧ 2*x (.inl 1)<x (.inl 0) ∧ x (.inl 0)<(T:ℝ)/2 ∧
      ∀ i : Fin d, 0<x (.inr i) ∧ x (.inr i)<T at hx
    refine lowerChainHost_local_triangle d N T 1 (by decide) (by omega) hT ?_ ?_ ?_
    · intro a
      cases a with
      | inl a =>
        fin_cases a
        · change 0 ≤ y (.inl 0)
          rw [hy₀]
          linarith only [hx.1,hx.2.2.1,hTR]
        · change 0 ≤ y (.inl 1)
          rw [hy₁]
          exact hx.1.le
      | inr i =>
        change 0 ≤ (lowerChainPlace d T 1).symm x (.inr i)
        rw [lowerChainPlace_inv_interval]
        exact ((hx.2.2.2) i).1.le
    · rw [hy₀,hy₁]
      linarith only [hx.2.1]
    · intro i
      change (lowerChainPlace d T 1).symm x (.inr i) ≤ (T:ℝ)
      rw [lowerChainPlace_inv_interval]
      exact ((hx.2.2.2) i).2.le
  · intro s
    refine Set.disjoint_left.mpr fun x hx hn => ?_
    have h1 := (lowerChain_neighborhood_left_bounds d T B (s.val+1) hn).1
    have h2 : (T:ℝ)*1 ≤ (T:ℝ)*(s.val+1 : ℕ) := by
      apply mul_le_mul_of_nonneg_left _ hTR.le
      exact_mod_cast (show 1 ≤ s.val+1 by omega)
    have h3 : x (.inl 0)<(T:ℝ)/2 := hx.2.2.1
    have h4 : (2:ℝ)*B < T := by exact_mod_cast hTB
    push_cast at h1 h2
    linarith only [h1,h2,h3,h4]

#print axioms lowerChainHost_in_orthant
#print axioms lowerChain_neighborhood_subset
#print axioms lowerChain_neighborhood_disjoint
#print axioms lowerChain_protected_open

#print axioms lowerChainHost_integral
end
end KiwiLean.Wave3_7
