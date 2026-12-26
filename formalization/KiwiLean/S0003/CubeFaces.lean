import KiwiLean.S0003.VertexLaw

/-! Cubical windows and their boundary charges. Thickening each
face by one unit suffices independently of the test radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ}

def rectangle (u v : Coord d) : Set (Coord d) := univ.pi fun i => Ioo (u i) (v i)

def cube (d : ℕ) (L : ℝ) : Set (Coord d) :=
  rectangle (fun _ => 0) (fun _ => L)

abbrev Face (d : ℕ) := Fin d × Bool

def faceLevel (L : ℝ) (j : Face d) : ℝ := if j.2 then L else 0

def slab (L : ℝ) (j : Face d) :=
  rectangle (fun i => if i = j.1 then faceLevel L j - 1 else -1)
    (fun i => if i = j.1 then faceLevel L j + 1 else L+1)

lemma rectangle_open (u v : Coord d) : IsOpen (rectangle u v) :=
  isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

lemma rectangle_convex (u v : Coord d) : Convex ℝ (rectangle u v) :=
  convex_pi fun _ _ => convex_Ioo _ _

lemma rect_sigma {U : Set (Coord d)} (h : IsOpen U) : IsSigmaCompact U := by
  let inst : LocallyCompactSpace U := h.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

lemma rectangle_volume {u v : Coord d} (h : ∀ i, u i ≤ v i) :
    volume.real (rectangle u v) = ∏ i, (v i - u i) := by
  rw [measureReal_def,rectangle,volume_pi_pi,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => Real.volume_real_Ioo_of_le (h i)

lemma cube_volume {L : ℝ} (p : 0 ≤ L) : volume.real (cube d L) = L^d := by
  unfold cube
  rw [rectangle_volume (fun _ => p)]
  simp

lemma slab_volume {L : ℝ} (p : 0 ≤ L) (j : Face d) :
    volume.real (slab L j) = 2 * (L+2)^(d-1) := by
  unfold slab
  rw [rectangle_volume (by intro i;split <;> linarith)]
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j.1)]
  simp only [↓reduceIte]
  have E : faceLevel L j + 1 - (faceLevel L j - 1) = 2 := by ring
  rw [E]
  congr 1
  calc
    _ = ∏ _i ∈ Finset.univ.erase j.1, (L+2) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [ite_eq_right (Finset.mem_erase.mp hi).1]
      ring
    _ = _ := by simp

variable {L : ℝ} {x : Coord d}

lemma mem_cube : x ∈ cube d L ↔ ∀ i, 0 < x i ∧ x i < L := by
  simp [cube,rectangle]

lemma cube_bound (p : 0 ≤ L) (h : x ∈ cube d L) : ‖x‖ ≤ L + 1 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,abs_of_pos ((mem_cube.mp h i).1)]
  exact (mem_cube.mp h i).2.le.trans (le_add_of_nonneg_right one_pos.le)

lemma slab_bound (p : 0 ≤ L) {j : Face d} (h : x ∈ slab L j) : ‖x‖ ≤ L + 1 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have H := h i (mem_univ i)
  rw [Real.norm_eq_abs,abs_le]
  simp only [mem_Ioo,faceLevel] at H
  split_ifs at H <;> constructor <;> linarith

lemma edge_in_slab (b : ∀ i, 0 ≤ x i ∧ x i ≤ L) (e : x ∉ cube d L) :
    ∃ j : Face d, x ∈ slab L j := by
  rw [mem_cube] at e
  push Not at e
  obtain ⟨i,h⟩ := e
  let j : Face d := (i,if x i = 0 then false else true)
  have f : x i = faceLevel L j := by
    by_cases q : x i = 0
    · simp [j,faceLevel,q]
    have K := lt_of_le_of_ne (b i).1 (Ne.symm q)
    simpa [j,faceLevel,q] using (b i).2.antisymm (h K)
  refine ⟨j,fun k _ => ?_⟩
  simp only [mem_Ioo]
  by_cases a : k = j.1
  · rw [ite_eq_left a,ite_eq_left a]
    change k = i at a
    rw [a,f]
    constructor <;> linarith
  rw [ite_eq_right a,ite_eq_right a]
  constructor <;> linarith [(b k).1,(b k).2]

theorem cube_crossing (C : Set (Coord d)) (k : Convex ℝ C)
    (x : Coord d) (cx : x ∈ C) (hx : x ∈ cube d L)
    (y : Coord d) (cy : y ∈ C) (hy : y ∉ cube d L) :
    ∃ j : Face d, (slab L j ∩ C).Nonempty := by
  let U := cube d L
  let V : Set (Coord d) := (Icc (fun _ => 0) (fun _ => L))ᶜ
  have H : ∃ z ∈ C, z ∉ U ∧ z ∉ V := by
    by_contra e
    have d : C ⊆ U ∪ V := by
      intro z hz
      by_cases a : z ∈ U
      · exact Or.inl a
      exact Or.inr (Classical.byContradiction fun b => e ⟨z,hz,a,b⟩)
    have b : y ∈ V := (d cy).resolve_left hy
    obtain ⟨z,_,u,v⟩ := k.isPreconnected U V (rectangle_open _ _)
      isClosed_Icc.isOpen_compl d ⟨x,cx,hx⟩ ⟨y,cy,b⟩
    exact v ⟨fun i => (mem_cube.mp u i).1.le,fun i => (mem_cube.mp u i).2.le⟩
  obtain ⟨z,hz,e,r⟩ := H
  have B := not_not.mp (show ¬ ¬ z ∈ Icc (fun _ => 0) (fun _ => L) from r)
  obtain ⟨j,w⟩ := edge_in_slab (fun i => ⟨B.1 i,B.2 i⟩) e
  exact ⟨j,z,w,hz⟩

end Arrangement
end KiwiLean.S0003
