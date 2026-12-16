import KiwiLean.R398.DiameterEvents

/-! The finite grid test for strict diameter tails. A level k is crossed
precisely when the projection is strictly larger than r k/J. At a grid
boundary the lower cell is used. This convention avoids any assumptions
about atoms in the lattice projection laws. -/

namespace KiwiLean.R398

open Set
open KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def threshold (r : ℝ) (J k : ℕ) : ℝ := r * ((k:ℝ)/(J:ℝ))

theorem threshold_mono {r : ℝ} (hr : 0 ≤ r) (J : ℕ) :
    Monotone (threshold r J) := by
  intro a b hab
  unfold threshold
  gcongr

@[simp] theorem threshold_zero (r : ℝ) (J : ℕ) : threshold r J 0 = 0 := by simp [threshold]

theorem threshold_top {J : ℕ} (hJ : 0 < J) (r : ℝ) : threshold r J J = r := by
  simp [threshold,show (J:ℝ) ≠ 0 by positivity]

def gridCode (n J : ℕ) (r : ℝ) (i : Dir n) (ω : Config) : ℕ :=
  ((Finset.Icc 1 J).filter (fun k => ω ∈ projectHit n i (threshold r J k))).sup id

theorem gridCode_le (n J : ℕ) (r : ℝ) (i : Dir n) (ω : Config) :
    gridCode n J r i ω ≤ J := by
  exact Finset.sup_le fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2

theorem le_gridCode_iff {n J : ℕ} {r : ℝ} (hr : 0 ≤ r) (i : Dir n) (ω : Config)
    {k : ℕ} (hk : 0 < k) (hle : k ≤ J) :
    k ≤ gridCode n J r i ω ↔ ω ∈ projectHit n i (threshold r J k) := by
  constructor
  · intro h
    let s := (Finset.Icc 1 J).filter (fun k => ω ∈ projectHit n i (threshold r J k))
    have hn : s.Nonempty := by
      by_contra hm
      have hh := Finset.not_nonempty_iff_eq_empty.mp hm
      change k ≤ s.sup id at h
      rw [hh,Finset.sup_empty] at h
      exact hk.not_ge h
    obtain ⟨j,hj,hcode⟩ := s.exists_mem_eq_sup hn id
    change k ≤ s.sup id at h
    rw [hcode] at h
    exact projectHit_antitone n i (threshold_mono hr J h) (Finset.mem_filter.mp hj).2
  · intro h
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hle⟩,h⟩)

theorem gridCode_realizes {n J : ℕ} {r : ℝ} (hr : 0 ≤ r) (i : Dir n) (ω : Config) :
    ∃ x ∈ centeredCluster ω,
      threshold r J (gridCode n J r i ω) ≤ project (angle n i) (equilateral x) := by
  let k := gridCode n J r i ω
  by_cases hk : k = 0
  · refine ⟨0,zero_mem_centeredCluster ω,?_⟩
    change threshold r J k ≤ _
    rw [hk,threshold_zero,equilateral_zero,project_zero]
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨x,hx,hlt⟩ := (le_gridCode_iff hr i ω hpos (gridCode_le n J r i ω)).mp le_rfl
    exact ⟨x,hx,hlt.le⟩

theorem project_le_gridCode_succ {n J : ℕ} {r : ℝ} (hr : 0 ≤ r) (i : Dir n) (ω : Config)
    (hlt : gridCode n J r i ω < J) {x : Site} (hx : x ∈ centeredCluster ω) :
    project (angle n i) (equilateral x) ≤ threshold r J (gridCode n J r i ω+1) := by
  by_contra hbad
  have hh := (le_gridCode_iff hr i ω (Nat.zero_lt_succ _) hlt).mpr
    ⟨x,hx,lt_of_not_ge hbad⟩
  omega

def outsideGrid (n J : ℕ) (r : ℝ) : Set Config :=
  {ω | ∃ i, gridCode n J r i ω = J}

def gridCell (n J : ℕ) (r : ℝ) (k : Dir n → Fin J) : Set Config :=
  {ω | ∀ i, gridCode n J r i ω = (k i:ℕ)}

def successful {n J : ℕ} (k : Dir n → Fin J) : Prop :=
  ∃ i, J < (k i:ℕ) + (k (opposite n i):ℕ)

def gridEvent (n J : ℕ) (r : ℝ) : Set Config :=
  {ω | ω ∈ outsideGrid n J r ∨
    ∃ i, J < gridCode n J r i ω + gridCode n J r (opposite n i) ω}

theorem outsideGrid_eq {n J : ℕ} (hJ : 0 < J) {r : ℝ} (hr : 0 ≤ r) :
    outsideGrid n J r = polygonHit n (fun _ => r) := by
  ext ω
  simp only [outsideGrid,mem_ofPred_eq,polygonHit,mem_iUnion]
  apply exists_congr
  intro i
  exact ((le_antisymm_iff).trans (and_iff_right (gridCode_le n J r i ω))).trans
    (by simpa only [threshold_top hJ r] using (le_gridCode_iff hr i ω hJ le_rfl))

theorem gridEvent_eq_outside_union_cells (n J : ℕ) (r : ℝ) :
    gridEvent n J r =
      outsideGrid n J r ∪ ⋃ k : {k : Dir n → Fin J // successful k}, gridCell n J r k.val := by
  ext ω
  constructor
  · rintro (hout | ⟨i,hi⟩)
    · exact Or.inl hout
    · by_cases hout : ω ∈ outsideGrid n J r
      · exact Or.inl hout
      · have hk (j : Dir n) : gridCode n J r j ω < J :=
          lt_of_le_of_ne (gridCode_le n J r j ω) (fun h => hout ⟨j,h⟩)
        let k : Dir n → Fin J := fun j => ⟨gridCode n J r j ω,hk j⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨k,i,hi⟩,fun _ => rfl⟩)
  · rintro (hout | hcell)
    · exact Or.inl hout
    · obtain ⟨⟨k,i,hk⟩,hc⟩ := mem_iUnion.mp hcell
      exact Or.inr ⟨i,by
        change ∀ j, gridCode n J r j ω = (k j:ℕ) at hc
        simpa only [hc i,hc (opposite n i)] using hk⟩

theorem gridEvent_subset_diameterEvent {n J : ℕ} (hJ : 0 < J) {r : ℝ} (hr : 0 < r) :
    gridEvent n J r ⊆ diameterEvent r := by
  rintro ω (hout | ⟨i,hi⟩)
  · apply polygonHit_subset_diameterEvent
    simpa only [outsideGrid_eq hJ hr.le] using hout
  · obtain ⟨x,hx,hxr⟩ := gridCode_realizes hr.le i ω
    obtain ⟨y,hy,hyr⟩ := gridCode_realizes hr.le (opposite n i) ω
    refine ⟨x,hx,y,hy,?_⟩
    rw [project_opposite] at hyr
    apply lt_of_lt_of_le _ (project_le_norm (angle n i) _)
    rw [project_sub]
    have hJ' : (0:ℝ) < J := by positivity
    have hc : (J:ℝ) < (gridCode n J r i ω:ℝ) + (gridCode n J r (opposite n i) ω:ℝ) := by
      exact_mod_cast hi
    have hh₀ : (1:ℝ) < ((gridCode n J r i ω:ℝ) + (gridCode n J r (opposite n i) ω:ℝ)) / J :=
      (lt_div_iff₀ hJ').2 (by rwa [one_mul])
    have hh := mul_lt_mul_of_pos_left hh₀ hr
    rw [mul_one,add_div,mul_add] at hh
    change r * ((gridCode n J r i ω:ℝ)/(J:ℝ)) ≤ _ at hxr
    change r * ((gridCode n J r (opposite n i) ω:ℝ)/(J:ℝ)) ≤ _ at hyr
    linarith

def gridFactor (n J : ℕ) : ℝ := (1 + 2/(J:ℝ)) / shrink n

theorem diameterEvent_subset_gridEvent {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    {r : ℝ} (hr : 0 < r) :
    diameterEvent (gridFactor n J * r) ⊆ gridEvent n J r := by
  rintro ω ⟨x,hx,y,hy,hd⟩
  obtain ⟨i,hi⟩ := exists_project_ge (n := n) (by omega) (equilateral x-equilateral y)
  have hc : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  have hl : (1+2/(J:ℝ))*r < project (angle n i) (equilateral x-equilateral y) := by
    refine (lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hd hc)).trans_le hi
    unfold gridFactor
    field_simp
  by_cases hout : ω ∈ outsideGrid n J r
  · exact Or.inl hout
  · refine Or.inr ⟨i,?_⟩
    by_contra hbad
    have hk (j : Dir n) : gridCode n J r j ω < J :=
      lt_of_le_of_ne (gridCode_le n J r j ω) (fun h => hout ⟨j,h⟩)
    have h₁ := project_le_gridCode_succ hr.le i ω (hk i) hx
    have h₂ := project_le_gridCode_succ hr.le (opposite n i) ω (hk _) hy
    rw [project_opposite] at h₂
    rw [project_sub] at hl
    have hbad' : (gridCode n J r i ω:ℝ) + (gridCode n J r (opposite n i) ω:ℝ) ≤ J := by
      exact_mod_cast (le_of_not_gt hbad)
    have hJ' : (0:ℝ) < J := by positivity
    have hcap : threshold r J (gridCode n J r i ω+1) +
        threshold r J (gridCode n J r (opposite n i) ω+1) ≤ (1+2/(J:ℝ))*r := by
      unfold threshold
      push_cast
      rw [← mul_add,← add_div]
      calc
        _ ≤ r * (((J:ℝ)+2)/(J:ℝ)) := by exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hJ'.le) hr.le
        _ = _ := by field_simp
    linarith

end
end KiwiLean.R398
