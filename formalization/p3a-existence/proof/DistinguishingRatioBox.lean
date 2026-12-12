import OrthantRatioControllers
import OrthantGenericRatios

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- A point immediately below the chosen direction, with strict ratios for
all competing rays. Each specified rival has a witness coordinate where it
cannot be controlled by the fixed axis, or where it gets cut out completely. -/
theorem exists_distinguishing_ratio_box {ι σ : Type*} [Fintype σ]
    (I J : Finset ι) (V : ι → σ → ℕ) (u : ι) (r : σ) (hur : 0 < V u r)
    (hJ : ∀ v ∈ J, 0 < V v r ∧ ∃ j : σ,
      (V v j : ℚ)/(V v r) < (V u j : ℚ)/(V u r)) :
    ∃ q : σ → ℚ, q r = 1 ∧
      (∀ j, V u j = 0 → q j = 0) ∧
      (∀ j, 0 < V u j → j ≠ r → 0 < q j ∧ q j < (V u j : ℚ)/(V u r)) ∧
      (∀ v ∈ J, ∃ j, j ≠ r ∧ (V v j : ℚ)/(V v r) < q j) ∧
      (∀ v ∈ I, ∀ i j, 0 < q i → 0 < q j → i ≠ j →
        0 < V v i → 0 < V v j → q i * V v j ≠ q j * V v i) := by
  classical
  let S := Finset.univ.filter (fun j => 0 < V u j ∧ j ≠ r)
  have hr : r ∉ S := by simp [S]
  let R (v : ι) (j : σ) : ℚ := (V v j : ℚ)/(V v r)
  let A (v : J) : σ := Classical.choose (hJ v v.property).2
  have hA (v : J) : R v (A v) < R u (A v) :=
    Classical.choose_spec (hJ v v.property).2
  have hAr (v : J) : A v ≠ r := by
    intro he
    have H := hA v
    rw [he] at H
    have hvr : (V v r : ℚ) ≠ 0 := by exact_mod_cast (hJ v v.property).1.ne'
    have h0r : (V u r : ℚ) ≠ 0 := by exact_mod_cast hur.ne'
    simp [R,hvr,h0r] at H
  have hAp (v : J) : 0 < V u (A v) := by
    by_contra! h
    have h0 : R u (A v) = 0 := by simp [R,Nat.eq_zero_of_le_zero h]
    exact (not_lt_of_ge (by dsimp [R]; positivity : 0 ≤ R v (A v))) (h0 ▸ hA v)
  obtain ⟨ε,hε,hδ⟩ := finite_uniform_rat_margin (Finset.univ : Finset J)
    (fun v => (R u (A v) - R v (A v))/2)
    (fun v _ => div_pos (sub_pos.mpr (hA v)) (by norm_num))
  let L (j : σ) := max 0 (R u j - ε)
  have hL (j : σ) (hj : j ∈ S) : L j < R u j := by
    have H := (Finset.mem_filter.mp hj).2.1
    exact max_lt (by dsimp [R]; positivity) (sub_lt_self _ hε)
  obtain ⟨p,hpr,hp,hsep⟩ := finite_ratio_box_generic I
    (fun v j => (V v j : ℚ)) S r hr L (R u) hL
  let q (j : σ) := if j ∈ insert r S then p j else 0
  have hq (j : σ) (hj : j ∈ insert r S) : q j = p j := ite_eq_left hj
  have hqmem (j : σ) (hj : 0 < q j) : j ∈ insert r S := by
    by_contra hm
    simp only [q,ite_eq_right hm,lt_irrefl] at hj
  refine ⟨q,(hq r (Finset.mem_insert_self _ _)).trans hpr,?_,?_,?_,?_⟩
  · intro j hj
    have hne : j ≠ r := by rintro rfl; omega
    simp [q,S,hne,hj]
  · intro j hpos hne
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos,hne⟩
    rw [hq j (Finset.mem_insert_of_mem hj)]
    exact ⟨(le_max_left 0 _).trans_lt (hp j hj).1,(hp j hj).2⟩
  · intro v hv
    let z : J := ⟨v,hv⟩
    let j := A z
    have hne : j ≠ r := hAr z
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAp z,hne⟩
    refine ⟨j,hne,?_⟩
    rw [hq j (Finset.mem_insert_of_mem hj)]
    have hh := hδ z (Finset.mem_univ _)
    have hmax := le_max_right (0:ℚ) (R u j-ε)
    have hpos := (hp j hj).1
    change max 0 (R u j-ε) < p j at hpos
    change ε ≤ (R u j - R v j)/2 at hh
    change R v j < p j
    linarith
  · intro v hv i j hi hj hij hvi hvj
    rw [hq i (hqmem i hi),hq j (hqmem j hj)]
    exact hsep v hv i (hqmem i hi) j (hqmem j hj) hij
      (by exact_mod_cast hvi.ne') (by exact_mod_cast hvj.ne')

#print axioms exists_distinguishing_ratio_box
end KiwiLean.P3a
