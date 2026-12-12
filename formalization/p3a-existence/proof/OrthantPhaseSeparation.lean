import OrthantControllerChoice
import OrthantPhaseBoxEventually
import IndependentPhaseAverage

namespace KiwiLean.P3a
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

/-- Eliminate a chosen negative phase using a box in which all other
contributions are either zero or have an independent averaging variable. -/
theorem orthant_phase_separation {ι σ : Type*} [Fintype σ]
    (I J : Finset ι) (hJI : J ⊆ I) (V : ι → σ → ℕ)
    (u : ι) (hu : u ∈ J) (c : ι → σ) (r : σ) (hcu : c u = r)
    (q : σ → ℚ) (hqr : q r = 1) (hq : ∀ i, 0 ≤ q i)
    (hc : ∀ v ∈ J, 0 < q (c v) ∧ 0 < V v (c v))
    (hzero : ∀ v ∈ J, ∀ j, V v j = 0 → q j = 0)
    (hstrict : ∀ v ∈ J, ∀ j, 0 < q j → j ≠ c v →
      q j * V v (c v) < q (c v) * V v j)
    (hdead : ∀ v ∈ I, v ∉ J → ∃ j, 0 < q j ∧ V v j = 0)
    (A T : ℕ) (hAT : A < T)
    (F : ι → (σ→ℕ) → ℚ) (D : (σ→ℕ) → ℚ) (f : ι → σ → ℕ → ℚ)
    (hD : ∀ x, T ≤ x r → D x = 0)
    (hFdead : ∀ v ∈ I, ∀ x, ∀ j, V v j = 0 → A < x j → F v x = 0)
    (hFc : ∀ v ∈ J, ∀ x, (∀ j, V v j = 0 → x j = 0) →
      (∀ j, j ≠ c v → V v (c v)*x j ≤ V v j*(x (c v)-A)) →
      F v x = f v (c v) (x (c v)))
    (p : ι → σ → ℕ) (hp : ∀ v ∈ J, 0 < p v (c v))
    (havg : ∀ v ∈ J, ∀ t ≥ T, ∀ M, p v (c v) ∣ M →
      (∑ j : Fin M, f v (c v) (t+j.val)) = 0)
    (hquiet : ∀ v ∈ J.erase u, c v = r → ∀ t ≥ T, f v r t = 0)
    (L b : ℚ) (hF : ∀ x, L ≤ D x + ∑ v ∈ I, F v x)
    (hbad : ∀ B : ℕ, ∃ t ≥ B, f u r t ≤ b) :
    L ≤ b := by
  classical
  let K := (J ×ˢ (Finset.univ : Finset σ)).filter (fun z => 0 < q z.2 ∧ z.2 ≠ c z.1)
  obtain ⟨ε,hε,N,hN⟩ := robust_scaled_controller K V c q
    (fun z hz => by
      obtain ⟨hz,hp,hn⟩ := Finset.mem_filter.mp hz
      exact hstrict z.1 (Finset.mem_product.mp hz).1 z.2 hp hn) A
  let M := ∏ v ∈ J, p v (c v)
  have hM : 0 < M := Finset.prod_pos hp
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let J' := (J.erase u).filter (fun v => c v ≠ r)
  obtain ⟨B,hB⟩ := exists_scaled_phase_box q r hqr hq ε hε T M
  obtain ⟨n,hn,hneg⟩ := hbad (max N (max T B))
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnT : T ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnB : B ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨start,hstart,hbox⟩ := hB n hnB
  let X (y : {i : σ // i ≠ r} → Fin M) (j : σ) : ℕ :=
    if hj : j = r then n else if q j = 0 then 0 else start j + (y ⟨j,hj⟩).val
  have hXr (y : {i : σ // i ≠ r} → Fin M) : X y r = n := by simp [X]
  have hXz (y : {i : σ // i ≠ r} → Fin M) (j : σ) (hz : q j = 0) :
      X y j = 0 := by
    have hj : j ≠ r := by rintro rfl; rw [hqr] at hz; norm_num at hz
    simp [X,hj,hz]
  have hXt (y : {i : σ // i ≠ r} → Fin M) (j : σ) (hj : 0 < q j) :
      T ≤ X y j := by
    by_cases hr : j = r
    · simpa [hr,hXr] using hnT
    · exact (hstart j hj hr).trans (by
        simp only [X,dite_eq_right hr,ite_eq_right hj.ne',Nat.le_add_right])
  have hE (y : {i : σ // i ≠ r} → Fin M) (v : ι) (hv : v ∈ J) :
      F v (X y) = f v (c v) (X y (c v)) := by
    apply hFc v hv (X y) (fun j hj => hXz y j (hzero v hv j hj))
    intro j hj
    by_cases hqj : q j = 0
    · rw [hXz y j hqj,mul_zero]
      exact Nat.zero_le _
    · have hqj' : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm hqj)
      exact hN n hnN (X y) (hbox y) (v,j)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv,Finset.mem_univ _⟩,hqj',hj⟩)
  let ax (v : J') : {i : σ // i ≠ r} := ⟨c v.val,(Finset.mem_filter.mp v.property).2⟩
  let G (v : J') (a : Fin M) := f v.val (c v.val) (start (c v.val)+a.val)
  have hvg (v : J') : v.val ∈ J := Finset.mem_of_mem_erase (Finset.mem_filter.mp v.property).1
  have havg' (v : J') (_ : v ∈ (Finset.univ : Finset J')) : ∑ a, G v a = 0 :=
    havg v (hvg v) (start (c v.val)) (hstart _ (hc _ (hvg v)).1 (ax v).property) M
      (Finset.dvd_prod_of_mem _ (hvg v))
  apply finite_box_separates_direction (Finset.univ : Finset J') ax G havg' b L
  intro y
  have dd : D (X y) = 0 := hD _ (by rw [hXr];exact hnT)
  have hsumJ : (∑ v ∈ I, F v (X y)) = ∑ v ∈ J, F v (X y) := by
    symm
    apply Finset.sum_subset hJI
    intro v hv hno
    obtain ⟨j,hqj,hv0⟩ := hdead v hv hno
    exact hFdead v hv (X y) j hv0 (hAT.trans_le (hXt y j hqj))
  have hsumJ' : (∑ v ∈ J.erase u, F v (X y)) = ∑ v ∈ J', F v (X y) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hh
    have hvr : c v = r := by
      by_contra he
      exact hh (Finset.mem_filter.mpr ⟨hv,he⟩)
    rw [hE y v (Finset.mem_of_mem_erase hv),hvr,hXr]
    exact hquiet v hv hvr n hnT
  have hdef (v : J') : F v.val (X y) = G v (y (ax v)) := by
    rw [hE y _ (hvg v)]
    have hne : c v.val ≠ r := (ax v).property
    simp only [X,dite_eq_right hne,ite_eq_right (hc _ (hvg v)).1.ne']
    rfl
  have HR : (∑ v ∈ J', F v (X y)) = ∑ v : J', G v (y (ax v)) := by
    rw [Finset.univ_eq_attach,←Finset.sum_attach J' (fun v => F v (X y))]
    exact Finset.sum_congr rfl fun v _ => hdef v
  have H := hF (X y)
  rw [dd,zero_add,hsumJ,←Finset.add_sum_erase _ _ hu,hsumJ',HR,hE y u hu,hcu,hXr] at H
  exact H.trans (add_le_add_left hneg _)

#print axioms orthant_phase_separation
end KiwiLean.P3a
