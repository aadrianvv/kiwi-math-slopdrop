import OrthantPhaseSeparation

namespace KiwiLean.P3a
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

/-- A nonzero late axial family with uniformly negative phases contradicts
the assumed box lower bound, provided the normalized directions are distinct. -/
theorem orthant_active_separation {ι σ : Type*} [Fintype σ]
    (I : Finset ι) (V : ι → σ → ℕ) (r : σ)
    (A T : ℕ) (hAT : A < T)
    (F : ι → (σ→ℕ) → ℚ) (D : (σ→ℕ) → ℚ) (f : ι → σ → ℕ → ℚ)
    (hD : ∀ x, T ≤ x r → D x = 0)
    (hFdead : ∀ v ∈ I, ∀ x, ∀ j, V v j = 0 → A < x j → F v x = 0)
    (hFc : ∀ v ∈ I, ∀ i, 0 < V v i → ∀ x, (∀ j, V v j = 0 → x j = 0) →
      (∀ j, j ≠ i → V v i*x j ≤ V v j*(x i-A)) → F v x = f v i (x i))
    (p : ι → σ → ℕ) (hp : ∀ v ∈ I, ∀ i, 0 < V v i → 0 < p v i)
    (havg : ∀ v ∈ I, ∀ i, 0 < V v i → ∀ t ≥ T, ∀ M, p v i ∣ M →
      (∑ j : Fin M, f v i (t+j.val)) = 0)
    (L : ℚ) (hF : ∀ x, L ≤ D x + ∑ v ∈ I, F v x)
    (hbad : ∀ u ∈ I, 0 < V u r → (∃ t ≥ T, f u r t ≠ 0) →
      ∃ b < L, ∀ B : ℕ, ∃ t ≥ B, f u r t ≤ b)
    (hinj : (↑(I.filter fun v => 0 < V v r) : Set ι).InjOn
      (fun v j => (V v j : ℚ)/(V v r))) :
    ¬ ∃ u ∈ I, 0 < V u r ∧ ∃ t ≥ T, f u r t ≠ 0 := by
  classical
  intro hn
  let act := I.filter (fun v => 0 < V v r ∧ ∃ t ≥ T, f v r t ≠ 0)
  have ha (v : ι) (hv : v ∈ act) : v ∈ I ∧ 0 < V v r ∧ ∃ t ≥ T, f v r t ≠ 0 :=
    Finset.mem_filter.mp hv
  obtain ⟨u0,hu0,h0⟩ := hn
  have act_ne : act.Nonempty := ⟨u0,Finset.mem_filter.mpr ⟨hu0,h0⟩⟩
  have hinj' : (act : Set ι).InjOn (fun v j => (V v j : ℚ)/(V v r)) :=
    fun _ hi _ hj h => hinj (Finset.mem_filter.mpr ⟨(ha _ hi).1,(ha _ hi).2.1⟩)
      (Finset.mem_filter.mpr ⟨(ha _ hj).1,(ha _ hj).2.1⟩) h
  obtain ⟨u,hu,hmax⟩ := finite_max_normalized_direction act act_ne V r hinj'
  have hur := (ha u hu).2.1
  obtain ⟨q,hqr,hqz,hqp,hqR,hqsep⟩ := exists_distinguishing_ratio_box I (act.erase u) V u r hur
    (fun v hv => ⟨(ha v (Finset.mem_of_mem_erase hv)).2.1,
      hmax _ (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)⟩)
  have hq (j : σ) : 0 ≤ q j := by
    by_cases hj : j = r
    · simp [hj,hqr]
    · by_cases huj : V u j = 0
      · simp [hqz j huj]
      · exact (hqp j (Nat.pos_of_ne_zero huj) hj).1.le
  let J := I.filter (fun v => ∀ j, 0 < q j → 0 < V v j)
  have hJ (v : ι) (hv : v ∈ J) : v ∈ I ∧ (∀ j, 0 < q j → 0 < V v j) :=
    Finset.mem_filter.mp hv
  have huJ : u ∈ J := Finset.mem_filter.mpr ⟨(ha u hu).1,fun j hj => by
    by_contra! h
    rw [hqz j (Nat.eq_zero_of_le_zero h)] at hj
    exact (lt_irrefl _ hj)⟩
  have H (v : ι) (hv : v ∈ J) := exists_controller_of_ratios (V v) q r hqr
    (hJ v hv).2 (hqsep v (hJ v hv).1)
  let c (v : ι) := if hv : v ∈ J then Classical.choose (H v hv) else r
  have hc' (v : ι) (hv : v ∈ J) : c v = Classical.choose (H v hv) := dite_eq_left hv
  have hc (v : ι) (hv : v ∈ J) : 0 < q (c v) ∧ 0 < V v (c v) ∧
      (∀ j, 0 < q j → j ≠ c v → q j * V v (c v) < q (c v) * V v j) ∧
      (∀ j, 0 < q j → q r * V v j < q j * V v r → c v ≠ r) := by
    rw [hc' v hv]; exact Classical.choose_spec (H v hv)
  have hcu : c u = r := by
    by_contra he
    have hc1 := (hc u huJ).2.1
    have hl := (hqp (c u) hc1 he).2
    have hr := (hc u huJ).2.2.1 r (by rw [hqr];norm_num) (Ne.symm he)
    rw [hqr,one_mul] at hr
    have ha := (lt_div_iff₀ (by exact_mod_cast hur : (0:ℚ)<V u r)).mp hl
    exact (not_lt_of_ge ha.le) hr
  have hquiet (v : ι) (hv : v ∈ J.erase u) (hcr : c v = r) (t : ℕ) (ht : T ≤ t) :
      f v r t = 0 := by
    by_contra hh
    have hvJ := Finset.mem_of_mem_erase hv
    have hvr : 0 < V v r := (hJ v hvJ).2 r (by rw [hqr];norm_num)
    have hva : v ∈ act := Finset.mem_filter.mpr ⟨(hJ v hvJ).1,hvr,t,ht,hh⟩
    obtain ⟨j,_,hj⟩ := hqR v (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv,hva⟩)
    have hjp : 0 < q j := (show (0:ℚ)≤(V v j:ℚ)/(V v r) by positivity).trans_lt hj
    have hlt : q r * V v j < q j * V v r := by
      rw [hqr,one_mul]
      exact (div_lt_iff₀ (by exact_mod_cast hvr : (0:ℚ)<V v r)).mp hj
    exact (hc v hvJ).2.2.2 j hjp hlt hcr
  obtain ⟨b,hb,hblate⟩ := hbad u (ha u hu).1 hur (ha u hu).2.2
  have H' := orthant_phase_separation I J (Finset.filter_subset _ _) V u huJ c r hcu q hqr hq
    (fun v hv => ⟨(hc v hv).1,(hc v hv).2.1⟩)
    (fun v hv j hj => by
      by_contra he
      have hh := (hJ v hv).2 j (lt_of_le_of_ne (hq j) (Ne.symm he))
      omega)
    (fun v hv => (hc v hv).2.2.1)
    (fun v hv hno => by
      by_contra! he
      exact hno (Finset.mem_filter.mpr ⟨hv,fun j hj => Nat.pos_of_ne_zero (he j hj)⟩))
    A T hAT F D f hD hFdead
    (fun v hv => hFc v (hJ v hv).1 (c v) (hc v hv).2.1)
    p (fun v hv => hp v (hJ v hv).1 (c v) (hc v hv).2.1)
    (fun v hv => havg v (hJ v hv).1 (c v) (hc v hv).2.1)
    hquiet L b hF hblate
  exact (not_lt_of_ge H') hb

#print axioms orthant_active_separation
end KiwiLean.P3a
