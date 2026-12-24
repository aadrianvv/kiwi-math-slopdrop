import KiwiLean.P6b.PairSweepLimit

/-! P6b §4: an exact finite-mesh chord bound for the edges between
isolates and selected endpoints. The endpoint rescaling may be real. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

/-- A common two-point interpolation dominates the product of the
individual interpolations. The induction gap is a nonnegative product. -/
theorem product_chord {U : Type} (s : Finset U) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (f : U → ℝ) (hf : ∀ u, 0 ≤ f u) (hf' : ∀ u, f u ≤ a) :
    ∏ u ∈ s, ((1-b)*a+b*f u) ≤ (1-b)*a^s.card + b*∏ u ∈ s, f u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    rw [prod_insert hu,prod_insert hu,card_insert_of_notMem hu,pow_succ]
    have hprod : ∏ v ∈ s, f v ≤ a^s.card := by
      simpa only [prod_const] using
        (prod_le_prod₀ (s := s) (fun v _ ↦ hf v) (fun v _ ↦ hf' v))
    have h₁ := sub_nonneg.mpr hb'
    have h₂ := mul_nonneg (mul_nonneg hb h₁)
      (mul_nonneg (sub_nonneg.mpr (hf' u)) (sub_nonneg.mpr hprod))
    have h₃ := add_nonneg (mul_nonneg h₁ ha) (mul_nonneg hb (hf u))
    exact (mul_le_mul_of_nonneg_left ih h₃).trans (by linarith only [h₂])

private def width (K : ℕ) (b : ℝ) (v : ℕ) : ℕ := ⌊(K : ℝ) - b*v⌋₊+1

private theorem width_one {K v : ℕ} (h : v ≤ K) : width K 1 v = K-v+1 := by
  rw [width,one_mul,← Nat.cast_sub h,Nat.floor_natCast]

private theorem width_chord {K v : ℕ} (h : v ≤ K) {b : ℝ} (hb : b ≤ 1) :
    (width K b v : ℝ) ≤ (1-b)*((K:ℝ)+1) + b*width K 1 v := by
  have hn : 0 ≤ (K:ℝ)-b*v := sub_nonneg.mpr
    ((mul_le_of_le_one_left (Nat.cast_nonneg v) hb).trans (Nat.cast_le.mpr h))
  rw [width_one h,width,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one,Nat.cast_sub h]
  linarith only [Nat.floor_le hn]

variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

private def endpoints (G : SimpleGraph (U ⊕ I)) (u : U) : Finset I :=
  univ.filter (fun i ↦ G.Adj (.inl u) (.inr i))

private def cube (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun _ : I ↦ range (K+1))

private def fibers (G : SimpleGraph (U ⊕ I)) (b : ℝ) (K : ℕ) (y : I → ℕ) :
    Finset (U → ℕ) :=
  Fintype.piFinset (fun u ↦ range (width K b ((endpoints G u).sup y)))

private def total (G : SimpleGraph (U ⊕ I)) (b : ℝ) (K : ℕ) :
    Finset (Σ _ : I → ℕ, U → ℕ) :=
  (cube I K).sigma (fibers G b K)

omit [Fintype U] [DecidableEq U] in
private theorem peak_le {y : I → ℕ} {K : ℕ} (hy : y ∈ cube I K)
    (G : SimpleGraph (U ⊕ I)) (u : U) : (endpoints G u).sup y ≤ K :=
  Finset.sup_le fun i _ ↦ Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hy i))

private theorem fibers_chord (G : SimpleGraph (U ⊕ I)) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) {K : ℕ} {y : I → ℕ} (hy : y ∈ cube I K) :
    ((fibers G b K y).card : ℝ) ≤
      (1-b)*((K : ℝ)+1)^Fintype.card U + b*(fibers G 1 K y).card := by
  let f (u : U) : ℝ := width K 1 ((endpoints G u).sup y)
  have hlo (u : U) : 0 ≤ f u := Nat.cast_nonneg _
  have hhi (u : U) : f u ≤ (K:ℝ)+1 := by
    unfold f
    rw [width_one (peak_le hy G u),Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.cast_le.mpr (Nat.sub_le _ _)) le_rfl
  have H := product_chord univ (by positivity) hb hb' f hlo hhi
  rw [card_univ] at H
  simp only [fibers,Fintype.card_piFinset,card_range,Nat.cast_prod]
  exact (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun u _ ↦
    width_chord (peak_le hy G u) hb')).trans H

private theorem total_chord (G : SimpleGraph (U ⊕ I)) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (K : ℕ) :
    ((total G b K).card : ℝ) ≤
      (1-b)*((K:ℝ)+1)^Fintype.card (U ⊕ I) + b*(total G 1 K).card := by
  have H := sum_le_sum (s := cube I K) (fun _ hy ↦ fibers_chord G hb hb' hy)
  have hc : (cube I K).card = (K+1)^Fintype.card I := by
    simp [cube,Fintype.card_piFinset]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    ← mul_sum] at H
  simp only [total,card_sigma,Nat.cast_sum,Fintype.card_sum,pow_add]
  exact H.trans_eq (by ring)

/-- S can be the entire mixed grid or just a fiber of a larger mesh. -/
private theorem into_total (G : SimpleGraph (U ⊕ I)) {b : ℝ} {K : ℕ}
    (S : Finset ((U ⊕ I) → ℕ)) (hc : ∀ z ∈ S, ∀ v, z v ≤ K)
    (he : ∀ z ∈ S, ∀ u i, G.Adj (.inl u) (.inr i) →
      (z (.inl u) : ℝ) + b*z (.inr i) ≤ K) :
    S.card ≤ (total G b K).card := by
  refine card_le_card_of_injOn
    (fun z ↦ (⟨z ∘ Sum.inr,z ∘ Sum.inl⟩ : Σ _ : I → ℕ, U → ℕ)) ?_ ?_
  · intro z hz
    refine mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦
      mem_range.mpr (Nat.lt_succ_of_le (hc z hz (.inr i)))),Fintype.mem_piFinset.mpr ?_⟩
    intro u
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    apply le_sub_iff_add_le.mpr
    change (z (.inl u) : ℝ) + b*((endpoints G u).sup (z ∘ Sum.inr) : ℕ) ≤ K
    by_cases hn : (endpoints G u).Nonempty
    · obtain ⟨i,hi,hv⟩ := Finset.exists_mem_eq_sup _ hn (z ∘ Sum.inr)
      rw [hv]
      exact he z hz u i (mem_filter.mp hi).2
    · rw [not_nonempty_iff_eq_empty.mp hn,sup_empty]
      have h : (z (.inl u) : ℝ) ≤ K := Nat.cast_le.mpr (hc z hz (.inl u))
      simpa using h
  · intro z _ w _ h
    funext v
    rcases v with u|i
    · exact congrFun (congrArg (fun p : Σ _ : I → ℕ, U → ℕ ↦ p.2) h) u
    · exact congrFun (congrArg (fun p : Σ _ : I → ℕ, U → ℕ ↦ p.1) h) i

private theorem full_into_pairs (G : SimpleGraph (U ⊕ I)) (K : ℕ)
    (hU : ∀ u v, ¬ G.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ G.Adj (.inr i) (.inr j)) :
    (total G 1 K).card ≤ (pairGrid G K).card := by
  refine card_le_card_of_injOn (fun p : Σ _ : I → ℕ, U → ℕ ↦ Sum.elim p.2 p.1) ?_ ?_
  · rintro ⟨y,x⟩ h
    have hy : y ∈ cube I K := (mem_sigma.mp h).1
    have hx : x ∈ fibers G 1 K y := (mem_sigma.mp h).2
    have hx' (u : U) : x u + (endpoints G u).sup y ≤ K := by
      have hw : x u < width K 1 ((endpoints G u).sup y) :=
        mem_range.mp (Fintype.mem_piFinset.mp hx u)
      have hp := peak_le hy G u
      rw [width_one hp] at hw
      omega
    have cross (u : U) (i : I) (hi : G.Adj (.inl u) (.inr i)) : x u + y i ≤ K :=
      (Nat.add_le_add_left (Finset.le_sup (s := endpoints G u) (f := y)
        (mem_filter.mpr ⟨mem_univ _,hi⟩)) _).trans (hx' u)
    refine mem_pairGrid.mpr ⟨?_,?_⟩
    · rintro (u|i)
      · exact (Nat.le_add_right _ _).trans (hx' u)
      · exact Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hy i))
    · rintro (u|i) (v|j) hadj
      · exact (hU u v hadj).elim
      · exact cross u j hadj
      · exact (Nat.add_comm _ _).trans_le (cross v i hadj.symm)
      · exact (hI i j hadj).elim
  · rintro ⟨y,x⟩ _ ⟨w,z⟩ _ h
    have hy : y = w := funext (fun i ↦ congrFun h (.inr i))
    have hx : x = z := funext (fun u ↦ congrFun h (.inl u))
    rw [hy,hx]

/-- On a bipartite graph, interpolate between no edge restriction and
the full pair mesh. The finite estimate has no additive boundary error. -/
theorem mixed_grid_bound (G : SimpleGraph (U ⊕ I)) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hU : ∀ u v, ¬ G.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ G.Adj (.inr i) (.inr j))
    {K : ℕ} (S : Finset ((U ⊕ I) → ℕ)) (hc : ∀ z ∈ S, ∀ v, z v ≤ K)
    (he : ∀ z ∈ S, ∀ u i, G.Adj (.inl u) (.inr i) →
      (z (.inl u) : ℝ) + b*z (.inr i) ≤ K) :
    (S.card : ℝ) ≤ (1-b)*((K:ℝ)+1)^Fintype.card (U ⊕ I) + b*(pairGrid G K).card := by
  refine (Nat.cast_le.mpr (into_total G S hc he)).trans ((total_chord G hb hb' K).trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (full_into_pairs G K hU hI)) hb)

#print axioms product_chord
#print axioms mixed_grid_bound
end
end KiwiLean.P6b.TwoPart
