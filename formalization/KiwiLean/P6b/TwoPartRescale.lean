import KiwiLean.P6b.TwoPartMixed

/-! P6b §4: normalize an actual endpoint box by integer refinements.
No assumption that the endpoint side lengths divide one another. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

private theorem digit_unique {a x y r s : ℕ} (hr : r < a) (hs : s < a)
    (he : a*x+r = a*y+s) : x = y ∧ r = s := by
  rcases lt_trichotomy x y with h|h|h
  · have H := Nat.mul_le_mul_left a (show x+1 ≤ y from h)
    rw [Nat.mul_add,Nat.mul_one] at H
    omega
  · subst y
    exact ⟨rfl,Nat.add_left_cancel he⟩
  · have H := Nat.mul_le_mul_left a (show y+1 ≤ x from h)
    rw [Nat.mul_add,Nat.mul_one] at H
    omega

variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

private theorem replicated_bound (G : SimpleGraph (U ⊕ I)) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hU : ∀ u v, ¬ G.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ G.Adj (.inr i) (.inr j))
    {L : ℕ} (S : Finset ((U ⊕ I) → ℕ)) (w : (U ⊕ I) → ℕ)
    (hc : ∀ z ∈ S, ∀ v, w v * (z v+1) ≤ L)
    (he : ∀ z ∈ S, ∀ u i, G.Adj (.inl u) (.inr i) →
      ((w (.inl u) * (z (.inl u)+1) : ℕ) : ℝ) +
        b*((w (.inr i) * (z (.inr i)+1) : ℕ) : ℝ) ≤ L) :
    (S.card:ℝ) * (∏ v, (w v:ℝ)) ≤
      (1-b)*((L:ℝ)+1)^Fintype.card (U ⊕ I) + b*(pairGrid G L).card := by
  let R := Fintype.piFinset (fun v ↦ range (w v))
  let pack := fun p : ((U ⊕ I) → ℕ) × ((U ⊕ I) → ℕ) ↦ fun v ↦ w v*p.1 v+p.2 v
  let T := (S ×ˢ R).image pack
  have hr {p} (hp : p ∈ S ×ˢ R) (v) : p.2 v < w v :=
    mem_range.mp (Fintype.mem_piFinset.mp (mem_product.mp hp).2 v)
  have hinj : Set.InjOn pack ↑(S ×ˢ R) := by
    intro x hx y hy hxy
    have H (v) : x.1 v = y.1 v ∧ x.2 v = y.2 v :=
      digit_unique (hr hx v) (hr hy v) (congrFun hxy v)
    exact Prod.ext (funext fun v ↦ (H v).1) (funext fun v ↦ (H v).2)
  have hp {p} (h : p ∈ S ×ˢ R) (v) : pack p v ≤ w v*(p.1 v+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left (hr h v).le _
  have hcard : (T.card : ℝ) = (S.card : ℝ)*(∏ v, (w v:ℝ)) := by
    rw [show T = (S ×ˢ R).image pack from rfl,card_image_of_injOn hinj,card_product]
    simp only [R,Fintype.card_piFinset,card_range,Nat.cast_mul,Nat.cast_prod]
  rw [← hcard]
  apply mixed_grid_bound G hb hb' hU hI T
  · intro x hx v
    obtain ⟨p,h,rfl⟩ := mem_image.mp hx
    exact (hp h v).trans (hc _ (mem_product.mp h).1 v)
  · intro x hx u i hui
    obtain ⟨p,h,rfl⟩ := mem_image.mp hx
    exact (add_le_add (Nat.cast_le.mpr (hp h (.inl u)))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hp h (.inr i))) hb)).trans
        (he _ (mem_product.mp h).1 u i hui)

/-- Each label z stands for a full rectangular block of widths w.
Refine every width by the same factor D and let D grow to remove
the outside boundary term of the unit cube. -/
theorem rectangular_bound (G : SimpleGraph (U ⊕ I)) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hU : ∀ u v, ¬ G.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ G.Adj (.inr i) (.inr j))
    {L : ℕ} (hL : 0 < L) (S : Finset ((U ⊕ I) → ℕ)) (w : (U ⊕ I) → ℕ)
    (hc : ∀ z ∈ S, ∀ v, w v * (z v+1) ≤ L)
    (he : ∀ z ∈ S, ∀ u i, G.Adj (.inl u) (.inr i) →
      ((w (.inl u) * (z (.inl u)+1) : ℕ) : ℝ) +
        b*((w (.inr i) * (z (.inr i)+1) : ℕ) : ℝ) ≤ L) :
    (S.card:ℝ) * (∏ v, (w v:ℝ)) ≤
      (1-b+b*pairVolume G)*(L:ℝ)^Fintype.card (U ⊕ I) := by
  let d := Fintype.card (U ⊕ I)
  let c := fun D : ℕ ↦ D*L
  have htop : Tendsto c atTop atTop := by
    refine tendsto_atTop.2 fun t ↦ ?_
    filter_upwards [eventually_ge_atTop t] with D hD
    exact hD.trans (Nat.le_mul_of_pos_right D hL)
  have hcube : Tendsto (fun D : ℕ ↦ (L:ℝ)+1/D) atTop (𝓝 ((L:ℝ)+0)) :=
    (tendsto_const_nhds (x := (L:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hcube
  have H := ((hcube.pow d).const_mul (1-b)).add
    ((((pairVolume_tendsto G).comp htop).const_mul b).mul_const ((L:ℝ)^d))
  rw [add_mul]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds H ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  have H' := replicated_bound G hb hb' hU hI (L := c D) S (fun v ↦ D*w v)
    (fun z hz v ↦ by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hc z hz v))
    (fun z hz u i hui ↦ by
      dsimp only [c]
      rw [mul_assoc,mul_assoc,Nat.cast_mul D,Nat.cast_mul D,Nat.cast_mul D,
        mul_left_comm b,← mul_add]
      exact mul_le_mul_of_nonneg_left (he z hz u i hui) (Nat.cast_nonneg _))
  change (S.card:ℝ) * (∏ v, (w v:ℝ)) ≤ (1-b)*((L:ℝ)+1/D)^d +
    b*(((pairGrid G (c D)).card:ℝ)/(c D:ℝ)^d)*(L:ℝ)^d
  calc
    _ = (S.card:ℝ) * (∏ v, ((D*w v:ℕ):ℝ))/(D:ℝ)^d := by
      simp only [Nat.cast_mul,prod_mul_distrib,prod_const,card_univ]
      unfold d
      field_simp
    _ ≤ ((1-b)*((c D:ℝ)+1)^d + b*(pairGrid G (c D)).card)/(D:ℝ)^d :=
      div_le_div_of_nonneg_right H' (by positivity)
    _ = _ := by
      rw [add_div,mul_div_assoc,← div_pow]
      have h : ((c D:ℝ)+1)/D = (L:ℝ)+1/D := by
        simp only [c,Nat.cast_mul]
        field_simp
      rw [h]
      congr 1
      simp only [c,Nat.cast_mul,mul_pow]
      field_simp

/-- Actual integer caps C: isolate coordinates have the full cap K,
every endpoint has at least bK available lattice levels, and selected
edges obey the unscaled inequality z_u+z_i ≤ K. The single correction
((K+2)/K)^d tends to one, uniformly in the integer side lengths. -/
theorem rescaled_box (G : SimpleGraph (U ⊕ I)) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hU : ∀ u v, ¬ G.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ G.Adj (.inr i) (.inr j))
    {K : ℕ} (hK : 0 < K) (C : (U ⊕ I) → ℕ) (cu : ∀ u, C (.inl u) = K)
    (ci : ∀ i, b*K ≤ (C (.inr i):ℝ)+1)
    (S : Finset ((U ⊕ I) → ℕ)) (hc : ∀ z ∈ S, ∀ v, z v ≤ C v)
    (he : ∀ z ∈ S, ∀ u i, G.Adj (.inl u) (.inr i) → z (.inl u)+z (.inr i) ≤ K) :
    (S.card:ℝ) ≤ (1-b+b*pairVolume G)*(((K:ℝ)+2)/K)^Fintype.card (U ⊕ I) *
      ∏ v, ((C v:ℝ)+1) := by
  let R := ∏ v, (C v+1)
  let L := R*(K+2)
  let w (v) := K*(R/(C v+1))
  have hR : 0 < R := prod_pos (fun _ _ ↦ Nat.succ_pos _)
  have hL : 0 < L := Nat.mul_pos hR (by omega)
  have hw (v) : w v * (C v+1) = K*R := by
    have hd : C v+1 ∣ R := dvd_prod_of_mem (fun v ↦ C v+1) (mem_univ v)
    dsimp only [w]
    rw [mul_assoc,Nat.div_mul_cancel hd]
  have hw' (v) : (w v:ℝ)*((C v:ℝ)+1) = (K:ℝ)*R := by exact_mod_cast hw v
  have wu (u) : (w (.inl u):ℝ) ≤ R := by
    have H := hw' (.inl u)
    rw [cu] at H
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < K by positivity)).mp
    linarith only [H,Nat.cast_nonneg (α := ℝ) (w (.inl u))]
  have wi (i) : b*(w (.inr i):ℝ) ≤ R := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < K by positivity)).mp
    have H := mul_le_mul_of_nonneg_left (ci i) (Nat.cast_nonneg (w (.inr i)))
    rw [hw'] at H
    linarith only [H]
  have hbox (z) (hz : z ∈ S) (v) : w v * (z v+1) ≤ L := by
    calc
      _ ≤ w v * (C v+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (hc z hz v))
      _ = K*R := hw v
      _ ≤ L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hedge (z) (hz : z ∈ S) (u i) (hui : G.Adj (.inl u) (.inr i)) :
      ((w (.inl u) * (z (.inl u)+1) : ℕ) : ℝ) +
        b*((w (.inr i) * (z (.inr i)+1) : ℕ) : ℝ) ≤ L := by
    rw [Nat.cast_mul (w (.inl u)),Nat.cast_mul (w (.inr i)),Nat.cast_add (z (.inl u)),
      Nat.cast_add (z (.inr i)),Nat.cast_one,← mul_assoc b]
    have H : (z (.inl u):ℝ)+z (.inr i) ≤ K := by exact_mod_cast he z hz u i hui
    refine (add_le_add (mul_le_mul_of_nonneg_right (wu u) (by positivity))
      (mul_le_mul_of_nonneg_right (wi i) (by positivity))).trans ?_
    dsimp only [L]
    rw [← mul_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by linarith only [H]) (Nat.cast_nonneg _)
  have H := rectangular_bound G hb hb' hU hI hL S w hbox hedge
  have hmult : (∏ v, (w v:ℝ)) * (∏ v, ((C v:ℝ)+1)) =
      ((K:ℝ)*R)^Fintype.card (U ⊕ I) := by
    rw [← prod_mul_distrib]
    simp only [hw',prod_const,card_univ]
  have hid : (L:ℝ) = ((K+2:ℝ)/K)*((K:ℝ)*R) := by
    dsimp only [L]
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  apply (mul_le_mul_iff_left₀ (pow_pos (show 0 < (K:ℝ)*R by positivity)
    (Fintype.card (U ⊕ I)))).mp
  calc
    _ = (S.card:ℝ) * (∏ v, (w v:ℝ)) * ∏ v, ((C v:ℝ)+1) := by rw [← hmult,mul_assoc]
    _ ≤ (1-b+b*pairVolume G)*(L:ℝ)^Fintype.card (U ⊕ I) * ∏ v, ((C v:ℝ)+1) :=
      mul_le_mul_of_nonneg_right H (prod_nonneg fun _ _ ↦ by positivity)
    _ = _ := by rw [hid,mul_pow]; ring

#print axioms rectangular_bound
#print axioms rescaled_box
end
end KiwiLean.P6b.TwoPart
