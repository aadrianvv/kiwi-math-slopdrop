import KiwiLean.P6c.GlobalRounding
import KiwiLean.P6c.ScoreExact
import KiwiLean.P6c.VertexLimit

/-! Exact eventual optimizer of the sorted Fishburn–Trotter degree problem. -/
namespace KiwiLean.P6c.Global
open Finset Filter
open scoped Topology
noncomputable section

variable {r N m : ℕ}

/-- Only sorted competitors are needed. The objective here is exactly
the sector formula, not an asymptotic approximation to it. -/
def SortedMax (N m : ℕ) (d : Fin r → ℕ) : Prop :=
  Antitone d ∧ (∀ i, d i ≤ N) ∧ (∑ i, d i) = m ∧
  ∀ u : Fin r → ℕ, Antitone u → (∀ i, u i ≤ N) → (∑ i, u i) = m → Local.W u ≤ Local.W d

theorem SortedMax.optimal {d : Fin r → ℕ} (h : SortedMax N m d) (hN : 0 < N) :
    Optimal pick N m d := by
  intro u hu hb hs
  rw [score_eq_W hN hu, score_eq_W hN h.1]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.2.2.2 _ hu hb hs) (by positivity)) (by positivity)

theorem exists_sortedMax (hr : 0 < r) (hm : m < r * N) :
    ∃ d : Fin r → ℕ, SortedMax N m d := by
  classical
  let val (u : Fin r → Fin (N + 1)) (i : Fin r) := (u i).val
  let S : Finset (Fin r → Fin (N + 1)) := univ.filter
    (fun u ↦ Antitone (val u) ∧ (∑ i, val u i) = m)
  have mem (u : Fin r → Fin (N + 1)) :
      u ∈ S ↔ Antitone (val u) ∧ (∑ i, val u i) = m := by simp [S]
  obtain ⟨he,hb,hs,_⟩ := rounded_witness hr hm
  let e (i : Fin r) : Fin (N + 1) := ⟨rounded r m i, Nat.lt_succ_of_le (hb i)⟩
  have hm' : e ∈ S := (mem e).mpr ⟨he,hs⟩
  obtain ⟨v,hv,hw⟩ := Finset.exists_max_image S (fun u ↦ Local.W (val u)) ⟨e,hm'⟩
  obtain ⟨ha,hv'⟩ := (mem v).mp hv
  refine ⟨val v, ha, fun i ↦ Nat.le_of_lt_succ (v i).isLt, hv', ?_⟩
  intro d hd hc hsum
  let w (i : Fin r) : Fin (N + 1) := ⟨d i, Nat.lt_succ_of_le (hc i)⟩
  exact hw w ((mem w).mpr ⟨hd,hsum⟩)

private theorem classify (hr : 0 < r) (hm : m < r * N) (u : Fin r → ℕ)
    (hu : ∀ d, SortedMax N m d → d = u) :
    ∀ d, SortedMax N m d ↔ d = u := by
  obtain ⟨v,hv⟩ := exists_sortedMax hr hm
  intro d
  constructor
  · exact hu d
  · intro he
    rw [he, ← hu v hv]
    exact hv

theorem SortedMax.eq_rounded {d : Fin r → ℕ} (h : SortedMax N m d)
    (hr : 0 < r) (hm : m < r * N) {M B : ℝ} (hB : 0 ≤ B)
    (hon : Local.onset r B < M) (loc : ∀ i, |(d i : ℝ) - M| ≤ B) :
    d = rounded r m := by
  obtain ⟨hd,hb,hs,hopt⟩ := h
  have hbal := Local.sorted_local_max_balanced d hd hb loc hB hon
    (fun u hu heu hub _ ↦ hopt u hu hub (heu.trans hs))
  obtain ⟨he,_,hs',_⟩ := rounded_witness hr hm
  refine Local.balanced_unique d _ hd he hbal ?_ (hs.trans hs'.symm)
  intro i j
  unfold rounded
  split_ifs <;> omega

/-- The selected vector in the nonintegral slope case, with zero-based indices.
The comparison uses only the limiting D, not the finite deficit. -/
def selected (r N m : ℕ) (D : ℚ) : Fin r → ℕ :=
  if (1 - (D:ℝ)/r)⁻¹ ^ r < 1 + (D:ℝ) / (r * (1-(D:ℝ))) then
    fun i ↦ if i.val = r - 1 then m - (r - 1) * N else N
  else rounded r m

/-- Uniform in every admissible m. In particular no extension of an integer-valued
sequence to nonadmissible N is necessary. -/
theorem eventual_shortage_max (hr : 2 ≤ r) {δ : ℕ → ℝ} {D : ℚ}
    (ht : Tendsto δ atTop (𝓝 (D:ℝ))) (hD : 0 < D) (hD' : D < 1) :
    ∀ᶠ N in (atTop : Filter ℕ), ∀ m : ℕ, shortage r N m = δ N →
      ∀ d : Fin r → ℕ, SortedMax N m d ↔ d = selected r N m D := by
  have hr' : 0 < r := by omega
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := by linarith
  have h₀ : (0 : ℝ) < D := by exact_mod_cast hD
  have h₁ : (D : ℝ) < 1 := by exact_mod_cast hD'
  obtain ⟨k, hwinner, g, hg, hevent⟩ := endpoint_selection_gap hr ht hD hD'
  let B : ℝ := 4 ^ (r + 1) / g
  obtain ⟨A, hA⟩ := exists_nat_gt (Local.onset r B * (r:ℝ))
  filter_upwards [hevent, ht.eventually (lt_mem_nhds h₀),
    ht.eventually (gt_mem_nhds h₁), eventually_ge_atTop A,
    eventually_gt_atTop (0 : ℕ)] with N hgap hp hl hNA hN
  intro m hδ
  change 0 < δ N at hp
  change δ N < 1 at hl
  rw [← hδ] at hp hl hgap
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : m < r * N := by
    have H := (div_lt_iff₀ hn).mp (sub_pos.mp hp)
    exact_mod_cast H
  refine classify hr' hm _ ?_
  intro d h
  have opt := h.optimal hN
  rcases hwinner with ⟨hk,hle⟩ | ⟨hk,hle⟩
  · rw [selected, ite_eq_left hle]
    refine (concentrated_optimum pick hN hp hl hg h.1 h.2.1 h.2.2.1 opt k hk hgap).trans ?_
    have hk' : k.val = r - 1 := by unfold tailSize at hk; omega
    funext i
    simp only [concentrated, Fin.le_def, hk']
    split_ifs <;> omega
  · rw [selected, ite_eq_right (not_lt_of_ge hle.le)]
    have hon : Local.onset r B < (m : ℝ) / r := by
      have hNA' : (A : ℝ) ≤ N := by exact_mod_cast hNA
      have hmn : (1 : ℝ) < (m : ℝ) / N := by unfold shortage at hl; linarith
      rw [lt_div_iff₀ hn] at hmn
      rw [lt_div_iff₀ hr₀]
      linarith
    have loc := balanced_locality pick hr hN hp hl hg h.1 h.2.1 h.2.2.1 opt k hk hgap
    exact h.eq_rounded hr' hm (by unfold B; positivity) hon loc

/-- With a fixed shortfall c > 0 all feasible degrees already lie in [N-c,N].
Using N as the local expansion center avoids any use of an endpoint gap. -/
theorem eventual_fixed_shortfall (hr : 0 < r) {c : ℕ} (hc : 0 < c) :
    ∀ᶠ N in (atTop : Filter ℕ), ∀ m : ℕ, m + c = r * N →
      ∀ d : Fin r → ℕ, SortedMax N m d ↔ d = rounded r m := by
  obtain ⟨A, hA⟩ := exists_nat_gt (Local.onset r c)
  filter_upwards [eventually_ge_atTop A] with N hNA
  intro m hm
  have hm' : m < r * N := by omega
  refine classify hr hm' _ ?_
  intro d h
  have hon : Local.onset r c < (N : ℝ) := hA.trans_le (by exact_mod_cast hNA)
  apply h.eq_rounded hr hm' (by positivity) hon
  have hnn (i : Fin r) : 0 ≤ (N : ℝ) - d i := sub_nonneg.mpr (by exact_mod_cast h.2.1 i)
  have he : (∑ i, ((N : ℝ) - d i)) = c := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Nat.cast_sum, h.2.2.1]
    have H : (m : ℝ) + c = (r : ℝ) * N := by exact_mod_cast hm
    linarith
  intro i
  rw [abs_sub_comm, abs_of_nonneg (hnn i), ← he]
  exact Finset.single_le_sum (fun j _ ↦ hnn j) (mem_univ i)

theorem singleton_max (hm : m ≤ N) (d : Fin 1 → ℕ) :
    SortedMax N m d ↔ d = fun _ ↦ m := by
  have eq (u : Fin 1 → ℕ) (hu : (∑ i, u i) = m) : u = fun _ ↦ m := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simpa using hu
  constructor
  · exact fun h ↦ eq d h.2.2.1
  · intro hd
    rw [hd]
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ hm, by simp, ?_⟩
    intro u _ _ hu
    rw [eq u hu]

/-- The nonintegral slope case of the paper. Total order is N+r. -/
theorem eventual_affine_max (hr : 2 ≤ r) (a b : ℚ)
    (ha : (r:ℚ) - 1 < a) (har : a < r) :
    Filter.Eventually (fun N : ℕ ↦ ∀ m : ℕ, (m:ℚ) = a * ((N:ℚ) + r) + b →
      ∀ d : Fin r → ℕ, SortedMax N m d ↔ d = selected r N m ((r:ℚ) - a)) atTop := by
  have H := eventual_shortage_max hr (affine_shortage_tendsto r a b)
    (sub_pos.mpr har) (by linarith)
  filter_upwards [H] with N h
  intro m hm
  refine h m ?_
  have he : (m:ℝ) = (a:ℝ) * ((N:ℝ) + r) + b := by exact_mod_cast hm
  rw [shortage, he]

#print axioms eventual_affine_max
#print axioms eventual_shortage_max
#print axioms eventual_fixed_shortfall
#print axioms singleton_max
end
end KiwiLean.P6c.Global
