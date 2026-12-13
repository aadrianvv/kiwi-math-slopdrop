import KiwiLean.P6b.RecordVolume
import KiwiLean.P6b.LinkedUpper
import KiwiLean.P6b.BranchStability

/-! Pass the finite linked upper bounds to every selected subsequence. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter Real
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {v : I → ℝ} (g : ℕ → GraphPoint) (c : ∀ j, (g j).V → I)

def PartLimits : Prop :=
  (∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i))) ∧
  Tendsto (fun j ↦ editRate (g j).graph (c j)) atTop (𝓝 0)

omit [Fintype I] [Nonempty I] in
/-- A finite collection of eventual positive lower bounds can use one
positive constant simultaneously. -/
theorem uniform_eventual_lower (S : Finset I) (f : ℕ → I → ℝ)
    (h : ∀ i ∈ S, ∃ d > 0, ∀ᶠ j in atTop, d ≤ f j i) :
    ∃ d > 0, ∀ᶠ j in atTop, ∀ i ∈ S, d ≤ f j i := by
  classical
  revert h
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨1,one_pos,Eventually.of_forall (by simp)⟩
  | @insert i S hi ih =>
    intro h
    obtain ⟨a,ha,ha'⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb,hb'⟩ := ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    refine ⟨min a b,lt_min ha hb,?_⟩
    filter_upwards [ha',hb'] with j hj hj' k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact (min_le_left _ _).trans hj
    · exact (min_le_right _ _).trans (hj' k hk)

omit [DecidableEq I] [Nonempty I] in
private theorem linked_data {δ : ℝ} (hδ : 0 < δ) (L : PartLimits (v:=v) g c)
    (hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
        ((∑ i, v i*Real.log (v i))-e)) ≤ (g j).vol) :
    ∀ᶠ j in atTop, (∀ i, |partMass (c j) i - v i| ≤ δ) ∧
        (mismatch (g j).graph.Adj (fun x y ↦ c j x ≠ c j y):ℝ) ≤ δ^2*((g j).n:ℝ)^2 ∧
        Real.exp (((g j).n:ℝ)*((∑ i, v i*Real.log (v i))-δ)) ≤ (g j).vol := by
  have H (i : I) := Metric.tendsto_nhds.mp (L.1 i) δ hδ
  have H' : ∀ᶠ j in atTop, ∀ i, |partMass (c j) i - v i| < δ := by
    simpa only [Real.dist_eq] using (Filter.eventually_all.mpr H)
  filter_upwards [H',L.2.eventually_lt_const (show 0 < δ^2 by positivity),
    hvol δ hδ] with j hj hm hv
  have hn : (0:ℝ) < (g j).n := by exact_mod_cast (Fintype.card_pos (α:=(g j).V))
  refine ⟨fun i ↦ (hj i).le,?_,hv⟩
  exact ((div_lt_iff₀ (pow_pos hn _)).mp hm).le

theorem upper_volume_one (L : PartLimits (v:=v) g c)
    (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
        ((∑ i, v i*Real.log (v i))-e)) ≤ (g j).vol)
    (u : ∀ j, (g j).V) (large : ∀ j, 1 < (g j).n) (J : Finset I)
    (hsize : ∀ i ∉ J, ∃ η > 0, ∀ᶠ j in atTop,
      η ≤ ((neighborsFor (g j).graph (c j) (u j) i).card : ℝ)/(g j).n) :
    liminf (fun j ↦ (g j).vol / ((g j).drop (u j) (large j)).vol) atTop ≤ ∑ i ∈ J, v i := by
  obtain ⟨η,hη,hη'⟩ := uniform_eventual_lower ((univ : Finset I) \ J)
    (fun j i ↦ ((neighborsFor (g j).graph (c j) (u j) i).card : ℝ)/(g j).n)
    (fun i hi ↦ hsize i (mem_sdiff.mp hi).2)
  have bound (ε : ℝ) (hε : 0 < ε) :
      liminf (fun j ↦ (g j).vol / ((g j).drop (u j) (large j)).vol) atTop ≤
        reinsertionCap J v ε + ε := by
    obtain ⟨δ,hδ,N,h⟩ := linked_upper hv hs hε hη hε
    apply liminf_le_of_frequently_le
    · apply Eventually.frequently
      filter_upwards [linked_data g c hδ L hvol,hn.eventually (eventually_ge_atTop N),
        hη'] with j hj hN hηj
      have hN' : (0:ℝ) < (g j).n := by exact_mod_cast (Fintype.card_pos (α:=(g j).V))
      have hh := (h (g j).V (g j).graph (c j) hN hj.1 hj.2.1 hj.2.2).1
      have H := @hh (u j) ((g j).drop (u j) (large j)).nonempty
      apply (div_le_iff₀ ((g j).drop (u j) (large j)).vol_pos).mpr
      change gridVolume (g j).graph ≤ (reinsertionCap J v ε + ε) *
        gridVolume (dropVertex (g j).graph (u j))
      rw [mul_comm]
      exact H J (fun i hi ↦ (le_div_iff₀ hN').mp (hηj i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)))
    · exact ⟨0, Filter.eventually_map.2 (Eventually.of_forall fun j : ℕ ↦
        div_nonneg (g j).vol_pos.le ((g j).drop (u j) (large j)).vol_pos.le)⟩
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H := (tendsto_const_nhds (x := ∑ i ∈ J, v i)).add
    (he.const_mul ((Fintype.card I - J.card : ℕ):ℝ)) |>.add he
  rw [mul_zero,add_zero,add_zero] at H
  exact ge_of_tendsto' H fun j ↦ bound (e j) (by dsimp [e]; positivity)

theorem upper_volume_two (L : PartLimits (v:=v) g c)
    (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
        ((∑ i, v i*Real.log (v i))-e)) ≤ (g j).vol)
    (u : ∀ j, (g j).V) (large : ∀ j, 1 < (g j).n) (w : ∀ j, Remaining (u j))
    (large' : ∀ j, 1 < ((g j).drop (u j) (large j)).n)
    (edge : ∀ j, (g j).graph.Adj (u j) (w j).val) (J : Finset I)
    (hsize : ∀ i ∉ J, ∃ η > 0, ∀ᶠ j in atTop,
      η ≤ ((pairNeighbors (g j).graph (c j) (u j) (w j).val i).card : ℝ)/(g j).n) :
    liminf (fun j ↦ (g j).vol / (((g j).drop (u j) (large j)).drop (w j) (large' j)).vol)
      atTop ≤ (∑ i ∈ J, v i)^2/2 := by
  let d (j : ℕ) := ((g j).drop (u j) (large j)).drop (w j) (large' j)
  obtain ⟨η,hη,hη'⟩ := uniform_eventual_lower ((univ : Finset I) \ J)
    (fun j i ↦ ((pairNeighbors (g j).graph (c j) (u j) (w j).val i).card : ℝ)/(g j).n)
    (fun i hi ↦ hsize i (mem_sdiff.mp hi).2)
  have bound (ε : ℝ) (hε : 0 < ε) :
      liminf (fun j ↦ (g j).vol / (d j).vol) atTop ≤
        ((reinsertionCap J v ε)^2 + ε)/2 := by
    obtain ⟨δ,hδ,N,h⟩ := linked_upper hv hs hε hη hε
    apply liminf_le_of_frequently_le
    · apply Eventually.frequently
      filter_upwards [linked_data g c hδ L hvol,hn.eventually (eventually_ge_atTop N),
        hη'] with j hj hN hηj
      have hN' : (0:ℝ) < (g j).n := by exact_mod_cast (Fintype.card_pos (α:=(g j).V))
      have hh := (h (g j).V (g j).graph (c j) hN hj.1 hj.2.1 hj.2.2).2
      have H := @hh (u j) (w j) (d j).nonempty (edge j) J (fun i hi ↦
        (le_div_iff₀ hN').mp (hηj i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)))
      apply (div_le_iff₀ (d j).vol_pos).mpr
      exact H.trans_eq (by change (d j).vol * _ / 2 = _; ring)
    · exact ⟨0, Filter.eventually_map.2 (Eventually.of_forall fun j : ℕ ↦
        div_nonneg (g j).vol_pos.le (d j).vol_pos.le)⟩
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H := (((tendsto_const_nhds (x := ∑ i ∈ J, v i)).add
    (he.const_mul ((Fintype.card I - J.card : ℕ):ℝ))).pow 2 |>.add he).div_const 2
  rw [mul_zero,add_zero,add_zero] at H
  exact ge_of_tendsto' H fun j ↦ bound (e j) (by dsimp [e]; positivity)

#print axioms upper_volume_two

#print axioms upper_volume_one
end
end KiwiLean.P6b
