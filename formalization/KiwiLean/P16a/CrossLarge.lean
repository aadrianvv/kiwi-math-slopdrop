module
public import KiwiLean.P16a.CrossPieces
public import KiwiLean.P16a.CrossSelect
public import KiwiLean.P16a.CrossCover
public import KiwiLean.P16a.CrossBounds
public import KiwiLean.P16a.CrossGraph
public import KiwiLean.P16a.TiltedBounds

@[expose] public section
namespace KiwiLean.P16a.Cross
open Filter Real Finset
open scoped Nat.Prime
noncomputable section

def index (x : ℕ) := ⌈log x⌉₊
def cap (a : ℕ) := π ⌊exp a⌋₊

private lemma cap_bound {ι : Type} {E : Finset ι} {x : ι → ℕ} {a : ℕ}
    (hx : ∀ i ∈ E, (x i).Prime ∧ index (x i) = a) :
    (E.image x).card ≤ cap a := by
  unfold cap
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨h,rfl⟩ := hx i hi
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor
    ((log_le_iff_le_exp (Nat.cast_pos.mpr h.pos)).mp (Nat.le_ceil _)),h⟩

set_option maxHeartbeats 1600000 in
theorem large :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [DecidableEq ι] (E : Finset ι) (P : ι → Finset ℕ) (D d L' : ℝ),
      let L := log n
      let J := log L
      let M := Tilted.reserve d
      10^8 ≤ D → D ≤ 0.18*L → L/3-1.25*D ≤ d → d ≤ L/3-D →
      L/2 ≤ L' → L' ≤ 2*L →
      exp (L/3+D-J)/10^7 ≤ E.card → log (2+(E.card:ℝ)/M) ≤ 10*D →
      (∀ i ∈ E, P i ⊆ Nat.primesLE n) →
      (∀ i ∈ E, let Q := (P i).filter (fun p : ℕ => exp (d+10000) < (p:ℝ))
        3 ≤ Q.card ∧ (∀ p ∈ Q, log p ≤ L/3+0.8*D) ∧ Valid L D d L' Q) →
      ∃ T ⊆ E, (T.biUnion P).card+2*M ≤ T.card ∧ (T.card:ℝ) ≤ 10^8*M*D := by
  filter_upwards [cross_cover,Tilted.endpoint,cross_interval] with n hc hend hint ι _ E P D d L' L J M
    hD hDL hd hd' hL' hL'' he hM hp hQ
  have hd₁ : L/10 ≤ d := by linarith
  have hd₂ : d ≤ L/3 := by linarith
  have hdp : 0 < d := by linarith
  have hmp : 0 < M := Nat.ceil_pos.mpr (by positivity)
  choose! x y T hx hy hyx hyl hxl hsub hcut ht hcov hrest using fun i hi =>
    pieces hD hDL (hp i hi) (hQ i hi).1 (hQ i hi).2.1 (hQ i hi).2.2
  have he₀ : E.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) he))
  have hi₀ (i) (hi : i ∈ E) : d+10000 ≤ (index (y i):ℝ) :=
    ((le_log_iff_exp_le (Nat.cast_pos.mpr (hy i hi).pos)).mpr (hyl i hi).le).trans (Nat.le_ceil _)
  have hi₁ (i) (hi : i ∈ E) : (index (y i):ℝ) ≤ index (x i) :=
    Nat.cast_le.mpr (Nat.ceil_mono (log_le_log
      (Nat.cast_pos.mpr (hy i hi).pos) (Nat.cast_le.mpr (hyx i hi))))
  have hi₂ (i) (hi : i ∈ E) : (index (x i):ℝ) ≤ L/3+0.8*D+1 :=
    (Nat.ceil_lt_add_one (log_nonneg (by exact_mod_cast (hx i hi).pos : (1:ℝ) ≤ x i))).le.trans
      (add_le_add_left (hxl i hi) 1)
  obtain ⟨r,a,b,F,hfe,hf,hf₁,hf₂⟩ := cross_select (L := L) hD
    (fun r => ref L L' r/r) E (fun i => (T i).card+2)
    (fun i => index (x i)) (fun i => index (y i)) he₀ (fun i hi =>
      ⟨(hrest i hi).2.1,by linarith [hi₀ i hi,hi₁ i hi],hi₂ i hi,by linarith [hi₀ i hi],
        (hi₁ i hi).trans (hi₂ i hi)⟩)
  have hfp : (0:ℝ) < F.card := lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.mpr (card_pos.mpr he₀)) (exp_pos _)) hf₁
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hfp)
  have hs (j) (hj : j ∈ F) : 3 ≤ r ∧ 0 ≤ cost L D L' a b r ∧
      exp (-cost L D L' a b r) ≤ ∏ p ∈ T j, Tilted.weight (ref L L' r) d r p := by
    obtain ⟨rfl,rfl,rfl⟩ := hf j hj
    exact ⟨(hrest j (hfe hj)).1,(hrest j (hfe hj)).2.2⟩
  have hr := (hs i hi).1
  have hb : d+10000 ≤ (b:ℝ) := by
    rw [← (hf i hi).2.2]
    exact (le_log_iff_exp_le (Nat.cast_pos.mpr (hy i (hfe hi)).pos)).mpr
      (hyl i (hfe hi)).le |>.trans (Nat.le_ceil _)
  have ha : (b:ℝ) ≤ a := by
    rw [← (hf i hi).2.2,← (hf i hi).2.1]
    exact Nat.cast_le.mpr (Nat.ceil_mono (log_le_log
      (Nat.cast_pos.mpr (hy i (hfe hi)).pos) (Nat.cast_le.mpr (hyx i (hfe hi)))))
  have hr' : r ≤ 20 := (hf i hi).1 ▸ (hrest i (hfe hi)).2.1
  have ha₁ : (a:ℝ) ≤ L/3+0.8*D+1 := by rw [← (hf i hi).2.1]; exact hi₂ i (hfe hi)
  have hv₁ : L/2 ≤ ref L L' r := by unfold ref; split <;> linarith
  have hv₂ : ref L L' r ≤ 2*L := by unfold ref; split <;> linarith
  obtain ⟨G,hgf,hg,k,hk,hk',c,tail,hc₁,hc₂⟩ :=
    hc d (ref L L' r) r hd₁ hd₂ hv₁ hv₂ hr hr' F T (exp (-cost L D L' a b r))
      (fun j hj => (hsub j (hfe hj)).trans (hp j (hfe hj)))
      (fun j hj => hcut j (hfe hj)) (fun j hj => ht j (hfe hj))
      (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr (hs i hi).2.1))
      (fun j hj => (hs j hj).2.2)
  have hg' : (F.card:ℝ) ≤ 2*(G.card:ℝ) := by exact_mod_cast hg
  have hga : (G.image x).card ≤ cap a := cap_bound fun j hj =>
    ⟨hx j (hfe (hgf hj)),(hf j (hgf hj)).2.1⟩
  have hgb : (G.image y).card ≤ cap b := cap_bound fun j hj =>
    ⟨hy j (hfe (hgf hj)),(hf j (hgf hj)).2.2⟩
  have hv : 0 < cap a := (card_pos.mpr
    (Finset.Nonempty.image (f := x) (show G.Nonempty by
      exact card_pos.mp (by have := Nat.cast_pos.mp hfp; omega)))).trans_le hga
  have hj : J/2 ≤ d := (hint d hd₁ hd₂).1
  obtain ⟨hn,hw⟩ := bounds (r := r) rfl hD hDL hd hd' hr' ha hb ha₁ hk hv
    (hend a (by change J/2 ≤ _; linarith)) (hend b (by change J/2 ≤ _; linarith)) hk'
    ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans (hf₂.trans hg'))
    ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans (hf₁.trans hg'))
  obtain ⟨Z,hzg,hz,hzc⟩ := cross_colored G x y c P tail hv hk hga hgb
    (card_le_univ _ |>.trans_eq (Fintype.card_fin _)) hn
    (fun j hj => (hcov j (hfe (hgf hj))).trans (union_subset_union (Subset.refl _) (hc₂ j hj)))
    (by omega : 0 < 2*M) (fun j _ => (hc₁ j).trans (Nat.mul_le_mul_left 5 (by omega))) hw
  refine ⟨Z,hzg.trans (hgf.trans hfe),hz,hzc.trans ?_⟩
  have hh : log (2+(G.card:ℝ)/(2*M:ℕ)) ≤ 10*D := by
    refine le_trans (log_le_log (by positivity) (add_le_add_right ?_ _)) hM
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hgf.trans hfe))) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hmp) (Nat.cast_le.mpr (by omega))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (10:ℝ)^6*((2*M:ℕ):ℝ))).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (by linarith : 0 ≤ D)]

end
end KiwiLean.P16a.Cross
