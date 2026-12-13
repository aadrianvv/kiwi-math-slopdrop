module

public import KiwiLean.P16a.TiltedPieces
public import KiwiLean.P16a.TiltedSelect
public import KiwiLean.P16a.TiltedBounds
public import KiwiLean.P16a.TiltedCover
public import KiwiLean.P16a.TiltedGraph
public import KiwiLean.P16a.TiltedSmallScale

/-! Selection for supports with three or more primes above the cutoff.
A single distribution for each support size penalizes distances on the
log scale from L/r. The penalty is absorbed by the same margin that
permits grouping according to the first two primes. -/
@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Real Finset
open scoped Nat.Prime
noncomputable section

def index (x : ℕ) := ⌈log x⌉₊
def cap (n a : ℕ) := min n.sqrt (π ⌊exp a⌋₊)

private lemma cap_bound {ι : Type} {E : Finset ι} {x : ι → ℕ} {a n : ℕ}
    (hx : ∀ i ∈ E, (x i).Prime ∧ x i ≤ n.sqrt ∧ index (x i) = a) :
    (E.image x).card ≤ cap n a := by
  refine le_min ?_ ?_
  · have hs : E.image x ⊆ Icc 1 n.sqrt := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact mem_Icc.mpr ⟨(hx i hi).1.pos,(hx i hi).2.1⟩
    simpa [Nat.card_Icc] using card_le_card hs
  · rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨h,_,rfl⟩ := hx i hi
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor
      ((log_le_iff_le_exp (Nat.cast_pos.mpr h.pos)).mp (Nat.le_ceil _)),h⟩

private lemma index_bound {x n : ℕ} (hp : x.Prime) (hx : x ≤ n.sqrt) :
    (index x : ℝ) ≤ log n + 1 := by
  have he : (1:ℝ) ≤ x := by exact_mod_cast hp.pos
  exact (Nat.ceil_lt_add_one (log_nonneg he)).le.trans
    (add_le_add_left (log_le_log (by linarith) (Nat.cast_le.mpr
      (hx.trans (Nat.sqrt_le_self _)))) 1)

set_option maxHeartbeats 1600000 in
theorem large {ι : Type} :
    ∀ᶠ n : ℕ in atTop, ∀ (E : Finset ι) (P : ι → Finset ℕ) (d U : ℝ) (R : ℕ),
      let L := log n
      let J := log L
      J/2 ≤ d → d ≤ L/6 → U-J ≤ 3*√(L*d) →
      (∀ p : ℕ, 3 ≤ p → U-J ≤ L/p+((p:ℝ)-2)*d) →
      0.505*L ≤ L-U → exp (L-U)/32 ≤ E.card →
      (∀ i ∈ E, P i ⊆ Nat.primesLE n.sqrt) →
      (∀ i ∈ E, ∏ p ∈ P i, p ≤ n) →
      (∀ i ∈ E, (P i).card ≤ reserve d) →
      (∀ i ∈ E, 3 ≤ ((P i).filter (fun p : ℕ => exp (d+10000) < (p:ℝ))).card) →
      target d ≤ R → R ≤ 2*target d →
      ∃ T ⊆ E, R < T.card ∧ (T.biUnion P).card+1 ≤ R := by
  classical
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tilted_select (ι := ι),cover (ι := ι),endpoint,endpoint_size,
    (tendsto_log_atTop.comp hL).eventually_ge_atTop (10^6),hL.eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hsel hc hend hsize hJ hl hn E P d U R L J
      hd hd' hu hopt hlog he hp hm hcard h3 hR hR'
  change 10^6 ≤ J at hJ
  change 0 < L at hl
  have hd₁ : 1 ≤ d := by linarith
  choose! x y T hx hy hyx hyl hxl hsub hcut ht hcov hrest using fun i hi =>
    pieces hn hd₁ (hp i hi) (hm i hi) (hcard i hi) (h3 i hi)
  have he₀ : E.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) he))
  obtain ⟨r,a,b,F,hfe,hf,hf₁,hf₂⟩ := hsel E (fun i => (T i).card+2)
    (fun i => index (x i)) (fun i => index (y i)) he₀ (fun i hi =>
      ⟨(hrest i hi).2.1,index_bound (hx i hi) (hxl i hi),
        index_bound (hy i hi) ((hyx i hi).trans (hxl i hi))⟩)
  have hfp : (0:ℝ) < F.card := lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.mpr (card_pos.mpr he₀)) (exp_pos _)) hf₁
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hfp)
  have hs (j) (hj : j ∈ F) : 3 ≤ r ∧ 0 ≤ cost L d a b r ∧
      exp (-cost L d a b r) ≤ ∏ p ∈ T j, weight L d r p := by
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
  obtain ⟨G,hgf,hg,k,hk,hk',c,tail,hc₁,hc₂⟩ :=
    hc d r hd (by change d ≤ L; linarith) hr F T (exp (-cost L d a b r))
      (fun j hj p hpp => by
        have hpp' := Nat.mem_primesLE.mp (hp j (hfe hj) (hsub j (hfe hj) hpp))
        exact Nat.mem_primesLE.mpr ⟨hpp'.1.trans (Nat.sqrt_le_self n),hpp'.2⟩)
      (fun j hj => hcut j (hfe hj)) (fun j hj => ht j (hfe hj))
      (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr (hs i hi).2.1))
      (fun j hj => (hs j hj).2.2)
  have hg' : (F.card:ℝ) ≤ 2*(G.card:ℝ) := by exact_mod_cast hg
  have hga : (G.image x).card ≤ cap n a := cap_bound fun j hj =>
    ⟨hx j (hfe (hgf hj)),hxl j (hfe (hgf hj)),(hf j (hgf hj)).2.1⟩
  have hgb : (G.image y).card ≤ cap n b := cap_bound fun j hj =>
    ⟨hy j (hfe (hgf hj)),(hyx j (hfe (hgf hj))).trans (hxl j (hfe (hgf hj))),
      (hf j (hgf hj)).2.2⟩
  have hv : 0 < cap n a := (card_pos.mpr
    (Finset.Nonempty.image (f := x) (show G.Nonempty by
      exact card_pos.mp (by have := Nat.cast_pos.mp hfp; omega)))).trans_le hga
  have hgn := hsize G.card (π ⌊exp a⌋₊)
    ((mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
      (exp_le_exp.mpr hlog) (by norm_num)).trans he) (exp_pos _).le).trans (hf₁.trans hg'))
  have hc' (j : ℕ) (hj : J/2 ≤ (j:ℝ)) : (cap n j:ℝ) ≤ 10*exp j/j :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (hend j hj)
  obtain ⟨h₁,h₂,h₃⟩ := target_bounds hd₁
  obtain ⟨hρ,hpow,hw,hgain⟩ := bounds (r := r) hJ (exp_log hl).symm hd hd' hu hopt hr ha hb hk hv
    (hc' a (by linarith)) (hc' b (by linarith))
    ((Nat.cast_le.mpr hR').trans (by push_cast; exact h₁))
    (Nat.le_ceil (1000*d)) ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
      (hf₂.trans hg')) hk'
  obtain ⟨Z,hzg,hz,hzc⟩ := thin_supports_tilted_extra G x y c P tail hv hk hga hgb
    (card_le_univ _ |>.trans_eq (Fintype.card_fin _)) hgn
    (fun j hj => (hcov j (hfe (hgf hj))).trans
      (union_subset_union (Subset.refl _) (hc₂ j hj)))
    (fun j _ => hc₁ j) hρ hpow hw hgain
    (by change 100*(depth d+1)*(2*(5*reserve d)+1) ≤ R
        convert hR using 1; unfold target; ring)
    (by change 10*(depth d+1) ≤ 2*(5*reserve d)+1; omega)
  exact ⟨Z,hzg.trans (hgf.trans hfe),hz,hzc⟩

end
end KiwiLean.P16a.Tilted
