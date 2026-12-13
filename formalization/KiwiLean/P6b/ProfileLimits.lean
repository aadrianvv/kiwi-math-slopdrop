import KiwiLean.P6b.ProfileEnvelope
import KiwiLean.P6b.ProfileLower
import KiwiLean.P6b.ReciprocalMaximum

/-! Three-or-more-class lattice formula for the original two extension
extrema and the maximum clique-body volume. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Extremes Finset Filter
open scoped Classical Topology
noncomputable section

def profileScale (t : ℕ) (H : ℝ → ℝ) (p : ℝ) (n : ℕ) :=
  movingB t H p n * profileMax t p n

variable {H : ℝ → ℝ} {p ε : ℝ} {t : ℕ}

/-- The supremum over labeled graphs is an actual maximum; its
envelope applies to arbitrary vertex types by relabeling. -/
theorem profile_attainment (h : Scalar.Profile H) (hp : 0 < p) (hp' : p < 1) :
    ∀ᶠ n in atTop,
      (∃ G : SimpleGraph (Fin n), prob G ≤ cap p n ∧
        gridVolume G = Reciprocal.graphMaximum n (cap p n)) ∧
      ((fPlus n (1-p):ℝ)/n.factorial) ≤ Reciprocal.graphMaximum n (cap p n) ∧
      1 ≤ (fMinus n p:ℝ)*Reciprocal.graphMaximum n (cap p n) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    attain h (sub_pos.mpr hp') (sub_lt_self _ hp) zero_lt_one,
    attain h hp hp' zero_lt_one] with n hn ha hb
  obtain ⟨c,e,hR,hc,_⟩ := ha.1
  obtain ⟨d,f,hS,hd,_⟩ := hb.2
  let P := (univ : Finset (SimpleGraph (Fin n))).filter (fun G ↦ prob G ≤ cap p n)
  have hP : P.Nonempty := by
    by_contra hno
    have hu : Envelope n (cap p n) (-1) := Reciprocal.envelope_of_labels
      (fun G hg ↦ False.elim (hno ⟨G,mem_filter.mpr ⟨mem_univ _,hg⟩⟩))
    have hbad := (realized_bounds hn hu hR).1 hc
    exact (by norm_num : (-1:ℝ) < 0).not_ge ((by positivity : 0 ≤ (e:ℝ)/n.factorial).trans hbad)
  obtain ⟨G,hG,hmax⟩ := exists_max_image P gridVolume hP
  have hg : prob G ≤ cap p n := (mem_filter.mp hG).2
  have hm (F : SimpleGraph (Fin n)) (hf : prob F ≤ cap p n) : gridVolume F ≤ gridVolume G :=
    hmax F (mem_filter.mpr ⟨mem_univ _,hf⟩)
  have heq : Reciprocal.graphMaximum n (cap p n) = gridVolume G := by
    unfold Reciprocal.graphMaximum
    apply IsGreatest.csSup_eq
    refine ⟨⟨G,hg,rfl⟩,?_⟩
    rintro _ ⟨F,hF,rfl⟩
    exact hm F hF
  rw [heq]
  exact ⟨⟨G,hg,rfl⟩,envelope_extrema hn (Reciprocal.envelope_of_labels hm)
    ⟨c,e,hR,hc⟩ ⟨d,f,hS,hd⟩⟩

theorem profile_sandwich (h : Scalar.Profile H) (ht : 2 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      1-ε ≤ ((fPlus n (1-p):ℝ)/n.factorial)/profileScale t H p n ∧
      ((fPlus n (1-p):ℝ)/n.factorial)/profileScale t H p n ≤
        Reciprocal.graphMaximum n (cap p n)/profileScale t H p n ∧
      Reciprocal.graphMaximum n (cap p n)/profileScale t H p n ≤ 1+ε ∧
      1-ε ≤ (fMinus n p:ℝ)*profileScale t H p n ∧ (fMinus n p:ℝ)*profileScale t H p n ≤ 1+ε := by
  have ht' : 1 ≤ t := by omega
  obtain ⟨hp,hp'⟩ := branch_range ht' hl hu
  filter_upwards [eventually_gt_atTop (0:ℕ), profile_attainment h hp hp',
    profile_graph_envelope h ht' hl hu hε, profile_lower h ht hl hu hε,
    movingB_pos H ht' hl hu, profileMax_lower ht' hl hu] with n hn ha henv hlower hB hM
  have hm := (Real.exp_pos _).trans_le hM
  have hS : 0 < profileScale t H p n := mul_pos hB hm
  let _ : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by simpa using hn)
  obtain ⟨G,hG,hg⟩ := ha.1
  have htop : Reciprocal.graphMaximum n (cap p n) ≤ (1+ε)*profileScale t H p n := by
    rw [← hg,profileScale]
    exact (henv (Fin n) G (Fintype.card_fin n) hG).trans_eq (by ring)
  refine ⟨?_,div_le_div_of_nonneg_right ha.2.1 hS.le,(div_le_iff₀ hS).mpr htop,?_,?_⟩
  · rw [le_div_iff₀ hS,profileScale]
    exact (show (1-ε)*(movingB t H p n*profileMax t p n) =
      (1-ε)*profileMax t p n*movingB t H p n by ring).trans_le ((le_div_iff₀ hB).mp hlower.1)
  · have hh := ha.2.2.trans (mul_le_mul_of_nonneg_left htop
      (Nat.cast_nonneg (α := ℝ) (fMinus n p)))
    have he : 0 < 1+ε := by positivity
    calc
      1-ε ≤ 1/(1+ε) := by rw [le_div_iff₀ he]; nlinarith [sq_nonneg ε]
      _ ≤ _ := by rw [div_le_iff₀ he]; linarith only [hh]
  · rw [profileScale,← mul_assoc]
    exact hlower.2

private theorem squeeze_one {f : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1-ε ≤ f n ∧ f n ≤ 1+ε) :
    Tendsto f atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [h ((1-a)/2) (by linarith)] with n hn
    linarith only [ha,hn.1]
  · intro b hb
    filter_upwards [h ((b-1)/2) (by linarith)] with n hn
    linarith only [hb,hn.2]

theorem profile_limits (h : Scalar.Profile H) (ht : 2 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    Tendsto (fun n ↦ ((fPlus n (1-p):ℝ)/n.factorial)/profileScale t H p n) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (fMinus n p:ℝ)*profileScale t H p n) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ Reciprocal.graphMaximum n (cap p n)/profileScale t H p n) atTop (𝓝 1) := by
  have hh := fun {ε : ℝ} (hε : 0 < ε) ↦ profile_sandwich h ht hl hu hε
  refine ⟨squeeze_one ?_,squeeze_one ?_,squeeze_one ?_⟩
  · exact fun _ hε ↦ (hh hε).mono fun _ hn ↦ ⟨hn.1,hn.2.1.trans hn.2.2.1⟩
  · exact fun _ hε ↦ (hh hε).mono fun _ hn ↦ hn.2.2.2
  · exact fun _ hε ↦ (hh hε).mono fun _ hn ↦ ⟨hn.1.trans hn.2.1,hn.2.2.1⟩

#print axioms profile_attainment
#print axioms profile_sandwich
#print axioms profile_limits
end
end KiwiLean.P6b.Spread
