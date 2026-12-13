import KiwiLean.P6b.ReciprocalLimits

/-! The maximum over graphs really is attained, and bounds arbitrary
vertex types. Relabeling uses injections on the actual finite mesh and
the ordered nonedge set, not any assumption about grid measures. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Extremes Finset Filter
open scoped Topology Classical
noncomputable section

section Relabel
variable {V W : Type} [Fintype V] [Fintype W]

private theorem prob_comap_le (G : SimpleGraph V) (e : W ≃ V) :
    prob (G.comap e) ≤ prob G := by
  unfold prob
  rw [Fintype.card_congr e]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  refine card_le_card_of_injOn (fun p : W × W ↦ (e p.1,e p.2)) ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))

private theorem volume_comap_ge [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (e : W ≃ V) :
    gridVolume G ≤ gridVolume (G.comap e) := by
  refine le_of_tendsto_of_tendsto' (gridVolume_limit G) (gridVolume_limit (G.comap e)) ?_
  intro k
  rw [Fintype.card_congr e]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  refine card_le_card_of_injOn (fun z : V → ℕ ↦ z ∘ e) ?_ ?_
  · intro z hz
    apply mem_grid.mpr
    intro S hS
    have hc : G.IsClique (↑(S.image e) : Set V) := by
      intro x hx y hy hne
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact hS hu hv (fun he ↦ hne (congrArg e he))
    have hh := mem_grid.mp hz (S.image e) hc
    rw [sum_image e.injective.injOn] at hh
    exact hh
  · intro z _ w _ h
    funext x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact congrFun h y
end Relabel

theorem envelope_of_labels {n : ℕ} {q b : ℝ}
    (h : ∀ G : SimpleGraph (Fin n), prob G ≤ q → gridVolume G ≤ b) :
    Envelope n q b := by
  intro V fin dec inh G hcard hg
  let e : Fin n ≃ V := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hcard.symm)
  exact (volume_comap_ge G e).trans (h (G.comap e) ((prob_comap_le G e).trans hg))

def graphMaximum (n : ℕ) (q : ℝ) :=
  sSup {x : ℝ | ∃ G : SimpleGraph (Fin n), prob G ≤ q ∧ gridVolume G = x}

variable {t : ℕ}

theorem graph_attainment (ht : 1 ≤ t) :
    ∀ᶠ n in atTop,
      (∃ G : SimpleGraph (Fin n), prob G ≤ cap (pivot t) n ∧
        gridVolume G = graphMaximum n (cap (pivot t) n)) ∧
      Envelope n (cap (pivot t) n) (graphMaximum n (cap (pivot t) n)) ∧
      ((fPlus n (1-pivot t):ℝ)/n.factorial) ≤ graphMaximum n (cap (pivot t) n) := by
  obtain ⟨H,h⟩ := Scalar.exists_profile
  have hp := pivot_pos t
  have hp' := pivot_lt_one ht
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    attain h (sub_pos.mpr hp') (sub_lt_self _ hp) zero_lt_one,
    attain h hp hp' zero_lt_one] with n hn ha hb
  obtain ⟨c,e,hR,hc,_⟩ := ha.1
  obtain ⟨d,f,hS,hd,_⟩ := hb.2
  let q := cap (pivot t) n
  let P := (univ : Finset (SimpleGraph (Fin n))).filter (fun G ↦ prob G ≤ q)
  have hP : P.Nonempty := by
    by_contra hno
    have hu : Envelope n (cap (pivot t) n) (-1) :=
      envelope_of_labels (fun G hg ↦ False.elim (hno ⟨G,mem_filter.mpr ⟨mem_univ _,hg⟩⟩))
    have hbad := (realized_bounds hn hu hR).1 hc
    exact (by norm_num : (-1:ℝ) < 0).not_ge ((by positivity : 0 ≤ (e:ℝ)/n.factorial).trans hbad)
  obtain ⟨G,hG,hmax⟩ := exists_max_image P gridVolume hP
  have hg : prob G ≤ q := (mem_filter.mp hG).2
  have hm (F : SimpleGraph (Fin n)) (hf : prob F ≤ q) : gridVolume F ≤ gridVolume G :=
    hmax F (mem_filter.mpr ⟨mem_univ _,hf⟩)
  have heq : graphMaximum n (cap (pivot t) n) = gridVolume G := by
    unfold graphMaximum
    apply IsGreatest.csSup_eq
    refine ⟨⟨G,hg,rfl⟩,?_⟩
    rintro _ ⟨F,hF,rfl⟩
    exact hm F hF
  rw [heq]
  have henv := envelope_of_labels hm
  exact ⟨⟨G,hg,rfl⟩,henv,(envelope_extrema hn henv ⟨c,e,hR,hc⟩ ⟨d,f,hS,hd⟩).1⟩

theorem graph_limit (ht : 1 ≤ t) :
    Tendsto (fun n ↦ graphMaximum n (cap (pivot t) n) / leading t n) atTop (𝓝 1) := by
  obtain ⟨H,h⟩ := Scalar.exists_profile
  have hp := (reciprocal_limits ht).2.1
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ),graph_attainment ht,
      hp.eventually_const_lt ha] with n hn hmax hj
    exact hj.trans_le (div_le_div_of_nonneg_right hmax.2.2 (leading_pos t hn).le)
  · intro b hb
    have he : 0 < (b-1)/2 := by linarith
    filter_upwards [eventually_gt_atTop (0:ℕ),graph_attainment ht,sharp_envelope h ht he]
      with n hn hmax henv
    obtain ⟨G,hG,hg⟩ := hmax.1
    let : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by simpa using hn)
    have hu := henv (Fin n) G (Fintype.card_fin n) hG
    rw [hg] at hu
    exact ((div_le_iff₀ (leading_pos t hn)).mpr hu).trans_lt (by linarith)

#print axioms graph_attainment
#print axioms graph_limit
end
end KiwiLean.P6b.Reciprocal
