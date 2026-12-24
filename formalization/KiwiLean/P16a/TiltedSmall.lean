module

public import KiwiLean.P16a.TiltedSmallScale
public import KiwiLean.P16a.TiltedGraph

/-! Supports with at most two primes above the tilted cutoff can be
covered using a single reservoir and a pair of endpoints. -/
@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Finset Real

private lemma small_bounds {L d : ℝ} {m v R : ℕ} (hL : 10^6 ≤ L)
    (hd : 1 ≤ d) (hd' : d ≤ L/6) (hv : 0 < v) (hv' : (v:ℝ) ≤ exp (L/2))
    (hm : exp (0.505*L)/32 ≤ m) (hr : R ≤ 2*target d) :
    let ρ := exp (0.001*L)
    4*v ≤ m ∧ 2 ≤ ρ ∧ 2*(v:ℝ) < ρ^(depth d) ∧
      4*ρ*v ≤ colorBound m v 1 ∧ 16*(R:ℝ) ≤ colorBound m v 1 := by
  intro ρ
  have hp : 0 < (v:ℝ) := by positivity
  have hρ : 2 ≤ ρ := by
    unfold ρ
    linarith only [hL,add_one_le_exp (0.001*L)]
  have he : 64 * exp (0.501*L) ≤ m := by
    refine le_trans ?_ hm
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ = 2048 * exp (0.501*L) := by ring
      _ ≤ exp (0.004*L) * exp (0.501*L) := mul_le_mul_of_nonneg_right
        (by linarith only [hL,add_one_le_exp (0.004*L)]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have he' : ρ*v ≤ exp (0.501*L) := calc
    _ ≤ ρ * exp (L/2) := mul_le_mul_of_nonneg_left hv' (by linarith)
    _ = _ := by unfold ρ; rw [← exp_add]; congr 1; ring
  have hm' : 4*(v:ℝ) ≤ m := by
    linarith only [he,he',mul_le_mul_of_nonneg_right hρ hp.le,hp]
  have hc : (m:ℝ)/4 ≤ colorBound m v 1 := by
    unfold colorBound
    rw [Nat.cast_one,one_pow,mul_one,mul_one]
    refine le_min le_rfl ((le_div_iff₀ (by positivity)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨by exact_mod_cast hm',hρ,?_,le_trans ?_ hc,le_trans ?_ hc⟩
  · have hℓ : 1000 ≤ (depth d:ℝ) := le_trans (by linarith : 1000 ≤ 1000*d) (Nat.le_ceil _)
    calc
      _ ≤ exp 1 * exp (L/2) := mul_le_mul (by linarith only [add_one_le_exp 1]) hv' hp.le
        (exp_pos _).le
      _ < _ := by
        unfold ρ
        rw [← exp_add,← exp_nat_mul,exp_lt_exp]
        linarith only [hL,mul_le_mul_of_nonneg_right hℓ (by linarith : 0 ≤ L)]
  · linarith only [he,he',exp_pos (0.501*L)]
  · have h₁ : (R:ℝ) ≤ 2*(target d:ℝ) := by exact_mod_cast hr
    have h₂ := (h₁.trans (target_bounds hd).1).trans
      (exp_le_exp.mpr (by linarith : d+11000 ≤ 0.501*L))
    linarith only [he,h₂]

private lemma cover_two {v : ℕ} {S : Finset ℕ} (hv : 0 < v) (hs : S ⊆ Icc 1 v)
    (hc : S.card ≤ 2) : ∃ x y, x ∈ Icc 1 v ∧ y ∈ Icc 1 v ∧ S ⊆ {x,y} := by
  rcases le_or_gt S.card 1 with h | h
  · rcases S.eq_empty_or_nonempty with h₀ | ⟨x,hx⟩
    · exact ⟨1,1,mem_Icc.mpr ⟨le_rfl,hv⟩,mem_Icc.mpr ⟨le_rfl,hv⟩,by simp [h₀]⟩
    exact ⟨x,x,hs hx,hs hx,fun y hy => mem_insert.mpr (.inl (card_le_one.mp h y hy x hx))⟩
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    exact ⟨x,y,hs (by simp),hs (by simp),Subset.rfl⟩

/-- If at most two primes per support exceed the cutoff, put every
smaller prime into one common reservoir. The density assumption allows
all pairs to use the same color. -/
theorem small :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} (E : Finset ι) (P : ι → Finset ℕ) (d : ℝ) (R : ℕ),
      log (log n)/2 ≤ d → d ≤ log n/6 →
      exp (0.505*log n)/32 ≤ E.card → (∀ i ∈ E, P i ⊆ Nat.primesLE n.sqrt) →
      (∀ i ∈ E, ((P i).filter (fun p : ℕ => exp (d+10000) < (p:ℝ))).card ≤ 2) →
      target d ≤ R → R ≤ 2*target d →
      ∃ T ⊆ E, R < T.card ∧ (T.biUnion P).card+1 ≤ R := by
  classical
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tilted_mean,eventually_ge_atTop 1,hL.eventually_ge_atTop (10^6),
    (tendsto_log_atTop.comp hL).eventually_ge_atTop 2] with n hmean hn hl hj ι E P d R hd hd' hm hp hc hr hr'
  change 10^6 ≤ log n at hl
  change 2 ≤ log (log n) at hj
  have hd₀ : 1 ≤ d := by linarith
  have hv := Nat.sqrt_pos.mpr hn
  have hv' : (n.sqrt:ℝ) ≤ exp (log n/2) := by
    rw [exp_half,exp_log (Nat.cast_pos.mpr hn),le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le n
  obtain ⟨hb,hρ,hpow,hw,hm'⟩ := small_bounds hl hd₀ hd' hv hv' hm hr'
  let H := Nat.primesLE ⌊exp (d+10000)⌋₊
  have hH : H.card ≤ reserve d := by
    unfold H
    rw [Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_le.mp ((hmean d 3 hd (by linarith) le_rfl).2.trans (Nat.le_ceil _))
  have hs : ∀ i, ∃ x y, x ∈ Icc 1 n.sqrt ∧ y ∈ Icc 1 n.sqrt ∧
      (i ∈ E → P i ⊆ {x,y} ∪ H) := by
    intro i
    by_cases hi : i ∈ E
    · obtain ⟨x,y,hx,hy,hxy⟩ := cover_two hv (fun p h => by
        have h' := Nat.mem_primesLE.mp (hp i hi (mem_filter.mp h).1)
        exact mem_Icc.mpr ⟨h'.2.pos,h'.1⟩) (hc i hi)
      refine ⟨x,y,hx,hy,fun _ p h => ?_⟩
      rcases lt_or_ge (exp (d+10000)) (p:ℝ) with h' | h'
      · exact mem_union_left _ (hxy (mem_filter.mpr ⟨h,h'⟩))
      · exact mem_union_right _ (Nat.mem_primesLE.mpr
          ⟨Nat.le_floor h',Nat.prime_of_mem_primesLE (hp i hi h)⟩)
    exact ⟨1,1,mem_Icc.mpr ⟨le_rfl,hv⟩,mem_Icc.mpr ⟨le_rfl,hv⟩,fun h => (hi h).elim⟩
  choose x y hx hy hxy using hs
  have him (f : ι → ℕ) (hf : ∀ i, f i ∈ Icc 1 n.sqrt) : (E.image f).card ≤ n.sqrt := by
    have hh : E.image f ⊆ Icc 1 n.sqrt := image_subset_iff.mpr fun i _ => hf i
    simpa [Nat.card_Icc] using card_le_card hh
  have hcolor : (E.image (fun _ => ())).card ≤ 1 :=
    card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
  refine thin_supports_tilted_extra E x y (fun _ => ()) P (fun _ => H)
    (s := 5*reserve d) hv Nat.one_pos (him x hx) (him y hy) hcolor hb hxy
    (fun _ _ => by omega) hρ hpow hw hm' ?_ ?_
  · unfold target at hr
    rwa [← mul_assoc,show 2*5 = 10 by decide]
  · have := (target_bounds hd₀).2.2
    omega

end KiwiLean.P16a.Tilted
