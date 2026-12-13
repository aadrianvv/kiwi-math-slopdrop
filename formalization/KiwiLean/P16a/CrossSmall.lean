module

public import KiwiLean.P16a.CrossCover
public import KiwiLean.P16a.CrossGraph

/-! The direct graph case of crossover thinning, with a single
dummy vertex for missing endpoints. -/

@[expose] public section
namespace KiwiLean.P16a.Cross
open Finset Filter Real Bicycle
open scoped Nat.Prime

private lemma endpoints {X : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Nat.primesLE X) (hc : S.card ≤ 2) :
    ∃ x y, x ∈ insert 1 (Nat.primesLE X) ∧ y ∈ insert 1 (Nat.primesLE X) ∧ S ⊆ {x,y} := by
  rcases le_or_gt S.card 1 with h | h
  · rcases S.eq_empty_or_nonempty with h₀ | ⟨x,hx⟩
    · exact ⟨1,1,mem_insert_self ..,mem_insert_self ..,by simp [h₀]⟩
    exact ⟨x,x,mem_insert_of_mem (hs hx),mem_insert_of_mem (hs hx),
      fun y hy => mem_insert.mpr (.inl (card_le_one.mp h y hy x hx))⟩
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    exact ⟨x,y,mem_insert_of_mem (hs (by simp)),mem_insert_of_mem (hs (by simp)),Subset.rfl⟩

/-- Reserve the primes below the cutoff and apply the forest estimate
to the remaining endpoints. We ask for twice the target surplus to
allow a subsequent lift of paired labels. -/
theorem small :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [DecidableEq ι] (E : Finset ι) (P : ι → Finset ℕ)
      (X t : ℕ) (d D : ℝ),
      let L := log n
      let M := Tilted.reserve d
      L/10 ≤ d → d ≤ L/3 → 10^10*M ≤ t → π X ≤ t/10^12 →
      (t:ℝ)/10^7 ≤ E.card → E.card ≤ t → log (2+(t:ℝ)/M) ≤ 10*D →
      (∀ j ∈ E, P j ⊆ Nat.primesLE X) →
      (∀ j ∈ E, ((P j).filter (fun p : ℕ => exp (d+10000) < (p:ℝ))).card ≤ 2) →
      ∃ A ⊆ E, (A.biUnion P).card+2*M ≤ A.card ∧ (A.card:ℝ) ≤ 10^8*M*D := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [cross_prime_count,hL.eventually_gt_atTop 0] with n hπ hl ι _ E P X t d D
  intro L M hd hd' hM hX he he' hlog hp hc
  change 0 < L at hl
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hm : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have he₀ : t ≤ E.card*10^7 := by
    exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℝ) < 10^7)).mp he
  have hX' := (Nat.le_div_iff_mul_le (by decide : 0 < 10^12)).mp hX
  let T := Nat.primesLE ⌊exp (d+10000)⌋₊
  have ht : T.card ≤ M := (Nat.primesLE_card_eq_primeCounting _).le.trans (hπ d hd hd')
  let V := insert 1 (Nat.primesLE X)
  have hv : V.card ≤ E.card/2 := by
    have := (card_insert_le 1 (Nat.primesLE X)).trans_eq
      (congrArg (· + 1) (Nat.primesLE_card_eq_primeCounting X))
    unfold V
    omega
  have hs : ∀ i ∈ E, ∃ x y, x ∈ V ∧ y ∈ V ∧ P i ⊆ {x,y} ∪ T := by
    intro i hi
    obtain ⟨x,y,hx,hy,hxy⟩ := endpoints ((filter_subset _ _).trans (hp i hi)) (hc i hi)
    refine ⟨x,y,hx,hy,fun p h => ?_⟩
    rcases lt_or_ge (exp (d+10000)) (p:ℝ) with h' | h'
    · exact mem_union_left _ (hxy (mem_filter.mpr ⟨h,h'⟩))
    · exact mem_union_right _ (Nat.mem_primesLE.mpr
        ⟨Nat.le_floor h',Nat.prime_of_mem_primesLE (hp i hi h)⟩)
  choose! x y hx hy hxy using hs
  have hv' : (vertices x y E).card ≤ E.card/2 := by
    refine le_trans (card_le_card ?_) hv
    exact union_subset (image_subset_iff.mpr hx) (image_subset_iff.mpr hy)
  obtain ⟨A,ha,hgain,hsize⟩ :=
    cross_uncolored E x y P T (S := 2*M) hxy (by omega) (by omega) hv' (by omega)
  have hlog' : log (2+(E.card:ℝ)/(2*M)) ≤ 10*D := by
    refine le_trans (log_le_log (by positivity) ?_) hlog
    exact add_le_add_right (div_le_div₀ (by positivity) (Nat.cast_le.mpr he')
      (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) M])) _
  have hD : 0 ≤ D := by
    have := log_nonneg (by linarith [show 0 ≤ (t:ℝ)/M by positivity] : 1 ≤ 2+(t:ℝ)/M)
    linarith
  refine ⟨A,ha,hgain,hsize.trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) M),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hD]

end KiwiLean.P16a.Cross
