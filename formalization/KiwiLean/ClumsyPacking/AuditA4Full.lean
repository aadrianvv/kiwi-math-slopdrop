import KiwiLean.ClumsyPacking.AuditA4Witness

namespace KiwiLean.AuditA4
open Filter

theorem ellMod_eq_Q (k : ℕ) : ellMod (armA k) (armB k)=paletteQ k := by
  unfold ellMod halfQ paletteQ
  ring

theorem ell_occupied_square_le {k : ℕ} (hk : 0<k) (n : ℕ) :
    (occupiedSquare (singlePalette hk) (ellPacking k) n).card≤n*(n/paletteQ k+1)*k := by
  classical
  let Q := ellMod (armA k) (armB k)
  let A := occupiedSquare (singlePalette hk) (ellPacking k) n
  let B := Fin n × Fin (n/Q+1) × ↥(occupiedCodes k)
  have bounds (p : ↥A) :
      (0≤p.val.1 ∧ p.val.1<(n:ℤ)) ∧ (0≤p.val.2 ∧ p.val.2<(n:ℤ)) := by
    simpa using mem_square.mp (Finset.mem_filter.mp p.prop).1
  let f (p : ↥A) : B :=
    (⟨p.val.2.toNat,by have H := (bounds p).2; omega⟩,
      ⟨p.val.1.toNat/Q, Nat.lt_succ_iff.mpr (Nat.div_le_div_right (by have H := (bounds p).1; omega))⟩,
      ⟨codeK (k:=k) p.val, (ell_occupied_iff hk p.val).mp (Finset.mem_filter.mp p.prop).2⟩)
  have hf : Function.Injective f := by
    intro p q he
    have H₁ := congrArg (fun z : B => z.1.val) he
    have H₂ := congrArg (fun z : B => z.2.1.val) he
    have H₃ := congrArg (fun z : B => z.2.2.val) he
    change p.val.2.toNat=q.val.2.toNat at H₁
    change p.val.1.toNat/Q=q.val.1.toNat/Q at H₂
    change codeK (k:=k) p.val=codeK (k:=k) q.val at H₃
    have hy : p.val.2=q.val.2 := by have H := bounds p; have J := bounds q; omega
    change ((p.val.1-((armA k:ℤ)+1)*p.val.2:ℤ):ZMod Q)=
      ((q.val.1-((armA k:ℤ)+1)*q.val.2:ℤ):ZMod Q) at H₃
    rw [Int.cast_sub,Int.cast_sub,hy] at H₃
    have Hx : (p.val.1:ZMod Q)=(q.val.1:ZMod Q) := sub_left_inj.mp H₃
    have Hp := Int.toNat_of_nonneg (bounds p).1.1
    have Hq := Int.toNat_of_nonneg (bounds q).1.1
    rw [←Hp,←Hq,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_eq_natCast_iff'] at Hx
    apply Subtype.ext
    apply Prod.ext _ hy
    have J := Nat.mod_add_div p.val.1.toNat Q
    have K := Nat.mod_add_div q.val.1.toNat Q
    rw [Hx,H₂] at J
    omega
  have H := Fintype.card_le_of_injective f hf
  simp only [B,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,occupiedCodes_card hk,
    Q,ellMod_eq_Q] at H
  simpa [A,mul_assoc] using H

theorem ell_density_upper {k : ℕ} (hk : 0<k) {n : ℕ} (hn : 0<n) :
    ((occupiedSquare (singlePalette hk) (ellPacking k) n).card:ℝ)/(n:ℝ)^2≤
      (k:ℝ)/paletteQ k+(k:ℝ)/n := by
  have H := ell_occupied_square_le hk n
  have Hn : (0:ℝ)<n := by exact_mod_cast hn
  have HQ : (0:ℝ)<paletteQ k := by exact_mod_cast paletteQ_pos k
  have HD : ((n/paletteQ k:ℕ):ℝ)≤(n:ℝ)/(paletteQ k:ℝ) := by
    apply (le_div_iff₀ HQ).mpr
    exact_mod_cast Nat.div_mul_le_self n (paletteQ k)
  have HK : 0≤(k:ℝ) := by positivity
  calc
    _ ≤ (n:ℝ)*(((n/paletteQ k:ℕ):ℝ)+1)*k/(n:ℝ)^2 := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
    _ ≤ (n:ℝ)*((n:ℝ)/paletteQ k+1)*k/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left HD 1) Hn.le) HK) (by positivity)
    _ = _ := by field_simp

theorem ell_density_tendsto {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ => ((occupiedSquare (singlePalette hk) (ellPacking k) n).card:ℝ)/(n:ℝ)^2)
      atTop (nhds ((k:ℝ)/paletteQ k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt ((k:ℝ)/ε)
  obtain ⟨s,hs⟩ := eventually_atTop.mp
    (planar_density_lower (singlePalette hk) (ellPacking k) hk (ell_packing hk) (ell_maximal hk) (ε/2) (by positivity))
  refine ⟨max s (m+1),?_⟩
  intro n hn
  have hnP : 0<n := by omega
  have hl := hs n (by omega)
  have hu := ell_density_upper hk hnP
  have hN : (m:ℝ)<n := by exact_mod_cast (show m<n by omega)
  have hm' : (k:ℝ)/n<ε := by
    apply (div_lt_iff₀ (show (0:ℝ)<n by exact_mod_cast hnP)).mpr
    have H := (div_lt_iff₀ hε).mp hm
    nlinarith [mul_lt_mul_of_pos_right hN hε]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Sharp through all positive areas: the universal lower square density bound
holds for every finite connected palette, and a single L attains an actual
density limit of that value. -/
theorem connected_palette_sharp_density {k : ℕ} (hk : 0<k) :
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (C : ι → Shape k) (P : Set (ι×Point)),
      infinitePacking C P → infiniteMaximal C P →
      ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
        (k:ℝ)/(k^2-armA k^2-armB k^2:ℕ)-ε ≤ ((occupiedSquare C P n).card:ℝ)/(n:ℝ)^2) ∧
    ∃ (C : Unit → Shape k) (P : Set (Unit×Point)),
      infinitePacking C P ∧ infiniteMaximal C P ∧
      Tendsto (fun n : ℕ => ((occupiedSquare C P n).card:ℝ)/(n:ℝ)^2)
        atTop (nhds ((k:ℝ)/(k^2-armA k^2-armB k^2:ℕ))) := by
  rw [←paletteQ_form hk]
  exact ⟨fun _ _ _ C P hp hm => planar_density_lower C P hk hp hm,
    ⟨singlePalette hk,ellPacking k,ell_packing hk,ell_maximal hk,ell_density_tendsto hk⟩⟩

#print axioms connected_palette_sharp_density
end KiwiLean.AuditA4
