import KiwiLean.P6b.FloorMovement
import KiwiLean.P6b.SharpWitness

/-! Exact phase of the fixed-number floor construction along any
subsequence, for any target tending to an interior density. -/
namespace KiwiLean.P6b.Deletion
open KiwiLean.P6a KiwiLean.P6b.FloorParts Filter
open scoped Classical Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {p γ : ℝ} {N : ℕ → ℕ} {x : ℕ → ℝ}

/-- The t equal large classes have floor(N x*) vertices each, where x*
is the optimal large mass at the moving target. Its fractional part
determines the exact multiplicative loss in the construction. -/
theorem floor_phase (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hf : Tendsto (fun j ↦ Int.fract ((N j:ℝ) * largeMass t (x j))) atTop (𝓝 γ)) :
    Tendsto (fun j ↦ ((weight t (N j) (largeMass t (x j)):ℝ) / (N j).factorial) /
      normalizer (prefactor t) H ((t:ℝ)/2) (N j) (x j)) atTop
      (𝓝 ((smallMass t p / largeMass t p)^((t:ℝ)*γ))) := by
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  obtain ⟨hround,hmove⟩ := floor_movement h ht hl hu hN hx hf
  let a (j : ℕ) := largeMass t (x j)
  let b (j : ℕ) := smallMass t (x j)
  let V (j : ℕ) := Witness.Vert t (a j) (N j)
  let G (j : ℕ) : SimpleGraph (V j) := Witness.graph t (a j) (N j)
  let c (j : ℕ) : V j → Fin (t+1) := Witness.color t (a j) (N j)
  have hadj (j : ℕ) : ∀ u v, (G j).Adj u v ↔ c j u ≠ c j v :=
    Witness.graph_adj t (a j) (N j)
  have hN' : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hc : Continuous (smallMass t) := by
    unfold smallMass largeMass massGap
    fun_prop
  have hA : Tendsto a atTop (𝓝 (largeMass t p)) :=
    (largeMass_strict ht hl).hasDerivAt.continuousAt.tendsto.comp hx
  have hB : Tendsto b atTop (𝓝 (smallMass t p)) := (hc.tendsto p).comp hx
  let d := (largeMass t p - smallMass t p)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hba)
  have hdata : ∀ᶠ j in atTop, Fintype.card (V j) = N j ∧
      density (G j) = roundedDensity t (N j) (x j) ∧ EqualLarge (c j) ∧
      gridVolume (G j) = (weight t (N j) (a j):ℝ) / (N j).factorial := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      hN'.eventually (eventually_gt_atTop (((t:ℝ)+1)/d)),
      (hA.sub hB).eventually_const_lt (show d < largeMass t p-smallMass t p by
        unfold d; linarith),
      hx.eventually (lt_mem_nhds hl),hx.eventually (gt_mem_nhds hu)]
      with j hj hgt hgap h₁ h₂
    obtain ⟨hb',hba',_,hm,_⟩ := mass_equations ht h₁ h₂
    have ha' := hb'.trans hba'
    have hcard : Fintype.card (V j) = N j := Witness.order ha'.le hb'.le hm (N j)
    have hsize : (t:ℝ)+1 ≤ (N j:ℝ)*(a j-b j) :=
      ((div_lt_iff₀ hd).mp hgt).le.trans (mul_le_mul_of_nonneg_left hgap.le (Nat.cast_nonneg _))
    obtain ⟨hs,hlt⟩ := small_ordered hj hb' hba' hm hsize
    have hshape : EqualLarge (c j) := Witness.shape hs hlt
    refine ⟨hcard,Witness.density_eq ha'.le hb'.le hm hj,hshape,?_⟩
    have hpos (i : Fin (t+1)) : 0 < (colorPart (c j) i).card := by
      obtain ⟨i₀,r,s,hs',hsr,he⟩ := hshape
      rw [he]
      split
      · exact hs'
      · exact hs'.trans hsr
    rw [Chamber.complete_volume (G j) (c j) hpos (hadj j),hcard]
    have hparts (i : Fin (t+1)) : (colorPart (c j) i).card = parts t (N j) (a j) i :=
      Witness.color_card t (a j) (N j) i
    simp only [hparts,← Nat.cast_prod,parts_prod]
  have hcard : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop := by
    refine hN'.congr' ?_
    filter_upwards [hdata] with j hj
    rw [hj.1]
  have hdens : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p) :=
    hround.congr' (hdata.mono (fun _ hj ↦ hj.2.1.symm))
  have hs := complete_sharp h ht (Fintype.card_fin _) hl hu (V := V) G c
    hcard hdens (Eventually.of_forall hadj) (hdata.mono fun _ hj ↦ hj.2.2.1)
  have hlim := hs.mul hmove
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hdata,graphB_pos G H ht hl hu hcard hdens] with j hj hp
  have hnorm : graphB t H (G j) =
      normalizer (prefactor t) H ((t:ℝ)/2) (N j) (roundedDensity t (N j) (x j)) := by
    rw [graphB,hj.1,hj.2.1]
  rw [← hnorm,← mul_div_assoc,div_mul_cancel₀ _ hp.ne',hj.2.2.2]

#print axioms floor_phase
end
end KiwiLean.P6b.Deletion
