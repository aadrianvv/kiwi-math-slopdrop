import KiwiLean.P5a.RecordGrowth
import KiwiLean.P5a.RecordIndex

/-! The sign-only selector: ordered up crossings, enough slots in
expectation, and a pointwise backward test for every proposal. -/
namespace KiwiLean.P5a.Replay
open Finset Filter Crossing.Dual Crossing.Dual.Launch
noncomputable section

theorem ordered_rows {N W B K b : ℕ} {R d c A : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hb : b ≤ B)
    (hc : c*(W:ℝ)*B ≤ av N (fun w ↦ (value b K W A w:ℝ))) :
    OrderedRows N W B R d c (25+8*A) := by
  choose S f hs hv using (fun w : Fin N → Bool ↦ attain b K W A (chrono w))
  let rev (i : ℕ) := N-1-i
  have hi {w : Fin N → Bool} {i : ℕ} (h : i ∈ S w) : i < N := by
    simpa using ((hs w).1.good i h).1
  have inv {i : ℕ} (h : i < N) : rev (rev i) = i := by unfold rev; omega
  have hc' (w : Fin N → Bool) : ((S w).image rev).card = (S w).card := by
    apply card_image_of_injOn
    intro i hi' j hj' he
    exact (inv (hi hi')).symm.trans ((congrArg rev he).trans (inv (hi hj')))
  refine ⟨fun w ↦ (S w).image rev,fun w k ↦ f w (rev k),?_,?_⟩
  · rw [av_chrono] at hc
    simpa only [hc',hv] using hc
  intro w
  refine ⟨by rw [hc']; exact (hs w).2.1.trans (Nat.mul_le_mul_left _ hb),?_⟩
  intro k hk
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hk
  have hrow := (hs w).1
  have hil := hi hi'
  have hk' : rev i < N := by unfold rev; omega
  obtain ⟨_,hsign,hlocal⟩ := hrow.good i hi'
  rw [chrono_get w hil] at hsign
  refine ⟨hk',Option.some.inj hsign,?_,?_,?_⟩
  · have hg := (hs w).2.2 i hi'
    rw [history w hil] at hg hlocal
    exact control_slot hR hk' hA (by positivity) hg hlocal d
  · change f w (rev (rev i)) < B
    rw [inv hil]
    exact (hrow.small i hi').trans_le hb
  intro l hl hlt
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hl
  have hjl := hi hj'
  have hij : i < j := by unfold rev at hlt; omega
  change (site R N (expand w) (rev i + 1) = site R N (expand w) (rev j + 1) ∧
      f w (rev (rev i)) < f w (rev (rev j))) ∨
    site R N (expand w) (rev i + 1) + R ≤ site R N (expand w) (rev j + 1)
  rw [inv hil,inv hjl]
  unfold rev
  rw [chrono_site w hil,chrono_site w hjl]
  have ho := hrow.order i hi' j hj' hij
  simp only [Before,loc,zero_add] at ho
  rcases ho with ⟨he,hf⟩|hh
  · exact Or.inl ⟨by rw [he],hf⟩
  right
  have hm : (height true ((chrono w).take i) : ℝ) + 1 ≤ height true ((chrono w).take j) := by
    exact_mod_cast (show height true ((chrono w).take i) + 1 ≤ height true ((chrono w).take j)
      by omega)
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hm hR.le

theorem selector : HasRows := by
  obtain ⟨L,c,A,hL,hc,hA,he⟩ := certified_growth
  refine ⟨L,c,25+8*A,hL,hc,by positivity,?_⟩
  filter_upwards [he] with h hh
  intro B hB hm hu R d hR
  obtain ⟨b,hb,hf⟩ := hh B hB hm hu
  exact ordered_rows (b := b) (A := A) (K := 4*h)
    (zero_lt_one.trans_le hR) hA hb (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hf)

#print axioms ordered_rows
#print axioms selector
end
end KiwiLean.P5a.Replay
