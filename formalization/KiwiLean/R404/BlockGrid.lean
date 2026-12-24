import KiwiLean.R404.BlockSquare
import KiwiLean.R404.BlockUniform

/-! Sum over every possible centre of a pivotal block. The lower
bound gains the square of the block radius because each translate
of the block mesh covers the same two crossing strips. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm RectPivotal
open scoped Classical

def zone (r d : ℕ) : Finset Site :=
  let X := Finset.Icc ((r:ℤ)-d) (3*(r:ℤ)+d)
  X ×ˢ X

def blockMass (p : Icc (0:ℝ) 1) (r t : ℕ) (z : Site) :=
  (siteLaw p).real (blockPivot (horizontalRect 0 0 (4*r) (4*r)) (boxAround z t))

def blockSum (p : Icc (0:ℝ) 1) (r t d : ℕ) :=
  ∑ z ∈ zone r d, blockMass p r t z

def residue (t : ℕ) (x : Site) : Site := (x.1 % (t:ℤ), x.2 % (t:ℤ))

def residues (t : ℕ) : Finset Site :=
  let X := Finset.Ico (0:ℤ) t
  X ×ˢ X

private theorem residue_line {j x : ℤ} {r t : ℕ} (tp : 0 < t)
    (hj : 0 ≤ j ∧ j < t) (hx : (r:ℤ) ≤ x ∧ x ≤ (r:ℤ)+2*r) :
    ∃ a : ℤ, ((r:ℤ)-t ≤ a ∧ a ≤ 3*(r:ℤ)+t) ∧ a%(t:ℤ) = j ∧ (x-a).natAbs ≤ t := by
  let T : ℤ := t
  have pos : 0 < T := by unfold T; exact_mod_cast tp
  have lo := Int.emod_nonneg (x-j) pos.ne'
  have hi := Int.emod_lt_of_pos (x-j) pos
  refine ⟨j + T * ((x-j)/T),?_,?_,?_⟩
  · have := Int.emod_add_mul_ediv (x-j) T
    dsimp [T] at *
    omega
  · rw [show (t:ℤ) = T from rfl,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hj.1 hj.2
  have := Int.emod_add_mul_ediv (x-j) T
  dsimp [T] at *
  omega

theorem zone_cover {r t : ℕ} (tp : 0 < t) {j : Site} (hj : j ∈ residues t) :
    axisRectangle r r (2*r) (2*r) ⊆
      ⋃ z ∈ (zone r t).filter (fun z => residue t z = j), boxAround z t := by
  simp only [residues,Finset.mem_product,Finset.mem_Ico] at hj
  rintro x ⟨hx,hy⟩
  push_cast at hx hy
  obtain ⟨a,ma,ea,da⟩ := residue_line tp hj.1 hx
  obtain ⟨b,mb,eb,db⟩ := residue_line tp hj.2 hy
  refine mem_iUnion₂.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨?_,Prod.ext ea eb⟩,?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ma,Finset.mem_Icc.mpr mb⟩
  exact max_le da db

theorem zone_lower {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ (p : Icc (0:ℝ) 1) (r t : ℕ), 0 < r → 0 < t → p ≤ critical →
      NoEarlier ε p (4*r+1) → b * (t:ℝ)^2 ≤ blockSum p r t t := by
  obtain ⟨b,bp,law⟩ := square_block_lower ep eh
  refine ⟨b,bp,?_⟩
  intro p r t rp tp pc guard
  have mem (z : Site) (_ : z ∈ zone r t) : residue t z ∈ residues t := by
    have pos : 0 < (t:ℤ) := by exact_mod_cast tp
    simp only [residue,residues,Finset.mem_product,Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩,
      ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩⟩
  have size : (residues t).card = t^2 := by simp [residues,Int.card_Ico,pow_two]
  unfold blockSum
  rw [← Finset.sum_fiberwise_of_maps_to mem]
  calc
    _ = ∑ _ ∈ residues t, b := by simp [size,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun _ hj =>
      law p r rp pc guard _ (fun z => boxAround z t) (zone_cover tp hj)

#print axioms zone_lower
end KiwiLean.R404.Triangular.Nolin.Gates
