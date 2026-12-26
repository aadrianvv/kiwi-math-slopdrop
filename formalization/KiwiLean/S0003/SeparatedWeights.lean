import KiwiLean.S0003.SparseSets

/-! The elementary symmetric sums over separated labels satisfy
a recurrence with error controlled by degree times largest weight. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology

namespace Mesh
variable {α : Type*} [LinearOrder α] (G : Mesh α)

def mass (p : α → ℝ) : ℝ := ∑ i ∈ G.sites, p i
def symmetric (p : α → ℝ) (k : ℕ) : ℝ := ∑ t ∈ G.layer k, ∏ i ∈ t, p i

lemma shell_size {D : ℝ} (degree : ∀ i, ((G.around i).card:ℝ) ≤ D) (t : Finset α) :
    ((t.biUnion G.around).card:ℝ) ≤ t.card*D := by
  calc
    _ ≤ (↑(∑ i ∈ t, (G.around i).card):ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ t, D := by rw [Nat.cast_sum];exact Finset.sum_le_sum (fun i _ => degree i)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

lemma fresh_mass {p : α → ℝ} (nn : ∀ i, 0 ≤ p i)
    {D W : ℝ} (degree : ∀ i, ((G.around i).card:ℝ) ≤ D)
    (wn : 0 ≤ W) (cost : ∀ i ∈ G.sites, p i ≤ W) (t : Finset α) :
    G.mass p - t.card*(D*W) ≤ ∑ i ∈ G.freshSites t, p i ∧
    ∑ i ∈ G.freshSites t, p i ≤ G.mass p := by
  let B := G.sites ∩ t.biUnion G.around
  have E : G.sites \ B = G.freshSites t := by
    ext x; simp only [B,freshSites,Finset.mem_sdiff,Finset.mem_inter];tauto
  have K : (∑ i ∈ B,p i) ≤ t.card*(D*W) := by
    have H := Finset.sum_le_sum (s := B) (fun i h => cost i (Finset.mem_inter.mp h).1)
    rw [Finset.sum_const,nsmul_eq_mul] at H
    rw [←mul_assoc]
    exact H.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
      (Finset.card_le_card (show B ⊆ t.biUnion G.around from Finset.inter_subset_right))).trans
      (G.shell_size degree t)) wn)
  have L := Finset.sum_sdiff (show B ⊆ G.sites from Finset.inter_subset_left) (f := p)
  rw [E] at L
  unfold mass
  exact ⟨by linarith,by linarith [Finset.sum_nonneg (s := B) (fun i _ => nn i)]⟩

lemma symmetric_step (p : α → ℝ) (k : ℕ) :
    (k+1:ℝ)*G.symmetric p (k+1) =
      ∑ t ∈ G.layer k, (∏ i ∈ t, p i)*(∑ j ∈ G.freshSites t, p j) := by
  rw [symmetric,G.insertion k (fun t => ∏ i ∈ t, p i)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i h => by
    rw [Finset.prod_insert (G.freshSites_fresh h),mul_comm]

theorem symmetric_bounds {p : α → ℝ} (nn : ∀ i, 0 ≤ p i)
    {D W : ℝ} (degree : ∀ i, ((G.around i).card:ℝ) ≤ D)
    (wn : 0 ≤ W) (cost : ∀ i ∈ G.sites, p i ≤ W) (k : ℕ) :
    G.symmetric p k * (G.mass p-k*(D*W))/(k+1:ℝ) ≤ G.symmetric p (k+1) ∧
    G.symmetric p (k+1) ≤ G.symmetric p k * G.mass p/(k+1:ℝ) := by
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_comm (G.symmetric p (k+1)),
    G.symmetric_step]
  unfold symmetric
  rw [Finset.sum_mul,Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => nn i))
    rw [←(G.layer_mem.mp ht).1.2]
    exact (G.fresh_mass nn degree wn cost t).1
  apply Finset.sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (G.fresh_mass nn degree wn cost t).2
    (Finset.prod_nonneg (fun i _ => nn i))

end Mesh
end KiwiLean.S0003
