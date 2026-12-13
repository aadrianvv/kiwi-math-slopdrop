import KiwiLean.P6b.DeletionBranch
import KiwiLean.P6a.Stability

/-! P6b §1. The actual open-branch minimizer supplies the positive mass
vector in P6a's stability theorem. Minimizing a fixed error gives a single
sequence of partitions, not a separate family for every tolerance. -/
namespace KiwiLean.P6b.Deletion
open Finset Filter KiwiLean.P6a
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {p : ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]

def branchMass (t : ℕ) (p : ℝ) (i₀ i : I) :=
  if i=i₀ then smallMass t p else largeMass t p

theorem branchMass_sum (t : ℕ) (p : ℝ) (i₀ : I) (hI : Fintype.card I = t+1)
    (f : ℝ → ℝ) :
    ∑ i, f (branchMass t p i₀ i) = (t : ℝ)*f (largeMass t p) + f (smallMass t p) := by
  have he : ∑ i ∈ univ.erase i₀, f (branchMass t p i₀ i) =
      ∑ _i ∈ univ.erase i₀, f (largeMass t p) := by
    refine sum_congr rfl ?_
    intro i hi
    rw [branchMass,ite_eq_right (mem_erase.mp hi).1]
  rw [← sum_erase_add _ _ (mem_univ i₀),he,sum_const,card_erase_of_mem (mem_univ i₀),
    card_univ,hI]
  simp [branchMass]

theorem branch_minimizer (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1) :
    (∀ i, 0 < branchMass t p i₀ i) ∧
    (∑ i, branchMass t p i₀ i) = 1 ∧
    (∑ i, (branchMass t p i₀ i)^2) = p ∧
    -(∑ i, branchMass t p i₀ i * Real.log (branchMass t p i₀ i)) = H p := by
  obtain ⟨hb,hba,_,hm,hq⟩ := mass_equations ht hl hu
  refine ⟨?_,(branchMass_sum t p i₀ hI id).trans hm,
    (branchMass_sum t p i₀ hI (· ^ 2)).trans hq,?_⟩
  · intro i
    unfold branchMass
    split
    · exact hb
    · exact hb.trans hba
  · rw [branchMass_sum t p i₀ hI (fun x ↦ x * Real.log x)]
    exact (profile_on_branch h ht hl hu).symm

/-- Finite tolerance version, at the exact large/small profile. -/
theorem branch_stability (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      Real.exp ((Fintype.card V : ℝ)*(-H p-δ)) ≤ gridVolume G →
      ∃ c : V → I, (∀ i, |partMass c i - branchMass t p i₀ i| ≤ ε) ∧
        (mismatch G.Adj (fun x y ↦ c x ≠ c y) : ℝ) ≤ ε*(Fintype.card V : ℝ)^2 := by
  let _ : Nonempty I := ⟨i₀⟩
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hp : 0 < p := lt_trans (by positivity) hl
  have hp' : p < 1 := hu.trans_le ((div_le_one ht').mpr (Nat.one_le_cast.mpr ht))
  obtain ⟨hv,hs,hq,he⟩ := branch_minimizer h ht hl hu i₀ hI
  exact graph_stability h hp hp' (branchMass t p i₀) (fun i ↦ (hv i).le) hs hq he hε

section Error
variable {J V : Type} [Fintype V]

def editRate (G : SimpleGraph V) (c : V → J) :=
  (mismatch G.Adj (fun x y ↦ c x ≠ c y) : ℝ) / (Fintype.card V : ℝ)^2

theorem editRate_nonneg (G : SimpleGraph V) (c : V → J) : 0 ≤ editRate G c := by
  unfold editRate
  positivity

variable [Fintype J]

def partitionError (w : J → ℝ) (G : SimpleGraph V) (c : V → J) :=
  (∑ i, |partMass c i - w i|) + editRate G c

theorem error_mass (w : J → ℝ) (G : SimpleGraph V) (c : V → J) (i : J) :
    |partMass c i-w i| ≤ partitionError w G c := by
  have hs : |partMass c i-w i| ≤ ∑ j, |partMass c j-w j| :=
    single_le_sum (f := fun j ↦ |partMass c j-w j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  exact hs.trans (le_add_of_nonneg_right (editRate_nonneg _ _))

theorem error_edit (w : J → ℝ) (G : SimpleGraph V) (c : V → J) :
    editRate G c ≤ partitionError w G c :=
  le_add_of_nonneg_left (sum_nonneg (fun _ _ ↦ abs_nonneg _))

private theorem error_le [Nonempty V] (w : J → ℝ) (G : SimpleGraph V) (c : V → J)
    {η : ℝ} (hm : ∀ i, |partMass c i-w i| ≤ η)
    (he : (mismatch G.Adj (fun x y ↦ c x ≠ c y) : ℝ) ≤ η*(Fintype.card V : ℝ)^2) :
    partitionError w G c ≤ ((Fintype.card J : ℝ)+1)*η := by
  have hs : ∑ j, |partMass c j-w j| ≤ (Fintype.card J : ℝ)*η := by
    calc
      _ ≤ ∑ _j : J, η := sum_le_sum (fun i _ ↦ hm i)
      _ = _ := by simp
  have hd : editRate G c ≤ η := (div_le_iff₀ (by positivity)).mpr he
  rw [add_mul,one_mul]
  exact add_le_add hs hd
end Error

/-- Select *one* partition per graph so all part masses converge together
and the normalized edit count vanishes. No subsequence or choice of
deletion vertices appears in this conclusion. -/
theorem branch_partitions (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hvol : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      Real.exp ((Fintype.card (V j) : ℝ)*(-H p-δ)) ≤ gridVolume (G j)) :
    ∃ c : ∀ j, V j → I,
      (∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i))) ∧
      Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0) := by
  classical
  let w := branchMass t p i₀
  have hmin : ∀ j, ∃ c : V j → I, ∀ d : V j → I,
      partitionError w (G j) c ≤ partitionError w (G j) d := by
    intro j
    obtain ⟨c,_,hc⟩ := exists_min_image (univ : Finset (V j → I))
      (partitionError w (G j)) ⟨fun _ ↦ i₀,mem_univ _⟩
    exact ⟨c,fun d ↦ hc d (mem_univ _)⟩
  choose c hc using hmin
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, partitionError w (G j) (c j) < ε := by
    intro ε hε
    let L := (Fintype.card I : ℝ)+1
    have hL : 0 < L := by unfold L; positivity
    let η := ε/2/L
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨δ,hδ,N,hN⟩ := branch_stability h ht hl hu i₀ hI hη
    filter_upwards [hn.eventually (eventually_gt_atTop (N : ℝ)),
      hx.eventually (gt_mem_nhds (show p < p+δ by linarith)),hvol δ hδ] with j hj hp hv
    have hj' : N < Fintype.card (V j) := by exact_mod_cast hj
    let _ : Nonempty (V j) := Fintype.card_pos_iff.mp (Nat.zero_le N |>.trans_lt hj')
    obtain ⟨d,hd,he⟩ := hN (V j) (G j) hj'.le hp.le hv
    have hcost : partitionError w (G j) d ≤ L*η := error_le _ _ _ hd he
    apply lt_of_le_of_lt ((hc j d).trans hcost)
    unfold η
    rw [mul_div_cancel₀ _ hL.ne']
    linarith
  refine ⟨c,?_,?_⟩
  · intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with j hj
    rw [Real.dist_eq]
    exact (error_mass w (G j) (c j) i).trans_lt hj
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (editRate_nonneg _ _)]
    exact (error_edit w (G j) (c j)).trans_lt hj

#print axioms branch_minimizer
#print axioms branch_stability
#print axioms branch_partitions
end
end KiwiLean.P6b.Deletion
