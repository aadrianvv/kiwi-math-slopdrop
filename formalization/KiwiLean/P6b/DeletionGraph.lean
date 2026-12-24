import KiwiLean.P6b.DeletionDensity
import KiwiLean.P6b.DeletionTaylor

/-! P6b §3. Apply the moving-center calculation to genuine induced
graphs of varying finite orders, without an adjacency-limit assumption. -/
namespace KiwiLean.P6b.Deletion
open Filter KiwiLean.P6a
open scoped Topology
noncomputable section

variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (u : ∀ i, V i) [∀ i, DecidableRel (dropVertex (G i) (u i)).Adj]
    {C H : ℝ → ℝ} {α H' p z z' : ℝ}

theorem normalizer_delete
    (hC : ContinuousAt C p) (hCp : C p ≠ 0) (hH : HasStrictDerivAt H H' p)
    (hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 p))
    (hu : Tendsto (fun i ↦ (closedNondegree (G i) (u i) : ℝ)/Fintype.card (V i))
      atTop (𝓝 z)) :
    Tendsto (fun i ↦
      normalizer C H α (Fintype.card (V i)) (density (G i)) /
      normalizer C H α (Fintype.card (Rest (u i))) (density (dropVertex (G i) (u i))))
      atTop (𝓝 (deletionFactor H H' p z)) := by
  have hh := normalizer_limit (α := α) (c := 1) (d := fun _ ↦ 1)
    (r := fun i ↦ (closedNondegree (G i) (u i) : ℝ))
    (y := fun i ↦ density (dropVertex (G i) (u i)))
    hC hCp hH hn hx hu (Eventually.of_forall (fun _ ↦ by norm_num))
      (Eventually.of_forall (fun _ ↦ by norm_num))
      (Eventually.of_forall (fun i ↦ density_delete_mul (G i) (u i)))
  have he : -(1 : ℝ)*H p + (2*1*p-2*z)*H' = -H p - 2*H'*(z-p) := by ring
  rw [he] at hh
  simpa only [rest_card_real,deletionFactor] using hh

theorem normalizer_delete_two (v : ∀ i, Rest (u i))
    [∀ i, DecidableRel (dropVertex (dropVertex (G i) (u i)) (v i)).Adj]
    (hC : ContinuousAt C p) (hCp : C p ≠ 0) (hH : HasStrictDerivAt H H' p)
    (hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 p))
    (hu : Tendsto (fun i ↦ (closedNondegree (G i) (u i) : ℝ)/Fintype.card (V i))
      atTop (𝓝 z))
    (hv : Tendsto (fun i ↦ (closedNondegree (G i) (v i).val : ℝ)/Fintype.card (V i))
      atTop (𝓝 z')) :
    Tendsto (fun i ↦
      normalizer C H α (Fintype.card (V i)) (density (G i)) /
      normalizer C H α (Fintype.card (Rest (v i)))
        (density (dropVertex (dropVertex (G i) (u i)) (v i))))
      atTop (𝓝 (deletionFactor H H' p z * deletionFactor H H' p z')) := by
  let d (i : ℕ) : ℝ := 2+2*(if (G i).Adj (v i).val (u i) then 0 else 1)
  let r (i : ℕ) : ℝ := (closedNondegree (G i) (u i) : ℝ) + closedNondegree (G i) (v i).val
  have hr : Tendsto (fun i ↦ r i/Fintype.card (V i)) atTop (𝓝 (z+z')) := by
    simpa only [r,add_div] using hu.add hv
  have hd (i : ℕ) : 0 ≤ d i ∧ d i ≤ 4 := by
    unfold d
    split <;> norm_num
  have hh := normalizer_limit (α := α) (c := 2) (d := d) (r := r)
    (y := fun i ↦ density (dropVertex (dropVertex (G i) (u i)) (v i)))
    hC hCp hH hn hx hr (Eventually.of_forall (fun i ↦ (hd i).1))
      (Eventually.of_forall (fun i ↦ (hd i).2))
      (Eventually.of_forall (fun i ↦ by
        simpa only [r,d,add_assoc] using density_delete_two (G i) (u i) (v i)))
  have he : Real.exp (-(2 : ℝ)*H p + (2*2*p-2*(z+z'))*H') =
      deletionFactor H H' p z * deletionFactor H H' p z' := by
    unfold deletionFactor
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards with i
  rw [rest_card_real,rest_card_real,show (Fintype.card (V i) : ℝ)-1-1 =
    (Fintype.card (V i) : ℝ)-2 by ring]

#print axioms normalizer_delete
#print axioms normalizer_delete_two
end
end KiwiLean.P6b.Deletion
