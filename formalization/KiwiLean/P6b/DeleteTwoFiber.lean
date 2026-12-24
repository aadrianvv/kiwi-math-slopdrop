import KiwiLean.P6b.DeleteFiber
import KiwiLean.P6b.FixedChamber

/-! The two-coordinate simplex fiber for an adjacent pair. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev RemainingTwo (u : V) (w : Remaining u) := Remaining w

def restrictTwo (u : V) (w : Remaining u) (x : V → ℕ) :
    RemainingTwo u w → ℕ := restrictLabel w (restrictLabel u x)

def triangularCode (a b : ℕ) (i : Fin 2) : ℕ :=
  if i.val = 0 then a else a+b

theorem triangularCode_mem {a b C : ℕ} (h : a+b ≤ C) :
    triangularCode a b ∈ orders (Fin 2) C := by
  refine mem_orders.mpr ⟨?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [triangularCode]
  · intro i
    fin_cases i <;> simp [triangularCode] <;> omega

omit [Fintype V] [DecidableEq V] in
theorem restrictTwo_injective (u : V) (w : Remaining u) :
    Function.Injective (fun x : V → ℕ ↦ (restrictTwo u w x,triangularCode (x u) (x w.val))) := by
  classical
  intro x y he
  have ha : x u = y u := by
    simpa [triangularCode] using congrFun (congrArg Prod.snd he) (0 : Fin 2)
  have hab : x u + x w.val = y u + y w.val := by
    simpa [triangularCode] using congrFun (congrArg Prod.snd he) (1 : Fin 2)
  have hb : x w.val = y w.val := by omega
  apply restrictLabel_injective u
  refine Prod.ext ?_ ha
  apply restrictLabel_injective w
  change (restrictTwo u w x,x w.val) = (restrictTwo u w y,y w.val)
  exact Prod.ext (congrArg (fun p : (RemainingTwo u w → ℕ) × (Fin 2 → ℕ) ↦ p.1) he) hb

/-- At good base labels, the two returning coordinates lie in a
two-dimensional simplex, not an independent Cartesian box. -/
theorem grid_card_dropTwo_cap (G : SimpleGraph V) (u : V) (w : Remaining u)
    (edge : G.Adj u w.val) (K C : ℕ) (bad : Finset (RemainingTwo u w → ℕ))
    (hcap : ∀ x ∈ grid G K, restrictTwo u w x ∈ bad ∨ x u + x w.val ≤ C) :
    (grid G K).card ≤ bad.card * (orders (Fin 2) K).card +
      (grid (dropVertex (dropVertex G u) w) K).card * (orders (Fin 2) C).card := by
  let A := bad ×ˢ orders (Fin 2) K
  let B := grid (dropVertex (dropVertex G u) w) K ×ˢ orders (Fin 2) C
  have hK (x : V → ℕ) (hx : x ∈ grid G K) : x u + x w.val ≤ K := by
    have hc : G.IsClique (({u,w.val} : Finset V) : Set V) := by
      simpa using (fun _ : u ≠ w.val ↦ edge)
    have hu : u ∉ ({w.val} : Finset V) := by simpa using w.property.symm
    simpa only [Finset.sum_insert hu,Finset.sum_singleton] using (mem_grid.mp hx {u,w.val} hc)
  have hc : (grid G K).card ≤ (A ∪ B).card := by
    apply Finset.card_le_card_of_injOn
      (fun x : V → ℕ ↦ (restrictTwo u w x,triangularCode (x u) (x w.val)))
    · intro x hx
      rcases hcap x hx with hb | hc'
      · exact mem_union_left _ (mem_product.mpr ⟨hb,triangularCode_mem (hK x hx)⟩)
      · exact mem_union_right _ (mem_product.mpr
          ⟨restrictLabel_mem (dropVertex G u) w (restrictLabel_mem G u hx),triangularCode_mem hc'⟩)
    · exact (restrictTwo_injective u w).injOn
  exact hc.trans (by simpa only [A,B,card_product] using card_union_le A B)

theorem triangular_cap_limit (C : ℕ → ℕ) {z : ℝ}
    (hC : Tendsto C atTop atTop)
    (hz : Tendsto (fun K : ℕ ↦ (C K : ℝ)/(K:ℝ)) atTop (𝓝 z)) :
    Tendsto (fun K : ℕ ↦ ((orders (Fin 2) (C K)).card : ℝ)/(K:ℝ)^2)
      atTop (𝓝 (z^2/2)) := by
  have H := ((Chamber.chain_limit 2).comp hC).mul (hz.pow 2)
  have he : (1 / ((2:ℕ).factorial : ℝ)) * z^2 = z^2/2 := by norm_num; ring
  rw [he] at H
  apply H.congr'
  filter_upwards [hC.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℕ)] with K hc hk
  have hC₀ : (C K : ℝ) ≠ 0 := by positivity
  have hK₀ : (K : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, div_pow]
  field_simp

/-- Only the exceptional set is charged at the full cap. The good
two-coordinate fiber has area z²/2. -/
theorem gridVolume_dropTwo_cap (G : SimpleGraph V) (u : V) (w : Remaining u)
    (edge : G.Adj u w.val) (C : ℕ → ℕ) (bad : ℕ → Finset (RemainingTwo u w → ℕ))
    {z E : ℝ} (hC : Tendsto C atTop atTop)
    (hz : Tendsto (fun K : ℕ ↦ (C K : ℝ)/(K:ℝ)) atTop (𝓝 z))
    (hbad : Tendsto (fun K : ℕ ↦ ((bad K).card : ℝ) /
      (K:ℝ)^Fintype.card (RemainingTwo u w)) atTop (𝓝 E))
    (hcap : ∀ K, ∀ x ∈ grid G K, restrictTwo u w x ∈ bad K ∨ x u + x w.val ≤ C K) :
    gridVolume G ≤ E/2 + gridVolume (dropVertex (dropVertex G u) w) * (z^2/2) := by
  let W := RemainingTwo u w
  have card_rem {T : Type} [Fintype T] [DecidableEq T] (x : T) :
      Fintype.card T = Fintype.card (Remaining x) + 1 := by
    unfold Remaining
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  have hcard : Fintype.card V = Fintype.card W + 2 := by
    have H := card_rem u
    have H' := card_rem w
    dsimp [W,RemainingTwo]
    omega
  have hc := Chamber.chain_limit 2
  have H := (hbad.mul hc).add
    ((gridVolume_limit (dropVertex (dropVertex G u) w)).mul (triangular_cap_limit C hC hz))
  rw [show (E * (1 / ((2:ℕ).factorial : ℝ))) = E/2 by norm_num; ring] at H
  apply le_of_tendsto_of_tendsto (gridVolume_limit G) H
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have H' : ((grid G K).card : ℝ) ≤ ((bad K).card : ℝ) * (orders (Fin 2) K).card +
      ((grid (dropVertex (dropVertex G u) w) K).card : ℝ) * (orders (Fin 2) (C K)).card := by
    exact_mod_cast grid_card_dropTwo_cap G u w edge K (C K) (bad K) (hcap K)
  rw [hcard,pow_add]
  calc
    _ ≤ _ / ((K:ℝ)^Fintype.card W * (K:ℝ)^2) := div_le_div_of_nonneg_right H' (by positivity)
    _ = _ := by
      change _ = (↑(bad K).card / (K:ℝ)^Fintype.card W) *
        (↑(orders (Fin 2) K).card / (K:ℝ)^2) +
        (↑(grid (dropVertex (dropVertex G u) w) K).card / (K:ℝ)^Fintype.card W) *
          (↑(orders (Fin 2) (C K)).card / (K:ℝ)^2)
      field_simp

#print axioms gridVolume_dropTwo_cap

#print axioms grid_card_dropTwo_cap
end
end KiwiLean.P6b
