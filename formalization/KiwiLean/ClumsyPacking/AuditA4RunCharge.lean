import KiwiLean.ClumsyPacking.AuditA4Shift

namespace KiwiLean.AuditA4
open scoped BigOperators

variable {ι : Type*} {k N : ℕ} [NeZero N]
variable (C : ι → Shape k)

noncomputable def axisCount (b : Bool) (A : Shape k) : ℕ :=
  directionCount (shapeTree A) (fun v : ↥A.cells => v.val) (treeRank A) (dir b)

theorem run_point_injective (b : Bool) (r : Point) :
    Function.Injective (fun t : ℕ => r+(t:ℤ) • dir b) := by
  intro t u he
  have H := congrArg (along b) he
  cases b <;> norm_num [along,east,north] at H <;> omega

theorem shift_anchor_options (F : Finset (ι×Torus N))
    (hMax : ∀ i,maximalAt (fun i => reducedCells N (C i)) F i) (a : ι×Torus N)
    (haF : a∈F) (c : ι) (b : Bool) (r : Point) {ℓ j : ℕ}
    (hN : 8*(k:ℤ)+4<(N:ℤ)) (hℓ : ℓ≤k)
    (hRun : ∀ i≤ℓ, r+(i:ℤ) • dir b ∈ (C c).cells)
    (hj : axisCount b (C a.1)<j) (hj' : j≤ℓ) :
    ∃ L : Finset (Torus N), L.card=ℓ-j+1 ∧
      ∀ x∈L, a∈blockers (fun i => reducedCells N (C i)) F c x ∧
        ∃ B∈blockers (fun i => reducedCells N (C i)) F c x,
          localMinimum C b x B<localMinimum C b x a := by
  classical
  obtain ⟨B,hBF,p,hp,q,hq,HE⟩ := shift_witness C F hMax a ((j:ℤ) • dir b)
  let f (t : Fin (ℓ-j+1)) := B.2+reducePoint N q-reducePoint N (r+(t.val:ℤ) • dir b)
  have HI : Function.Injective f := by
    intro t u E
    apply Fin.ext
    apply run_point_injective b r
    have HN : 2*((k:ℤ)-1)<(N:ℤ) := by linarith
    have ht : t.val≤ℓ := by omega
    have hu : u.val≤ℓ := by omega
    apply eq_of_reduce_eq_inBox HN (shape_inBox (C c) ⟨_,hRun t.val ht⟩)
      (shape_inBox (C c) ⟨_,hRun u.val hu⟩)
    exact sub_right_inj.mp E
  use Finset.univ.image f
  refine ⟨by simp [Finset.card_image_of_injective _ HI],?_⟩
  intro x hx
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
  have ht : t.val+j≤ℓ := by omega
  have hu : t.val≤ℓ := by omega
  let S := fun i => reducedCells N (C i)
  have Ha : a∈blockers S F c (f t) := by
    apply Finset.mem_filter.mpr
    refine ⟨haF,mem_hitAnchors.mpr ⟨_,Finset.mem_image_of_mem _ hp,_,
      Finset.mem_image_of_mem _ (hRun (t.val+j) ht),?_⟩⟩
    change a.2+reducePoint N p=f t+reducePoint N (r+((t.val+j:ℕ):ℤ) • dir b)
    have E : reducePoint N (r+((t.val+j:ℕ):ℤ) • dir b)=
        reducePoint N (r+(t.val:ℤ) • dir b)+reducePoint N ((j:ℤ) • dir b) := by
      push_cast
      rw [add_zsmul,←add_assoc,map_add]
    rw [E]
    dsimp [f]
    rw [HE]
    abel
  have Hb : B∈blockers S F c (f t) := by
    apply Finset.mem_filter.mpr
    refine ⟨hBF,mem_hitAnchors.mpr ⟨_,Finset.mem_image_of_mem _ hq,_,
      Finset.mem_image_of_mem _ (hRun t.val hu),?_⟩⟩
    exact (sub_add_cancel _ _).symm
  exact ⟨Ha,B,Hb,ranked_shift C F a B c b hN (hj'.trans hℓ) hp hq Ha Hb HE hj⟩

theorem run_surplus (F : Finset (ι×Torus N))
    (hMax : ∀ i,maximalAt (fun i => reducedCells N (C i)) F i)
    (c : ι) (b : Bool) (r : Point) {ℓ : ℕ} (hN : 8*(k:ℤ)+4<(N:ℤ)) (hℓ : ℓ≤k)
    (hRun : ∀ i≤ℓ, r+(i:ℤ) • dir b ∈ (C c).cells) :
    (∑ a∈F, (ℓ-axisCount b (C a.1))) ≤
      ∑ x : Torus N,((blockers (fun i => reducedCells N (C i)) F c x).card-1) := by
  classical
  let S := fun i => reducedCells N (C i)
  have pick (a : ι×Torus N) (ha : a∈F) :
      ∃ L : Finset (Torus N), L.card=ℓ-axisCount b (C a.1) ∧
        ∀ x∈L, a∈blockers S F c x ∧
          ∃ B∈blockers S F c x, localMinimum C b x B<localMinimum C b x a := by
    let d := axisCount b (C a.1)
    let n := ℓ-d
    have H (i : Fin n) := shift_anchor_options C F hMax a ha c b r (j:=ℓ-i.val) hN hℓ hRun
      (by change d < ℓ-i.val; have h := i.isLt; change i.val<ℓ-d at h; omega) (Nat.sub_le ..)
    let L (i : Fin n) := (H i).choose
    have HL (i : Fin n) : i.val+1 ≤ (L i).card := by
      have hh : (L i).card=ℓ-(ℓ-i.val)+1 := (H i).choose_spec.1
      have hi := i.isLt
      change i.val<ℓ-d at hi
      omega
    obtain ⟨f,hf,hfL⟩ := greedy_distinct_representatives n L HL
    refine ⟨Finset.univ.image f,by simp [Finset.card_image_of_injective _ hf,n,d],?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (H i).choose_spec.2 (f i) (hfL i)
  let Q (a : ι×Torus N) := if h : a∈F then (pick a h).choose else ∅
  have HQ (a : ι×Torus N) (ha : a∈F) : Q a=(pick a ha).choose := dite_eq_left ha
  have H := ranked_charge_count S F c (hMax c) Q (localMinimum C b)
    (fun a ha x hx => ((pick a ha).choose_spec.2 x (HQ a ha ▸ hx)).1)
    (fun a ha x hx => ((pick a ha).choose_spec.2 x (HQ a ha ▸ hx)).2)
  refine le_trans (le_of_eq ?_) H
  apply Finset.sum_congr rfl
  intro a ha
  rw [HQ a ha,(pick a ha).choose_spec.1]

#print axioms run_surplus
end KiwiLean.AuditA4
