import KiwiLean.R011Exposure

namespace KiwiLean.R011

open Finset
open scoped BigOperators

variable {α ι : Type*} [DecidableEq α]

/-- The nonzero coordinates in a constraint that have not yet been exposed. -/
noncomputable def fresh (s U : Finset α) (w : α → ℝ) : Finset α := by
  classical
  exact (s \ U).filter (fun x => w x ≠ 0)

@[simp] theorem mem_fresh {s U : Finset α} {w : α → ℝ} {x : α} :
    x ∈ fresh s U w ↔ x ∈ s ∧ x ∉ U ∧ w x ≠ 0 := by
  simp [fresh, and_assoc]

private theorem sum_restricted (V S : Finset α) (w : α → ℝ) :
    (∑ i ∈ restrictedPattern V S, w i.val) = ∑ i ∈ S ∩ V, w i := by
  classical
  rw [restrictedPattern, sum_filter, sum_attach V (fun i : α => if i ∈ S then w i else 0), ← sum_filter]
  congr 1
  ext i
  simp [and_comm]

private theorem sum_split_fresh (s U S : Finset α) (w : α → ℝ) (hS : S ⊆ s) :
    (∑ x ∈ S, w x) = (∑ x ∈ S ∩ U, w x) + ∑ x ∈ S ∩ fresh s U w, w x := by
  classical
  have hsub : S ∩ U ⊆ S := inter_subset_left
  have hs : S ∩ fresh s U w ⊆ S \ (S ∩ U) := by
    intro x hx
    obtain ⟨hxs, hxF⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hxs, fun h => (mem_fresh.mp hxF).2.1 (mem_inter.mp h).2⟩
  have hsum : (∑ x ∈ S ∩ fresh s U w, w x) = ∑ x ∈ S \ (S ∩ U), w x := by
    apply Finset.sum_subset hs
    intro x hx hn
    obtain ⟨hxs, hnot⟩ := mem_sdiff.mp hx
    by_contra hw
    exact hn (mem_inter.mpr ⟨hxs, mem_fresh.mpr
      ⟨hS hxs, fun hU => hnot (mem_inter.mpr ⟨hxs, hU⟩), hw⟩⟩)
  rw [hsum, add_comm, Finset.sum_sdiff hsub]

/-- A two-or-more-fresh-coordinate constraint extends the exposure trace
of the actual projected family, with no arbitrary choice of its prefixes. -/
theorem extend_trace (F : Finset (Finset α)) (s U : Finset α) (w : α → ℝ) (b : ℝ)
    (hsub : ∀ S ∈ F, S ⊆ s)
    (hF : ∀ S ∈ F, b + (∑ i ∈ S, w i) = 0 ∨ b + (∑ i ∈ S, w i) = 1)
    (hnew : 2 ≤ (fresh s U w).card) (L : List ℕ)
    (hprev : ExposureTrace (F.image (fun S => S ∩ U)) L) :
    ExposureTrace (F.image (fun S => S ∩ (U ∪ fresh s U w)))
      ((fresh s U w).card :: L) := by
  classical
  let V := fresh s U w
  have hproj (S : Finset α) : (S ∩ (U ∪ V)) ∩ U = S ∩ U := by
    ext x
    simp only [mem_inter, mem_union]
    tauto
  have hnewproj (S : Finset α) : (S ∩ (U ∪ V)) ∩ V = S ∩ V := by
    ext x
    simp only [mem_inter, mem_union]
    tauto
  apply ExposureTrace.next (w := fun i : {j // j ∈ V} => w i.val)
    (offset := fun P => b + ∑ i ∈ P, w i)
  · intro j
    exact (mem_fresh.mp j.property).2.2
  · exact hnew
  · intro T hT
    obtain ⟨S, _, rfl⟩ := mem_image.mp hT
    exact inter_subset_right
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    rw [hproj, sum_restricted, hnewproj, add_assoc,
      ← sum_split_fresh s U S w (hsub S hS)]
    exact hF S hS
  · rw [image_image]
    have hh : (fun S : Finset α => S ∩ U) ∘ (fun S => S ∩ (U ∪ V)) =
        (fun S => S ∩ U) := funext hproj
    rw [hh]
    exact hprev

/-- Starting at a compatible prefix, the greedy procedure terminates and
returns a trace whose final unexposed part meets each constraint in at most
one nonzero coordinate. The exposed count is exactly the sum of block sizes. -/
theorem exists_complete_trace (F : Finset (Finset α)) (s : Finset α)
    (w : ι → α → ℝ) (b : ι → ℝ)
    (hsub : ∀ S ∈ F, S ⊆ s)
    (hF : ∀ j S, S ∈ F →
      b j + (∑ i ∈ S, w j i) = 0 ∨ b j + (∑ i ∈ S, w j i) = 1)
    (U : Finset α) (hU : U ⊆ s) (L : List ℕ) (hcard : U.card = L.sum)
    (hprev : ExposureTrace (F.image (fun S => S ∩ U)) L) :
    ∃ T ⊆ s, ∃ M : List ℕ, U ⊆ T ∧ T.card = M.sum ∧
      ExposureTrace (F.image (fun S => S ∩ T)) M ∧
      ∀ j, (fresh s T (w j)).card ≤ 1 := by
  classical
  generalize he : s.card - U.card = m
  induction m using Nat.strong_induction_on generalizing U L with
  | h m ih =>
    by_cases hstop : ∀ j, (fresh s U (w j)).card ≤ 1
    · exact ⟨U, hU, L, Subset.rfl, hcard, hprev, hstop⟩
    · push Not at hstop
      obtain ⟨j, hj⟩ := hstop
      let V := fresh s U (w j)
      have hVs : V ⊆ s := fun x hx => (mem_fresh.mp hx).1
      have hd : Disjoint U V := Finset.disjoint_left.mpr
        (fun _ hx hv => (mem_fresh.mp hv).2.1 hx)
      have hUV : U ∪ V ⊆ s := union_subset hU hVs
      have hsum : (U ∪ V).card = U.card + V.card := card_union_of_disjoint hd
      have hle := card_le_card hUV
      have hm : s.card - (U ∪ V).card < m := by
        change 1 < V.card at hj
        omega
      obtain ⟨T, hTs, M, hT, hM, htrace, hdone⟩ :=
        ih _ hm (U := U ∪ V) (L := V.card :: L) hUV
          (by simp only [List.sum_cons]; omega)
          (extend_trace F s U (w j) (b j) hsub (hF j) (by omega) L hprev) rfl
      exact ⟨T, hTs, M, (subset_union_left : U ⊆ U ∪ V).trans hT, hM, htrace, hdone⟩

/-- The greedy procedure initialized at the empty exposed set. -/
theorem exists_greedy_trace (F : Finset (Finset α)) (s : Finset α)
    (w : ι → α → ℝ) (b : ι → ℝ)
    (hsub : ∀ S ∈ F, S ⊆ s)
    (hF : ∀ j S, S ∈ F →
      b j + (∑ i ∈ S, w j i) = 0 ∨ b j + (∑ i ∈ S, w j i) = 1) :
    ∃ T ⊆ s, ∃ M : List ℕ, T.card = M.sum ∧
      ExposureTrace (F.image (fun S => S ∩ T)) M ∧
      ∀ j, (fresh s T (w j)).card ≤ 1 := by
  have hstart : ExposureTrace (F.image (fun S => S ∩ (∅ : Finset α))) [] := by
    apply ExposureTrace.start
    have hs : F.image (fun S => S ∩ (∅ : Finset α)) ⊆ {∅} := by
      intro S hS
      obtain ⟨T, _, rfl⟩ := mem_image.mp hS
      simp
    simpa using card_le_card hs
  obtain ⟨T, hTs, M, _, hM, htrace, hdone⟩ :=
    exists_complete_trace F s w b hsub hF ∅ (empty_subset _) [] (by simp) hstart
  exact ⟨T, hTs, M, hM, htrace, hdone⟩

/-- The remaining tests at a terminal prefix act on separate bits. If the
prefix is feasible, any choice of individually feasible bits is feasible
simultaneously. This is the product structure needed for the entropy step. -/
theorem complete_of_bit_witnesses (s U P C : Finset α)
    (w : ι → α → ℝ) (b : ι → ℝ)
    (hC : C ⊆ s) (hCP : C ∩ U = P)
    (hterminal : ∀ j, (fresh s U (w j)).card ≤ 1)
    (hP : ∃ S : Finset α, S ⊆ s ∧ S ∩ U = P ∧ ∀ j,
      b j + (∑ i ∈ S, w j i) = 0 ∨ b j + (∑ i ∈ S, w j i) = 1)
    (hbits : ∀ x ∈ s \ U, ∃ S : Finset α,
      S ⊆ s ∧ S ∩ U = P ∧ (x ∈ S ↔ x ∈ C) ∧ ∀ j,
      b j + (∑ i ∈ S, w j i) = 0 ∨ b j + (∑ i ∈ S, w j i) = 1) :
    ∀ j, b j + (∑ i ∈ C, w j i) = 0 ∨ b j + (∑ i ∈ C, w j i) = 1 := by
  classical
  intro j
  let V := fresh s U (w j)
  have carry (S : Finset α) (hS : S ⊆ s) (hSP : S ∩ U = P)
      (hVS : S ∩ V = C ∩ V)
      (hSj : b j + (∑ i ∈ S, w j i) = 0 ∨ b j + (∑ i ∈ S, w j i) = 1) :
      b j + (∑ i ∈ C, w j i) = 0 ∨ b j + (∑ i ∈ C, w j i) = 1 := by
    have hh : (∑ i ∈ S, w j i) = ∑ i ∈ C, w j i := by
      rw [sum_split_fresh s U S (w j) hS, sum_split_fresh s U C (w j) hC, hSP, hCP]
      change _ + (∑ i ∈ S ∩ V, w j i) = _ + ∑ i ∈ C ∩ V, w j i
      rw [hVS]
    rwa [hh] at hSj
  by_cases hv : V.Nonempty
  · obtain ⟨x, hx⟩ := hv
    have hm := mem_fresh.mp hx
    obtain ⟨S, hS, hSP, hb, htest⟩ := hbits x (mem_sdiff.mpr ⟨hm.1, hm.2.1⟩)
    have hV : V = {x} := by
      ext y
      simp only [mem_singleton]
      exact ⟨fun hy => card_le_one.mp (hterminal j) y hy x hx, fun h => h ▸ hx⟩
    apply carry S hS hSP _ (htest j)
    rw [hV]
    ext y
    by_cases h : y = x
    · subst y
      simpa using hb
    · simp [h]
  · obtain ⟨S, hS, hSP, htest⟩ := hP
    apply carry S hS hSP _ (htest j)
    simp [Finset.not_nonempty_iff_eq_empty.mp hv]

#print axioms exists_greedy_trace
#print axioms complete_of_bit_witnesses

end KiwiLean.R011
