import KiwiLean.Wave45_3Support.Characterization

namespace KiwiLean.Wave45_3

variable {n : ℕ} {c : Fin n}
open Finset Function

section Count
open scoped BigOperators

theorem lower_mono (r : Fin (n+1)) : Monotone (fun c : Fin n => Lower c r) := by
  intro c d hcd
  exact Nat.mul_le_mul_left _ hcd

theorem upper_mono (r : Fin (n+1)) : Monotone (fun c : Fin n => Upper c r) := by
  have hh : r.val-1 ≤ n := by have := r.isLt; omega
  have hep (c : Fin n) : Upper c r =
      (r.val-1)*(n-1)+(n-(r.val-1))*c.val := by
    have hc := widths c
    change c.val+rightWidth c=n-1 at hc
    have h1 := congrArg (fun z : ℕ => (r.val-1)*z) hc
    simp only [Nat.mul_add] at h1
    have h2 := congrArg (fun z : ℕ => z*c.val) (Nat.sub_add_cancel hh)
    simp only [Nat.add_mul] at h2
    unfold Upper leftWidth
    omega
  intro c d hcd
  change Upper c r ≤ Upper d r
  rw [hep,hep]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcd) _

theorem bounds_interval {e : Fin (n+1) ↪o Fin (n*n+1)} {a b c : Fin n}
    (hab : a ≤ b) (hbc : b ≤ c) (ha : Bounds a e) (hc : Bounds c e) : Bounds b e :=
  fun r => ⟨(lower_mono r hbc).trans (hc r).1,(ha r).2.trans (upper_mono r hab)⟩

noncomputable instance positionFintype (n : ℕ) : Fintype (Fin (n+1) ↪o Fin (n*n+1)) :=
  let _ : Finite (Fin (n+1) ↪o Fin (n*n+1)) :=
    Finite.of_injective (fun f : Fin (n+1) ↪o Fin (n*n+1) => (f : Fin (n+1) → Fin (n*n+1)))
      DFunLike.coe_injective
  Fintype.ofFinite _

noncomputable instance positionDecEq (n : ℕ) : DecidableEq (Fin (n+1) ↪o Fin (n*n+1)) :=
  Classical.decEq _

noncomputable instance uniqueFintype (n : ℕ) :
    Fintype {e : Fin (n+1) ↪o Fin (n*n+1) // UniqueMonotoneAt e} := Fintype.ofFinite _

noncomputable def Fset (c d : Fin n) : Finset (Fin (n+1) ↪o Fin (n*n+1)) := by
  classical
  exact Finset.univ.filter (fun e => ∀ r, Lower c r ≤ (e r).val-r.val ∧
    (e r).val-r.val ≤ Upper d r)

def prev (c : Fin n) : Fin n := ⟨c.val-1,(Nat.sub_le _ _).trans_lt c.isLt⟩

noncomputable def newAt (c : Fin n) : Finset (Fin (n+1) ↪o Fin (n*n+1)) := by
  classical
  exact Fset c c \ if c.val=0 then ∅ else Fset c (prev c)

theorem mem_newAt {c : Fin n} {e : Fin (n+1) ↪o Fin (n*n+1)} :
    e ∈ newAt c ↔ Bounds c e ∧ (c.val=0 ∨ ¬Bounds (prev c) e) := by
  classical
  unfold newAt
  rw [Finset.mem_sdiff]
  by_cases hc : c.val=0
  · simp [hc,Fset,Bounds]
  · have hcp : prev c ≤ c := Nat.sub_le _ _
    rw [ite_eq_right hc]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, false_or, Fset,
      Bounds]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨ha,fun hp => hb (fun r => ⟨(ha r).1,(hp r).2⟩)⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,fun hp => hb (fun r => ⟨(lower_mono r hcp).trans (ha r).1,(hp r).2⟩)⟩

theorem newAt_disjoint (n : ℕ) :
    (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint newAt := by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro e ha hb
  obtain ⟨ha,ha'⟩ := mem_newAt.mp ha
  obtain ⟨hb,hb'⟩ := mem_newAt.mp hb
  have aux {a b : Fin n} (hlt : a < b) (ha : Bounds a e) (hb : Bounds b e)
      (hb' : b.val=0 ∨ ¬Bounds (prev b) e) : False := by
    have hlt : a.val < b.val := hlt
    have h1 : a ≤ prev b := by change a.val ≤ b.val-1; omega
    have h2 : prev b ≤ b := Nat.sub_le _ _
    exact hb'.elim (by omega) (fun h => h (bounds_interval h1 h2 ha hb))
  exact (lt_or_gt_of_ne hab).elim (fun h => aux h ha hb hb') (fun h => aux h hb ha ha')

theorem newAt_union (n : ℕ) :
    ∀ e : Fin (n+1) ↪o Fin (n*n+1), e ∈ Finset.univ.biUnion newAt ↔ ∃ c : Fin n, Bounds c e := by
  classical
  intro e
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
    exact ⟨c,(mem_newAt.mp hc).1⟩
  · rintro ⟨c,hc⟩
    let A : Finset (Fin n) := Finset.univ.filter (fun c => Bounds c e)
    have hA : A.Nonempty := ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
    let d := A.min' hA
    have hd := A.min'_mem hA
    have good : Bounds d e := (Finset.mem_filter.mp hd).2
    refine Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,mem_newAt.mpr ⟨good,?_⟩⟩
    by_cases hz : d.val=0
    · exact Or.inl hz
    · right
      intro hh
      have hh' : prev d ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      have hm := A.min'_le _ hh'
      change d.val ≤ d.val-1 at hm
      omega

/-- The diagonal counts minus consecutive overlaps, without double counting. -/
theorem exact_count (hn : 0 < n) :
    Fintype.card {e : Fin (n+1) ↪o Fin (n*n+1) // UniqueMonotoneAt e}
    = ∑ c : Fin n, ((Fset c c).card - if c.val=0 then 0 else (Fset c (prev c)).card) := by
  classical
  let U : Finset (Fin (n+1) ↪o Fin (n*n+1)) := Finset.univ.biUnion newAt
  have he : Fintype.card {e : Fin (n+1) ↪o Fin (n*n+1) // UniqueMonotoneAt e} = U.card := by
    apply Fintype.card_of_subtype
    exact fun e => (newAt_union n e).trans (monotone_position_characterization hn e).symm
  rw [he,Finset.card_biUnion (newAt_disjoint n)]
  apply Finset.sum_congr rfl
  intro c _
  have hs : (if c.val=0 then ∅ else Fset c (prev c)) ⊆ Fset c c := by
    by_cases h : c.val=0
    · simp [h]
    · intro e he
      simp only [ite_eq_right h,Fset,Finset.mem_filter,Finset.mem_univ,true_and] at he ⊢
      exact fun r => ⟨(he r).1,(he r).2.trans (upper_mono r (show prev c ≤ c from Nat.sub_le _ _))⟩
  unfold newAt
  rw [Finset.card_sdiff_of_subset hs]
  split <;> simp_all

#print axioms exact_count
end Count

section Compression

def K (n : ℕ) := n*n-n

theorem positions_at_least_rank (e : Fin (n+1) ↪o Fin (n*n+1)) (i : Fin (n+1)) :
    i.val ≤ (e i).val := by
  have sub : (Finset.Iic i).image e ⊆ Finset.Iic (e i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Iic.mpr (e.monotone (Finset.mem_Iic.mp hj))
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ e.injective,Fin.card_Iic,Fin.card_Iic] at h
  omega

theorem gap_monotone (e : Fin (n+1) ↪o Fin (n*n+1)) :
    Monotone (fun i => (e i).val - i.val) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have h := e.strictMono (Fin.castSucc_lt_succ (i := i))
  change (e i.castSucc).val < (e i.succ).val at h
  change (e i.castSucc).val - i.val ≤ (e i.succ).val - (i.val+1)
  omega

theorem gap_bound (e : Fin (n+1) ↪o Fin (n*n+1)) (i : Fin (n+1)) :
    (e i).val - i.val ≤ K n := by
  have h := gap_monotone e (Fin.le_last i)
  have he := (e (Fin.last n)).isLt
  change (e i).val - i.val ≤ (e (Fin.last n)).val - n at h
  unfold K
  omega

theorem n_le_sq (n : ℕ) : n ≤ n*n := by
  cases n with
  | zero => simp
  | succ k =>
    have h := Nat.mul_le_mul_right (k+1) (show 1 ≤ k+1 by omega)
    simpa only [Nat.one_mul, Nat.succ_eq_add_one] using h

/-- Compressing marked positions by their ranks is a bijection with weakly
increasing bounded gaps. -/
def gapEquiv (n : ℕ) : (Fin (n+1) ↪o Fin (n*n+1)) ≃
    {g : Fin (n+1) → Fin (K n+1) // Monotone g} where
  toFun e := ⟨fun i => ⟨(e i).val-i.val, Nat.lt_succ_of_le (gap_bound e i)⟩,
    fun _ _ h => gap_monotone e h⟩
  invFun g := OrderEmbedding.ofStrictMono
    (fun i => ⟨(g.val i).val+i.val, by
      have := (g.val i).isLt
      have := i.isLt
      have := n_le_sq n
      unfold K at *
      omega⟩)
    (fun {i j} h => Nat.add_lt_add_of_le_of_lt (g.property h.le) h)
  left_inv e := by
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    exact Nat.sub_add_cancel (positions_at_least_rank e i)
  right_inv g := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.add_sub_cancel (g.val i).val i.val

end Compression

end KiwiLean.Wave45_3
