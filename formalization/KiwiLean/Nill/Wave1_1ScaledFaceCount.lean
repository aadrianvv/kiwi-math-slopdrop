import KiwiLean.Nill.Wave1_1SimplexCountRegion

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

theorem scaled_face_count {d m : ℕ} (hm : 0 < m)
    (S : Finset (Option (Fin d))) (hS : S.Nonempty) (n : ℕ) :
    integerPiCount d (simplexFace (scaledSimplexBasis (show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne')) S) n =
      Nat.multichoose S.card (n*m) := by
  classical
  let H := simplexFace (scaledSimplexBasis (show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne')) S
  let X := {x : Fin d → ℤ // (fun i => (x i:ℝ)) ∈ (n:ℝ) • H}
  let Y := {a : Option (Fin d) → ℕ // (∀ i, i ∉ S → a i = 0) ∧ ∑ i, a i = n*m}
  have region (x : Fin d → ℤ) :
      (fun i => (x i:ℝ)) ∈ (n:ℝ) • H ↔
        (∀ i, 0 ≤ x i) ∧ (∀ i, some i ∉ S → x i = 0) ∧
        ∑ i, x i ≤ ((n*m:ℕ):ℤ) ∧ (none ∉ S → ∑ i, x i = ((n*m:ℕ):ℤ)) := by
    rw [scaled_simplexFace_region (by exact_mod_cast hm) S hS]
    push_cast
    constructor
    · rintro ⟨a,b,c,e⟩
      exact ⟨fun i => by exact_mod_cast a i,fun i h => by exact_mod_cast b i h,
        by exact_mod_cast c,fun h => by exact_mod_cast e h⟩
    · rintro ⟨a,b,c,e⟩
      exact ⟨fun i => by exact_mod_cast a i,fun i h => by exact_mod_cast b i h,
        by exact_mod_cast c,fun h => by exact_mod_cast e h⟩
  let f (x : X) : Y := by
    obtain ⟨h₀,hs,hN,he⟩ := (region x.val).mp x.property
    let a (i : Option (Fin d)) := i.elim (n*m - ∑ j,(x.val j).toNat) (fun j => (x.val j).toNat)
    have Hcast : ((∑ j,(x.val j).toNat:ℕ):ℤ) = ∑ j,x.val j := by simp [h₀]
    have hsum : ∑ j,(x.val j).toNat ≤ n*m := by exact_mod_cast Hcast ▸ hN
    refine ⟨a,⟨?_,?_⟩⟩
    · intro i hi
      cases i with
      | none =>
        have HH := (Hcast.trans (he hi))
        have hh : ∑ j,(x.val j).toNat = n*m := by exact_mod_cast HH
        simp [a,hh]
      | some i => simp [a,hs i hi]
    · rw [Fintype.sum_option]
      exact Nat.sub_add_cancel hsum
  let g (y : Y) : X := by
    let x (i : Fin d) := (y.val (some i):ℤ)
    refine ⟨x,(region x).mpr ⟨fun i => by positivity,?_,?_,?_⟩⟩
    · intro i hi
      simp [x,y.property.1 _ hi]
    · have h := y.property.2
      rw [Fintype.sum_option] at h
      have H : ∑ i,y.val (some i) ≤ n*m := by omega
      change (∑ i, (y.val (some i):ℤ)) ≤ (((n*m:ℕ)):ℤ)
      exact_mod_cast H
    · intro hn
      have h := y.property.2
      rw [Fintype.sum_option,y.property.1 none hn,zero_add] at h
      change (∑ i, (y.val (some i):ℤ)) = (((n*m:ℕ)):ℤ)
      exact_mod_cast h
  have hfg (x : X) : g (f x) = x := by
    apply Subtype.ext
    funext i
    change (((x.val i).toNat : ℕ):ℤ) = x.val i
    exact Int.toNat_of_nonneg (((region x.val).mp x.property).1 i)
  have hgf (y : Y) : f (g y) = y := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change n*m - ∑ j,((y.val (some j):ℕ):ℤ).toNat = y.val none
      simp only [Int.toNat_natCast]
      have H := y.property.2
      rw [Fintype.sum_option] at H
      omega
    | some i => exact Int.toNat_natCast _
  let Z := {a : S → ℕ // ∑ i, a i = n*m}
  let k (y : Y) : Z := by
    refine ⟨fun i => y.val i.val,?_⟩
    have H : ∑ i ∈ S, y.val i = ∑ i, y.val i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => y.property.1 i hi)
    calc
      _ = ∑ i ∈ S, y.val i := by rw [← Finset.sum_attach (s := S),show S.attach = Finset.univ from by ext; simp]
      _ = _ := H.trans y.property.2
  let l (z : Z) : Y := by
    let a (i : Option (Fin d)) := if hi : i ∈ S then z.val ⟨i,hi⟩ else 0
    have h₀ (i : Option (Fin d)) (hi : i ∉ S) : a i = 0 := by simp [a,hi]
    refine ⟨a,⟨h₀,?_⟩⟩
    have H : ∑ i ∈ S, a i = ∑ i, a i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => h₀ i hi)
    rw [← H,← Finset.sum_attach (s := S),show S.attach = Finset.univ from by ext; simp]
    simpa [a] using z.property
  have hkl (y : Y) : l (k y) = y := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp [l,k,hi]
    · simp [l,hi,y.property.1 i hi]
  have hlk (z : Z) : k (l z) = z := by
    apply Subtype.ext
    funext i
    simp [k,l,i.property]
  change Nat.card X = _
  rw [Nat.card_congr ⟨f,g,hfg,hgf⟩,Nat.card_congr ⟨k,l,hkl,hlk⟩,weak_composition_count,Fintype.card_coe]

#print axioms scaled_face_count
end KiwiLean.Wave1_1
