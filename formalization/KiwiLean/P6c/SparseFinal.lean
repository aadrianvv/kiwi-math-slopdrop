import KiwiLean.P6c.CoreElimination
import KiwiLean.P6c.SparseLabeled
import KiwiLean.P6c.CanonicalMaximal
import KiwiLean.P6c.LabeledOptimizer

/-! Eventual canonical classification for the sparse side of the
Fishburn–Trotter linear regime. -/
namespace KiwiLean.P6c.Structure
open Filter Finset
noncomputable section

open KiwiLean.P6c.Global

/-- Assemble the clean-core reduction, the degree optimizer, and the
converse by transport from an attained maximizer. -/
theorem eventual_canonical_via_rule (r : ℕ) (a b : ℚ) (hr : 0 < r)
    (hlo : (r:ℚ)-1<a) (hhi : a≤r) (chooseDegrees : ℕ → ℕ → Fin r → ℕ)
    (rule : ∃ n₀ : ℕ, ∀ n ≥ n₀, r ≤ n → ∀ m : ℕ, (m:ℚ)=a*n+b →
      m≤r*(n-r) → ∀ (A : Type) [DecidableEq A] [Fintype A], Fintype.card A = r →
      ∀ d : A → ℕ, LabeledMax (n-r) m d →
      ∃ e : Fin r ≃ A, d ∘ e = chooseDegrees (n-r) m) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V],
      n₀ ≤ Fintype.card V → (comparisonCount V:ℚ)=a*Fintype.card V+b →
      comparisonCount V ≤ r*(Fintype.card V-r) →
      (MaximalAtCount V ↔ CanonicalUpToDual V (Fintype.card V-r)
        (chooseDegrees (Fintype.card V-r) (comparisonCount V))) := by
  obtain ⟨B,K,n₁,_,_,hcore⟩ := affine_clean_core r a b hr hlo hhi
  obtain ⟨n₂,hrule⟩ := rule
  refine ⟨max r (max n₁ n₂),?_⟩
  intro V _ _ _ hn hm hcap
  apply canonical_maximal_iff V _ _
  intro W _ _ _ hsize hc huw
  have hn' : max r (max n₁ n₂) ≤ Fintype.card W := by rw [hsize]; exact hn
  have hm' : (comparisonCount W:ℚ)=a*Fintype.card W+b := by rw [hsize,hc]; exact hm
  have hcap' : comparisonCount W≤r*(Fintype.card W-r) := by rw [hsize,hc]; exact hcap
  obtain ⟨q,C,_,_,H,hclean⟩ := hcore W (by omega) hm' huw hcap'
  let d := layerDegree (coreIncidence C)
  have hc' : Fintype.card (↥C) = r := by simpa only [Fintype.card_coe] using H.size_eq
  have hd : LabeledMax (Fintype.card W-r) (comparisonCount W) d := H.labeled_max hclean huw
  obtain ⟨e,he⟩ := hrule (Fintype.card W) (by omega) (by omega) (comparisonCount W)
    hm' hcap' (↥C) hc' d hd
  simpa only [hsize,hc] using H.canonical_iso hclean huw _ e he

/-- In a noninteger slope regime, the two vertices are compared by the
explicit rational-deficit rule; this classifies all maximizers up to duality. -/
theorem eventual_sparse_affine (r : ℕ) (a b : ℚ) (hr : 2 ≤ r)
    (hlo : (r:ℚ)-1<a) (hhi : a<r) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V],
      n₀ ≤ Fintype.card V → (comparisonCount V:ℚ)=a*Fintype.card V+b →
      (MaximalAtCount V ↔ CanonicalUpToDual V (Fintype.card V-r)
        (selected r (Fintype.card V-r) (comparisonCount V) ((r:ℚ)-a))) := by
  obtain ⟨N₀,hRule⟩ := Filter.eventually_atTop.mp (eventual_labeled_affine hr a b hlo hhi)
  have hrule : ∃ n₀ : ℕ, ∀ n ≥ n₀, r ≤ n → ∀ m : ℕ, (m:ℚ)=a*n+b →
      m≤r*(n-r) → ∀ (A : Type) [DecidableEq A] [Fintype A], Fintype.card A = r →
      ∀ d : A → ℕ, LabeledMax (n-r) m d →
      ∃ e : Fin r ≃ A, d ∘ e = selected r (n-r) m ((r:ℚ)-a) := by
    refine ⟨N₀+r,?_⟩
    intro n hn hrn m hm _ A _ _ hAr d hd
    apply (hRule (n-r) (by omega) m ?_ A hAr d).mp hd
    rw [Nat.cast_sub hrn,sub_add_cancel]
    exact hm
  obtain ⟨M,hM⟩ :=
    eventual_canonical_via_rule r a b (by omega) hlo hhi.le
      (fun N m ↦ selected r N m ((r:ℚ)-a)) hrule
  obtain ⟨K,hK⟩ := exists_nat_ge ((b+(r:ℚ)^2)/((r:ℚ)-a))
  refine ⟨max r (max M K),?_⟩
  intro V _ _ _ hn hm
  let n := Fintype.card V
  have hrn : r ≤ n := by omega
  have hKn : (K:ℚ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
  have hgap := (div_le_iff₀ (sub_pos.mpr hhi)).mp (hK.trans hKn)
  have H : (comparisonCount V:ℚ) ≤ (r:ℚ)*((n:ℚ)-(r:ℚ)) := by
    change (comparisonCount V:ℚ)=a*n+b at hm
    rw [hm]
    nlinarith only [hgap]
  exact hM V (by omega) hm (by
    apply (Nat.cast_le (α := ℚ)).mp
    rw [Nat.cast_mul,Nat.cast_sub hrn]
    exact H)

/-- At integer slope with a fixed positive shortage, the canonical degrees
are the unique rounded balanced vector. -/
theorem eventual_sparse_shortfall (r c : ℕ) (hr : 0<r) (hc : 0<c) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V],
      n₀ ≤ Fintype.card V → comparisonCount V+c = r*(Fintype.card V-r) →
      (MaximalAtCount V ↔ CanonicalUpToDual V (Fintype.card V-r)
        (rounded r (comparisonCount V))) := by
  obtain ⟨N₀,hRule⟩ := Filter.eventually_atTop.mp (eventual_labeled_shortfall hr hc)
  let b : ℚ := -(r:ℚ)^2-c
  have hrule : ∃ n₀ : ℕ, ∀ n ≥ n₀, r ≤ n → ∀ m : ℕ, (m:ℚ)=(r:ℚ)*n+b →
      m≤r*(n-r) → ∀ (A : Type) [DecidableEq A] [Fintype A], Fintype.card A = r →
      ∀ d : A → ℕ, LabeledMax (n-r) m d →
      ∃ e : Fin r ≃ A, d ∘ e = rounded r m := by
    refine ⟨N₀+r,?_⟩
    intro n hn hrn m hm _ A _ _ hAr d hd
    apply (hRule (n-r) (by omega) m ?_ A hAr d).mp hd
    apply (Nat.cast_inj (R := ℚ)).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hrn,hm]
    dsimp [b]
    ring
  obtain ⟨M,hM⟩ := eventual_canonical_via_rule r (r:ℚ) b hr (by linarith) le_rfl
    (fun _ m ↦ rounded r m) hrule
  refine ⟨max M r,?_⟩
  intro V _ _ _ hn hm
  have hrn : r ≤ Fintype.card V := by omega
  have hq : ((comparisonCount V+c:ℕ):ℚ) = ((r*(Fintype.card V-r):ℕ):ℚ) :=
    congrArg (fun x : ℕ ↦ (x:ℚ)) hm
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hrn] at hq
  exact hM V (by omega) (by dsimp [b]; nlinarith only [hq]) (by omega)

/-- For r=1 the unique degree is the comparison count. -/
theorem eventual_sparse_singleton (a b : ℚ) (ha : 0<a) (ha' : a≤1) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V],
      n₀ ≤ Fintype.card V → (comparisonCount V:ℚ)=a*Fintype.card V+b →
      comparisonCount V ≤ Fintype.card V-1 →
      (MaximalAtCount V ↔ CanonicalUpToDual V (Fintype.card V-1)
        (fun _ : Fin 1 ↦ comparisonCount V)) := by
  have hrule : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n → ∀ m : ℕ, (m:ℚ)=a*n+b →
      m≤1*(n-1) → ∀ (A : Type) [DecidableEq A] [Fintype A], Fintype.card A = 1 →
      ∀ d : A → ℕ, LabeledMax (n-1) m d → ∃ e : Fin 1 ≃ A, d ∘ e = fun _ ↦ m := by
    refine ⟨0,?_⟩
    intro n _ _ m _ hm A _ _ hA d hd
    exact (labeled_iff_reindex (singleton_max (by simpa using hm)) hA d).mp hd
  obtain ⟨M,hM⟩ := eventual_canonical_via_rule 1 a b (by decide)
    (by simpa using ha) ha' (fun _ m _ ↦ m) hrule
  exact ⟨M,fun V _ _ _ hn hm hc ↦ hM V hn hm (by simpa using hc)⟩

#print axioms eventual_sparse_affine
#print axioms eventual_sparse_shortfall
#print axioms eventual_sparse_singleton
end
end KiwiLean.P6c.Structure
