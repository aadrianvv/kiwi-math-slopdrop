import KiwiLean.P6b.ChamberRows
import KiwiLean.P6a.OrderCount
import KiwiLean.P6a.GridVolume

/-! Integer mesh estimate for fixed row permutations, then summation
over chambers followed by the mesh limit at fixed graph size. -/
namespace KiwiLean.P6b.Chamber
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

theorem chain_extensions (n : ℕ) : extensions (Fin n) = 1 := by
  unfold extensions
  rw [Fintype.card_fin]
  refine Finset.card_eq_one.mpr ⟨fun i ↦ i.val,?_⟩
  ext w
  rw [mem_singleton,mem_filter,mem_orders]
  constructor
  · rintro ⟨⟨hm,hk⟩,hi⟩
    let g (i : Fin n) : Fin n := ⟨w i,by
      have hh := hk i
      have hp := i.isLt
      omega⟩
    have hg : StrictMono g := fun _ _ h ↦ hm.strictMono_of_injective hi h
    have hs := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg.injective,rfl⟩).2
    have H : g = id := (hg.range_inj_of_wellFoundedLT strictMono_id).mp
      (by rw [Set.range_eq_univ.mpr hs,Set.range_id])
    funext i
    exact congrArg Fin.val (congrFun H i)
  · rintro rfl
    exact ⟨⟨fun _ _ h ↦ h,fun i ↦ Nat.le_sub_one_of_lt i.isLt⟩,fun _ _ h ↦ Fin.ext h⟩

theorem chain_limit (n : ℕ) :
    Tendsto (fun L : ℕ ↦ ((orders (Fin n) L).card : ℝ) / (L:ℝ)^n)
      atTop (𝓝 (1 / (n.factorial:ℝ))) := by
  simpa only [Fintype.card_fin,chain_extensions,Nat.cast_one] using orders_limit (Fin n)

variable {I : Type} [Fintype I] [LinearOrder I] [Nonempty I] {m : I → ℕ}

/-- A fixed chamber: k colors at k*t positions, plus a single weakly
increasing list of length n in the mesh of cap K. No genericity of labels. -/
theorem fixed_chamber {A : Type} {t K n : ℕ}
    (ht : ∀ i, t < m i) (hn : ∑ i, m i = n)
    (S : Finset A) (rows : A → Rows m) (inj : Set.InjOn rows (S : Set A))
    (ok : ∀ a ∈ S, Fits ht K (rows a)) :
    S.card ≤ (Fintype.card I)^(Fintype.card I*t) * (orders (Fin n) K).card := by
  have he : (∑ i, depths m t i) + Fintype.card I*t = n := by
    calc
      _ = ∑ i, (depths m t i + t) := by rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
      _ = ∑ i, m i := sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (ht i).le
      _ = n := hn
  obtain ⟨J,hJ⟩ := serial (depths m t) _ _ he
  have h (a : ↥S) : Fits ht K (rows a.val) := ok a.val a.property
  have pick (a : ↥S) := merge_exists (high ht (rows a.val)) (h a).high_mono
  let e (a : ↥S) := (pick a).choose
  let out (a : ↥S) : ↥(orders (Fin n) K) :=
    ⟨encode ht (rows a.val) (e a) ∘ J,
      mem_orders.mpr (encode_valid (h a) (e := e a) (pick a).choose_spec.2 J hJ)⟩
  let code (a : ↥S) := (colors (e a),out a)
  have hc : Function.Injective code := by
    intro a b hab
    apply Subtype.ext
    apply inj a.property b.property
    have hw : colors (e a) = colors (e b) := congrArg Prod.fst hab
    have hh : out a = out b := congrArg Prod.snd hab
    apply encode_injective (h a) (h b) (pick a).choose_spec.1 (pick b).choose_spec.1 hw
    funext j
    obtain ⟨i,rfl⟩ := J.surjective j
    exact congrFun (congrArg (fun u : ↥(orders (Fin n) K) ↦ u.val) hh) i
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective code hc

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Sum any finite chamber cover before taking the mesh limit. Different
permutations may share tied points. The bound only needs a cover. -/
theorem grid_bound {Ω : Type} [Fintype Ω] (G : SimpleGraph V)
    (hn : ∑ i, m i = Fintype.card V)
    (T : Ω → ℕ) (ht : ∀ σ i, T σ < m i)
    (rows : Ω → (V → ℕ) → Rows m) (inj : ∀ σ, Function.Injective (rows σ))
    (cover : ∀ K x, x ∈ grid G K → ∃ σ, Fits (ht σ) K (rows σ x)) :
    gridVolume G ≤
      ((∑ σ, (Fintype.card I)^(Fintype.card I*T σ) : ℕ) : ℝ) / (Fintype.card V).factorial := by
  let n := Fintype.card V
  let B := ∑ σ, (Fintype.card I)^(Fintype.card I*T σ)
  have H (K : ℕ) : (grid G K).card ≤ B * (orders (Fin n) K).card := by
    let S (σ : Ω) := (grid G K).filter (fun x ↦ Fits (ht σ) K (rows σ x))
    have incl : grid G K ⊆ univ.biUnion S := by
      intro x hx
      obtain ⟨σ,hσ⟩ := cover K x hx
      exact mem_biUnion.mpr ⟨σ,mem_univ _,mem_filter.mpr ⟨hx,hσ⟩⟩
    refine (card_le_card incl).trans (Finset.card_biUnion_le.trans ?_)
    dsimp only [B]
    rw [sum_mul]
    apply sum_le_sum
    intro σ _
    exact fixed_chamber (ht σ) hn (S σ) (rows σ) (inj σ).injOn
      (fun _ hx ↦ (mem_filter.mp hx).2)
  have hlim := (chain_limit n).const_mul (B:ℝ)
  rw [mul_one_div] at hlim
  apply le_of_tendsto_of_tendsto' (gridVolume_limit G) hlim
  intro K
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast H K) (by positivity)

#print axioms fixed_chamber
#print axioms grid_bound
end
end KiwiLean.P6b.Chamber
