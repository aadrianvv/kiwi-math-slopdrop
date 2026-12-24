import KiwiLean.P6b.SplitOrders
import KiwiLean.P6b.LeaderTail

/-! Encoding each extension and a tuple of chain permutations by one
global permutation and the rank of the exceptional point in its chain. -/
namespace KiwiLean.P6b.Split
open KiwiLean.P6a KiwiLean.P6b.Tail Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
  [Fintype I] [DecidableEq I] {m : I → ℕ}

private abbrev Rankings (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] :=
  (orders V (Fintype.card V-1)).filter Function.Injective

private def shuffle (e : (Σ i, Fin (m i)) ≃ V) (w : Rankings V × Sample m) :
    V ↪ Fin (Fintype.card V) where
  toFun x := ⟨w.1.val (e (Equiv.sigmaCongrRight w.2 (e.symm x))), by
    have hu := (mem_orders.mp (mem_filter.mp w.1.property).1).2 (e (Equiv.sigmaCongrRight w.2 (e.symm x)))
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    omega⟩
  inj' := by
    intro x y he
    exact e.symm.injective ((Equiv.sigmaCongrRight w.2).injective (e.injective
      ((mem_filter.mp w.1.property).2 (congrArg Fin.val he))))

omit [Fintype I] [DecidableEq I] in
private theorem shuffles_range (F : Frame V I)
    (e : (Σ i, Fin (m i)) ≃ V) (hc : ∀ i j, F.c (e ⟨i,j⟩) = i)
    {f g : Rankings V} {σ τ : Sample m} (he : shuffle e (f,σ) = shuffle e (g,τ))
    (x : V) : ∃ y, F.c y = F.c x ∧ g.val y = f.val x := by
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective x
  let k := (σ i).symm j
  refine ⟨e ⟨i,τ i k⟩,by rw [hc,hc],?_⟩
  have hh := congrArg Fin.val (DFunLike.congr_fun he (e ⟨i,k⟩))
  change f.val (e (Equiv.sigmaCongrRight σ (e.symm (e ⟨i,k⟩)))) =
    g.val (e (Equiv.sigmaCongrRight τ (e.symm (e ⟨i,k⟩)))) at hh
  rw [Equiv.symm_apply_apply] at hh
  change f.val (e ⟨i,σ i k⟩) = g.val (e ⟨i,τ i k⟩) at hh
  simpa only [k,Equiv.apply_symm_apply] using hh.symm

theorem shuffle_bound (F : Frame V I)
    (e : (Σ i, Fin (m i)) ≃ V) (hc : ∀ i j, F.c (e ⟨i,j⟩) = i)
    (ho : ∀ x y, x < y ↔ F.cut x y) :
    extensions V * (∏ i, (m i).factorial) ≤
      (F.S.card+1)*(Fintype.card V).factorial := by
  have hr (f : Rankings V) {x y : V} (h : F.cut x y) : f.val x < f.val y := by
    have hh := mem_filter.mp f.property
    exact (mem_orders.mp hh.1).1.strictMono_of_injective hh.2 ((ho x y).mpr h)
  let code : Rankings V × Sample m → Fin (F.S.card+1) × (V ↪ Fin (Fintype.card V)) :=
    fun w ↦ (⟨(prior F.c F.p w.1.val).card,Nat.lt_succ_of_le
      (prior_card (F.before w.1.val (hr w.1)))⟩,shuffle e w)
  have hinj : Function.Injective code := by
    rintro ⟨f,σ⟩ ⟨g,τ⟩ he
    have heq : shuffle e (f,σ) = shuffle e (g,τ) := congrArg Prod.snd he
    have hfg : f = g := by
      exact Subtype.ext (ranked_unique (mem_filter.mp f.property).2
        (mem_filter.mp g.property).2 (F.ordered f.val (hr f)) (F.ordered g.val (hr g))
        (shuffles_range F e hc heq) (shuffles_range F e hc heq.symm)
        (congrArg Fin.val (congrArg Prod.fst he)))
    subst g
    have hστ : σ = τ := by
      funext i
      apply Equiv.ext
      intro j
      have hh := congrArg Fin.val (DFunLike.congr_fun heq (e ⟨i,j⟩))
      change f.val (e (Equiv.sigmaCongrRight σ (e.symm (e ⟨i,j⟩)))) =
        f.val (e (Equiv.sigmaCongrRight τ (e.symm (e ⟨i,j⟩)))) at hh
      rw [Equiv.symm_apply_apply] at hh
      have hx : (⟨i,σ i j⟩ : Σ i, Fin (m i)) = ⟨i,τ i j⟩ :=
        e.injective ((mem_filter.mp f.property).2 hh)
      exact eq_of_heq (Sigma.mk.inj hx).2
    rw [hστ]
  have h := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_embedding_eq,
    Fintype.card_fin,Nat.descFactorial_self,Fintype.card_coe,sample_card] at h
  exact h

#print axioms shuffle_bound
end
end KiwiLean.P6b.Split
