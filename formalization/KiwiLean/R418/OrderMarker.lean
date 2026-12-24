import KiwiLean.R418.OrderWitness

/-! Read the order of arbitrarily many actual markers from a single
finite pair of ordered side-pads, even if the basic permutation action
has no definable binary order. -/
namespace KiwiLean.R418

variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private def fillPair {n : ℕ} (u : Fin n) (p : Fin (n+1) ↪o ι) (x y : ι) (j : Fin (n+1)) :=
  if j = u.castSucc then x else if j = u.succ then y else p j

private lemma strict_fillPair {n : ℕ} (u : Fin n) (p : Fin (n+1) ↪o ι) (x y : ι) (hxy : x < y)
    (left : ∀ j, j < u.castSucc → p j < x) (right : ∀ j, u.succ < j → y < p j) :
    StrictMono (fillPair u p x y) := by
  intro a b hab
  have uc : u.castSucc.val = u.val := rfl
  have us : u.succ.val = u.val+1 := rfl
  have huu : u.castSucc ≠ u.succ := by omega
  by_cases ha : a = u.castSucc
  · subst a
    have hb : b ≠ u.castSucc := hab.ne.symm
    by_cases hc : b = u.succ
    · subst b; simpa [fillPair,huu.symm] using hxy
    · simpa only [fillPair,ite_true,hb,hc,ite_false] using hxy.trans (right b (by omega))
  · by_cases hb : a = u.succ
    · subst a
      have hd : b ≠ u.castSucc := by omega
      have he : b ≠ u.succ := hab.ne.symm
      simpa only [fillPair,huu.symm,ite_false,ite_true,hd,he] using right b hab
    · by_cases hc : b = u.castSucc
      · subst b; simpa only [fillPair,ha,hb,ite_false,ite_true] using left a hab
      · by_cases hd : b = u.succ
        · subst b; simpa only [fillPair,ha,hb,huu.symm,ite_false,ite_true] using
            (left a (by omega)).trans hxy
        · simpa only [fillPair,ha,hb,hc,hd,ite_false] using p.strictMono hab

/-- The order on the marker set is forced on fixing just the extreme pads.
The two unused entries of `p` are placeholders for the moving marker pair;
neither appears in the pointwise stabilizer requirements. -/
theorem order_on_markers (I : ι ↪ α) (J : Set ι) {n k : ℕ} (u : Fin n)
    (witness : ∀ p q : Fin (n+1) ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      ¬MatchOrbit G ∅ (I ∘ p) ((I ∘ q) ∘ Equiv.swap u.castSucc u.succ))
    (p : Fin (n+1) ↪o ι) (m : Fin k ↪o ι) (hp : ∀ t, p t ∈ J) (hm : ∀ t, m t ∈ J)
    (left : ∀ t, t < u.castSucc → ∀ i, p t < m i) (right : ∀ t, u.succ < t → ∀ i, m i < p t)
    (g : Equiv.Perm α) (hg : g ∈ G)
    (fix : ∀ t, t ≠ u.castSucc → t ≠ u.succ → g (I (p t)) = I (p t)) {a b c d : Fin k}
    (h1 : g (I (m a)) = I (m c)) (h2 : g (I (m b)) = I (m d)) (hab : a < b) : c < d := by
  have hcd : c ≠ d := fun H => hab.ne (m.injective (I.injective (g.injective
    (h1.trans ((congrArg (fun t => I (m t)) H).trans h2.symm)))))
  by_contra! hdc
  have hrev : d < c := lt_of_le_of_ne hdc hcd.symm
  let list (a b : Fin k) (h : a < b) : Fin (n+1) ↪o ι :=
    OrderEmbedding.ofStrictMono _ (strict_fillPair u p (m a) (m b) (m.strictMono h) (fun j hj => left j hj a)
      (fun j hj => right j hj b))
  have inJ (a b : Fin k) (hab : a < b) (j) : list a b hab j ∈ J := by
    change fillPair u p (m a) (m b) j ∈ J
    unfold fillPair; split_ifs <;> first | exact hm _ | exact hp _
  apply witness (list a b hab) (list d c hrev) (inJ a b hab) (inJ d c hrev)
  refine ⟨g,hg,by simp,?_⟩
  intro j
  change g (I (fillPair u p (m a) (m b) j)) =
    I (fillPair u p (m d) (m c) (Equiv.swap u.castSucc u.succ j))
  have hne : u.succ ≠ u.castSucc := by intro e; have h := congrArg Fin.val e; change u.val+1=u.val at h; omega
  by_cases hj : j = u.castSucc
  · subst j; simpa [fillPair,hne] using h1
  · by_cases hk : j = u.succ
    · subst j; simpa [fillPair,hne] using h2
    · simpa [Equiv.swap_apply_of_ne_of_ne hj hk,fillPair,hj,hk] using fix j hj hk

end KiwiLean.R418
