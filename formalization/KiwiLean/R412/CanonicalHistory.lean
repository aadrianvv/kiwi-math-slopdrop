import KiwiLean.R412.CanonicalCarrier
import KiwiLean.R412.ClockConstruction

/-!
# R412: the adaptive history respects self-represented carrier labels

At each append we explicitly relabel the new partition. Old colors
and the entire history up to that level are untouched. Thus the
executable seed convention can be enforced before choosing the next
metric, not by changing a completed history after the fact.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Clock
open Parameters Shifts Tower

variable {X I : Type*} [Fintype X] [DecidableEq X] {M N m j : ℕ} {vertices : List X}
  {W : History X M} {C : Clock X I M N m}

omit [Fintype X] in
lemma named_append (H : W.tower.SelfNamed) (hv : ∀ x, x ∈ vertices) (j : ℕ)
    (D : PseudoMetricSpace X) (q : Fin M → X → X) (p : X → Fin M) :
    (append W j D (code vertices q) p).tower.SelfNamed := by
  intro h i x
  by_cases hh : h = j+1
  · subst h
    simp only [append,Function.update_self]
    exact code_idem hv q i x
  simp only [append,Function.update_of_ne hh]
  exact H h i x

theorem Ready.code_extend (H : C.Ready W j) (hv : ∀ x, x ∈ vertices)
    (hc : (C.level W j).valid (W.colors j) (C.v j) (alpha M))
    {q : Fin M → X → X} {p : X → Fin M}
    (hq : Partitions (C.delta W j) (C.u j) M q)
    (hp : ∀ x w, pdist (C.delta W j) x w ≤ C.u j/(8*M) → q (p x) w = q (p x) x) :
    C.Ready (append W j (C.delta W j) (code vertices q) p) (j+1) :=
  H.extend hc (code_partitions hv hq)
    (fun x w h => (label_eq hv _ _ _).mpr (hp x w h))

variable {k : ℕ} {A : Clock X I (4096*k) N m}

theorem Input.build_named_prefix (H : A.Input) (z : X) (D : PseudoMetricSpace X)
    (hv : ∀ x, x ∈ vertices) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) (hj : j ≤ N+1) :
    ∃ W, A.Ready W j ∧ W.previous 0 = D ∧ W.tower.SelfNamed := by
  induction j with
  | zero =>
    let T : Tower X (4096*k) := ⟨z,fun _ _ _ => z,fun _ _ => ⟨0,H.hm⟩⟩
    let W : History X (4096*k) := ⟨T,fun _ => ⟨fun _ _ => z,fun _ _ _ => z⟩,fun _ => D⟩
    exact ⟨W,⟨⟨fun _ _ _ => rfl,fun _ h => by omega⟩,fun _ h => by omega,
      fun _ h => by omega⟩,rfl,fun _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨W,hW,hD,hname⟩ := ih (by omega)
    have hs := H.scales (Nat.le_of_succ_le_succ hj)
    obtain ⟨c,hc⟩ := (A.level W j).colors_exist hs.width_pos hs.alpha_pos hk hn
    let U := update W j c
    have hu : (A.level U j).valid (U.colors j) (A.v j) (alpha (4096*k)) := by
      simp only [U,update,Function.update_self]
      exact hc
    obtain ⟨q,hq⟩ := exists_partitions (A.delta U j) hs.small_pos hk hn
    choose p hp using hq.2.1
    exact ⟨_,(hW.use_colors c).code_extend hv hu hq hp,
      (append_previous U j _ (code vertices q) p (Nat.zero_le _)).trans hD,
      named_append (W := U) hname hv j _ q p⟩

theorem Input.build_named (H : A.Input) (z : X) (D : PseudoMetricSpace X)
    (hv : ∀ x, x ∈ vertices) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ W, A.Complete W ∧ W.previous 0 = D ∧ W.tower.SelfNamed := by
  obtain ⟨W,hW,hD,hname⟩ := H.build_named_prefix z D hv hk hn (j := N+1) le_rfl
  exact ⟨W,⟨⟨hW.carriers.1,fun _ hi => hW.carriers.2 _ (by omega)⟩,
    fun _ hi => hW.next _ (by omega),fun _ hi => hW.valid _ (by omega)⟩,hD,hname⟩

#print axioms Input.build_named
end KiwiLean.R412.Bump.Clock
