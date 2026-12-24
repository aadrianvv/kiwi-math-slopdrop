import KiwiLean.R412.ClockPrefix

/-!
# R412: the clock can be generated forwards

At each level, choose valid colorings from the finite partition
batches, then form the new metric. Only now is the next carrier
family sampled. No existence of a globally consistent history is
required as input. Validity of the resulting LP tests is separate.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Clock
open Parameters Shifts

variable {X I : Type*} [Fintype X] [DecidableEq X] {M N m j : ℕ} {C : Clock X I M N m}
  {W : History X M}

structure Ready (C : Clock X I M N m) (W : History X M) (j : ℕ) : Prop where
  carriers : W.tower.valid (C.delta W) C.u j
  next : ∀ i < j, W.previous (i+1) = C.delta W i
  valid : ∀ i < j, (C.level W i).valid (W.colors i) (C.v i) (alpha M)

theorem Ready.use_colors (H : C.Ready W j) (c : Colors X (Cell X M) M) :
    C.Ready (update W j c) j := by
  have he (i : ℕ) (hi : i < j) : C.delta (update W j c) i = C.delta W i := by
    simp only [delta,update,Function.update_of_ne hi.ne]
    rfl
  refine ⟨⟨H.carriers.1,fun i hi => ?_⟩,fun i hi => ?_,fun i hi => ?_⟩
  · rw [he i hi]
    exact H.carriers.2 i hi
  · rw [he i hi]
    exact H.next i hi
  · simp only [update,Function.update_of_ne hi.ne]
    exact H.valid i hi

theorem Ready.extend (H : C.Ready W j)
    (hc : (C.level W j).valid (W.colors j) (C.v j) (alpha M))
    {q : Fin M → X → X} {p : X → Fin M}
    (hq : Partitions (C.delta W j) (C.u j) M q)
    (hp : ∀ x w, pdist (C.delta W j) x w ≤ C.u j/(8*M) → q (p x) w = q (p x) x) :
    C.Ready (append W j (C.delta W j) q p) (j+1) := by
  let D := C.delta W j
  refine ⟨⟨?_,fun i hi => ?_⟩,fun i hi => ?_,fun i hi => ?_⟩
  · rw [(append_agrees W j D q p le_rfl).c 0 (Nat.zero_le _)]
    exact H.carriers.1
  · have hi' := Nat.le_of_lt_succ hi
    rw [C.append_delta _ _ _ _ _ hi']
    rcases hi'.eq_or_lt with rfl|hl
    · simp only [append,Function.update_self]
      exact ⟨hq,hp⟩
    · have ha := append_agrees W j D q p hl
      rw [ha.c _ le_rfl,ha.p _ le_rfl]
      exact H.carriers.2 i hl
  · have hi' := Nat.le_of_lt_succ hi
    rw [C.append_delta _ _ _ _ _ hi']
    rcases hi'.eq_or_lt with rfl|hl
    · exact Function.update_self _ _ _
    · rw [append_previous _ _ _ _ _ hl,H.next i hl]
  · have hi' := Nat.le_of_lt_succ hi
    rw [C.level_eq (append_agrees _ _ _ _ _ hi') (append_previous _ _ _ _ _ hi')]
    rcases hi'.eq_or_lt with rfl|hl
    · exact hc
    · exact H.valid i hl

variable {k : ℕ} {A : Clock X I (4096*k) N m}

theorem Input.build_prefix (H : A.Input) (z : X) (D : PseudoMetricSpace X)
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) (hj : j ≤ N+1) :
    ∃ W, A.Ready W j ∧ W.previous 0 = D := by
  induction j with
  | zero =>
    let T : Tower X (4096*k) := ⟨z,fun _ _ _ => z,fun _ _ => ⟨0,H.hm⟩⟩
    let W : History X (4096*k) := ⟨T,fun _ => ⟨fun _ _ => z,fun _ _ _ => z⟩,fun _ => D⟩
    exact ⟨W,⟨⟨fun _ _ _ => rfl,fun _ h => by omega⟩,fun _ h => by omega,
      fun _ h => by omega⟩,rfl⟩
  | succ j ih =>
    obtain ⟨W,hW,hD⟩ := ih (by omega)
    have hs := H.scales (Nat.le_of_succ_le_succ hj)
    obtain ⟨c,hc⟩ := (A.level W j).colors_exist hs.width_pos hs.alpha_pos hk hn
    let U := update W j c
    have hu : (A.level U j).valid (U.colors j) (A.v j) (alpha (4096*k)) := by
      simp only [U,update,Function.update_self]
      exact hc
    obtain ⟨q,hq⟩ := exists_partitions (A.delta U j) hs.small_pos hk hn
    choose p hp using hq.2.1
    exact ⟨_,(hW.use_colors c).extend hu hq hp,
      (append_previous U j _ q p (Nat.zero_le _)).trans hD⟩

theorem Input.build (H : A.Input) (z : X) (D : PseudoMetricSpace X)
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ W, A.Complete W ∧ W.previous 0 = D := by
  obtain ⟨W,hW,hD⟩ := H.build_prefix z D hk hn (j := N+1) le_rfl
  exact ⟨W,⟨⟨hW.carriers.1,fun _ hi => hW.carriers.2 _ (by omega)⟩,
    fun _ hi => hW.next _ (by omega),fun _ hi => hW.valid _ (by omega)⟩,hD⟩

end KiwiLean.R412.Bump.Clock
