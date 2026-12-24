import KiwiLean.P25a.TraceCodes

/-! R407. Assemble the traces on a finite sample. For each coordinate
of a parameter tuple record its terminal region and that region's
inside code for the whole subtuple in it. A coordinate landing in the
sample itself records its actual address. Replacing the regions in
turn then preserves the truth of every test on the sample. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

universe u
variable {α : Type u} {G : GroupOn α} {k : ℕ} {σ τ : Type}
    {R : (σ ⊕ τ → α) → Prop}

theorem Rectangular.assemble [DecidableEq α] [Nonempty α] [Fintype σ] [Fintype τ]
    (r : Rectangular G (k+k) R) (split : Splits G k) (cl : Closed G) :
    ∃ (γ : Type u) (_ : Finite γ), ∀ W : Finset α, ∃ m ≤ (4*k+4)*(W.card+1),
      ∃ c : (τ → α) → τ → (Fin m ⊕ W) × Option γ,
      ∀ x x', c x = c x' → ∀ z : σ → α, (∀ i, z i ∈ W) →
      (R (Sum.elim z x) ↔ R (Sum.elim z x')) := by
  classical
  obtain ⟨γ,fin,chooseCode⟩ := r.trace
  refine ⟨γ,fin,fun W => ?_⟩
  obtain ⟨m,small,f,hf⟩ := split.regions cl W
  let addr (a : α) : Fin m ⊕ W := if ha : a ∈ W then .inr ⟨a,ha⟩ else .inl (f a)
  let Y (i : Fin m) : Set α := {a | addr a = Sum.inl i}
  have guard (i : Fin m) : Guarded G (k+k) (Y i) := by
    have eq : Y i = {z | f z = i} \ (W : Set α) := by
      ext z
      by_cases h : z ∈ W <;> simp [Y,addr,h]
    exact eq.symm ▸ (hf i).remove cl
  choose c good using fun i => chooseCode (Y i) (guard i)
  let mask (i : Fin m) (x : τ → α) (j : τ) := decide (addr (x j) = Sum.inl i)
  let label (x : τ → α) (a : Fin m ⊕ W) : Option γ :=
    Sum.elim (fun i => some (c i (mask i x) x)) (fun _ => none) a
  let key (x : τ → α) (j : τ) := (addr (x j),label x (addr (x j)))
  refine ⟨m,small,key,fun x x' same z inside => ?_⟩
  have pos (j) : addr (x j) = addr (x' j) := congrArg Prod.fst (congrFun same j)
  have masks (i) : mask i x = mask i x' := by
    funext j
    simp only [mask,pos]
  have code (i) {j : τ} (hit : addr (x j) = Sum.inl i) :
      c i (mask i x) x = c i (mask i x) x' := by
    have h : label x (addr (x j)) = label x' (addr (x' j)) :=
      congrArg Prod.snd (congrFun same j)
    rw [← pos,hit] at h
    change some (c i (mask i x) x) = some (c i (mask i x') x') at h
    rw [← masks] at h
    exact Option.some.inj h
  let update (S : Finset (Fin m)) (j : τ) :=
    if ∃ t ∈ S, addr (x j) = Sum.inl t then x' j else x j
  have stable (S) (j) : addr (update S j) = addr (x j) := by
    simp only [update]
    split
    · exact (pos j).symm
    · rfl
  have invariant (S) : R (Sum.elim z x) ↔ R (Sum.elim z (update S)) := by
    induction S using Finset.induction_on with
    | empty =>
      have eq : update ∅ = x := by ext j; simp [update]
      rw [eq]
    | @insert i S fresh ih =>
      apply ih.trans
      by_cases hit : ∃ j, addr (x j) = Sum.inl i
      · obtain ⟨j,hj⟩ := hit
        have u : InPart (Y i) (mask i x) x := fun _ h => of_decide_eq_true h
        have v : InPart (Y i) (mask i x) x' := fun t h =>
          (pos t).symm.trans (of_decide_eq_true h)
        have w : OutPart (Y i) (mask i x) (update S) := by
          intro t ht bad
          exact of_decide_eq_false ht ((stable S t).symm.trans bad)
        have off (t) : z t ∉ Y i := by simp [Y,addr,inside t]
        have act := good i (mask i x) x x' (update S) z u v w off (code i hj)
        have old : joinAt (mask i x) x (update S) = update S := by
          ext t
          by_cases eq : addr (x t) = Sum.inl i
          · simp [joinAt,mask,update,eq,fresh]
          · simp [joinAt,mask,eq]
        have next : joinAt (mask i x) x' (update S) = update (insert i S) := by
          ext t
          by_cases eq : addr (x t) = Sum.inl i
          · simp [joinAt,mask,update,eq]
          · simp [joinAt,mask,update,eq]
        rwa [old,next] at act
      · push Not at hit
        have eq : update (insert i S) = update S := by
          ext j
          simp [update,hit j]
        rw [eq]
  have last : update univ = x' := by
    ext j
    by_cases mem : x j ∈ W
    · have e := pos j
      by_cases mem' : x' j ∈ W
      · simp only [addr,dite_eq_left mem,dite_eq_left mem',Sum.inr.injEq] at e
        have eq : x j = x' j := congrArg Subtype.val e
        simp [update,eq]
      · simp [addr,mem,mem'] at e
    · simp [update,addr,mem]
  simpa only [last] using invariant univ

#print axioms Rectangular.assemble
end KiwiLean.P25a
