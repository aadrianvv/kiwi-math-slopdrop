import KiwiLean.P25a.GuardActions

/-! R408 §§2 and 5. Realize maps on all finite inputs by group
elements. The maps themselves need neither be invertible nor total
embeddings away from the state domain. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} {G H K : GroupOn α} {S T : Set α} {f g h d : α → α}
    {L P : Finset α}

/-- Equality of colours on every finite tuple from S. -/
def Agree (G : GroupOn α) (S : Set α) (f g : α → α) : Prop :=
  ∀ V : Finset α, (V : Set α) ⊆ S → ∃ p ∈ G, ∀ x ∈ V, p (f x) = g x

theorem Agree.refl (G : GroupOn α) (S : Set α) (f : α → α) : Agree G S f f :=
  fun _ _ => ⟨1,G.one_mem,fun _ _ => rfl⟩

theorem Agree.symm (e : Agree G S f g) : Agree G S g f := by
  intro V sub
  obtain ⟨p,hp,w⟩ := e V sub
  exact ⟨p⁻¹,G.inv_mem hp,fun x hx => p.symm_apply_eq.mpr (w x hx).symm⟩

theorem Agree.trans (e : Agree G S f g) (e' : Agree G S g h) : Agree G S f h := by
  intro V sub
  obtain ⟨p,hp,w⟩ := e V sub
  obtain ⟨q,hq,v⟩ := e' V sub
  exact ⟨q*p,G.mul_mem hq hp,fun x hx => (congrArg q (w x hx)).trans (v x hx)⟩

theorem Agree.mono (e : Agree G S f g) (sub : T ⊆ S) : Agree G T f g :=
  fun V hv => e V (hv.trans sub)

theorem Agree.weaken (e : Agree G S f g) (sub : G ≤ H) : Agree H S f g := by
  intro V hv
  obtain ⟨p,hp,w⟩ := e V hv
  exact ⟨p,sub hp,w⟩

theorem Agree.input (e : Agree G S f g) (u : Set.MapsTo h T S) :
    Agree G T (f ∘ h) (g ∘ h) := by
  classical
  intro V hv
  obtain ⟨p,hp,w⟩ := e (V.image h) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact u (hv hy))
  exact ⟨p,hp,fun x hx => w _ (mem_image_of_mem h hx)⟩

theorem Agree.iterate (e : Agree G S id f) (u : Set.MapsTo f S S) (n : ℕ) :
    Agree G S id f^[n] := by
  induction n with
  | zero => exact Agree.refl G S id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact ih.trans (e.input (u.iterate n))

/-- Push a change of input through d, while fixing the side entries
recorded in the output group. -/
def Lifts (G H : GroupOn α) (S : Set α) (d : α → α) : Prop :=
  ∀ (V : Finset α), (V : Set α) ⊆ S → ∀ p ∈ G, Set.MapsTo p (↑V : Set α) S →
    ∃ q ∈ H, ∀ z ∈ V, q (d z) = d (p z)

theorem Lifts.map (e : Lifts G H S d) (a : Agree G T f g)
    (u : Set.MapsTo f T S) (v : Set.MapsTo g T S) : Agree H T (d ∘ f) (d ∘ g) := by
  classical
  intro V hv
  obtain ⟨p,hp,w⟩ := a V hv
  obtain ⟨q,hq,b⟩ := e (V.image f) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact u (hv hx)) p hp (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [w x hx]
    exact v (hv hx))
  exact ⟨q,hq,fun x hx => (b _ (mem_image_of_mem f hx)).trans (congrArg d (w x hx))⟩

theorem Lifts.comp (e : Lifts G H S f) (e' : Lifts H K T g) (u : Set.MapsTo f S T) :
    Lifts G K S (g ∘ f) := by
  classical
  intro V hv p hp v
  obtain ⟨q,hq,w⟩ := e V hv p hp v
  obtain ⟨t,ht,b⟩ := e' (V.image f) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact u (hv hx)) q hq (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [w x hx]
    exact u (v hx))
  exact ⟨t,ht,fun x hx => (b _ (mem_image_of_mem f hx)).trans (congrArg g (w x hx))⟩

theorem Lifts.weaken (e : Lifts G H S f) (l : K ≤ G) (r : H ≤ G) : Lifts K G S f := by
  intro V hv p hp v
  obtain ⟨q,hq,w⟩ := e V hv p (l hp) v
  exact ⟨q,r hq,w⟩

/-- An iterated self-map with constant colour on all positive
powers, in the presence of the extra output guard. -/
structure Flow (G H : GroupOn α) (S : Set α) (d : α → α) : Prop where
  moves : Agree G S id d
  stable : Set.MapsTo d S S
  step : Agree H S d (d ∘ d)

namespace Flow
variable (p : Flow G H S d)
include p

theorem same {n : ℕ} (hn : 0 < n) : Agree H S d d^[n] := by
  induction n,hn using Nat.le_induction with
  | base => simpa only [Function.iterate_one] using Agree.refl H S d
  | succ n h ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have a := p.step.input (p.stable.iterate m)
    rw [Function.iterate_succ',Function.iterate_succ']
    rw [Function.iterate_succ'] at ih
    exact ih.trans a

theorem shifted {a i k l : ℕ} (norm : NormalIn H (guard G L)) (ak : a < k)
    (kl : k < l) (il : i < l) (ls : (L : Set α) ⊆ S) (ps : (P : Set α) ⊆ S)
    {u : Equiv.Perm α} (hu : u ∈ G)
    (base : ∀ z ∈ L, u (d^[a] z) = d^[i] z)
    (near : ∀ z ∈ P, u (d^[k] z) = d^[i] z)
    (far : ∀ z ∈ P, u (d^[l] z) = d^[l] z) :
    ∃ h ∈ H, ∀ z ∈ P, h z = d z := by
  classical
  have two := ((p.same (show 0 < k-a by omega)).symm.trans (p.same
    (show 0 < l-a by omega))) P ps
  obtain ⟨b,hb,bc⟩ := two
  obtain ⟨c,hc,cc⟩ := (p.same (show 0 < l-i by omega)).symm P ps
  let V := L ∪ P ∪ P.image d^[k-a] ∪ P.image d^[l-a] ∪ P.image d^[l-i]
  have sub (n) : (↑(P.image d^[n]) : Set α) ⊆ S := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact p.stable.iterate n (ps hz)
  have vs : (V : Set α) ⊆ S := by
    simp only [V,coe_union]
    exact Set.union_subset (Set.union_subset (Set.union_subset
      (Set.union_subset ls ps) (sub _)) (sub _)) (sub _)
  obtain ⟨r,hr,rw'⟩ := p.moves.iterate p.stable a V vs
  obtain ⟨s,hs,sw⟩ := p.moves.iterate p.stable i V vs
  let q := s⁻¹ * u * r
  have paste {z y : α} (hz : z ∈ V) (hy : y ∈ V) (h : u (d^[a] z) = d^[i] y) :
      q z = y := by
    apply s.symm_apply_eq.mpr
    exact (congrArg u (rw' z hz)).trans (h.trans (sw y hy).symm)
  have mem : q ∈ guard G L := by
    refine ⟨G.mul_mem (G.mul_mem (G.inv_mem hs) hu) hr,?_⟩
    intro z hz
    have zv : z ∈ V := by simp only [V,mem_union]; tauto
    exact paste zv zv (base z hz)
  refine ⟨c*(q*b*q⁻¹),H.mul_mem hc (norm q mem b hb),?_⟩
  intro z hz
  have z1 : d^[k-a] z ∈ V := by
    have h := mem_image_of_mem d^[k-a] hz
    simp only [V,mem_union]; tauto
  have z2 : d^[l-a] z ∈ V := by
    have h := mem_image_of_mem d^[l-a] hz
    simp only [V,mem_union]; tauto
  have z3 : d^[l-i] z ∈ V := mem_union_right _ (mem_image_of_mem _ hz)
  have back : q.symm z = d^[k-a] z := q.symm_apply_eq.mpr (paste z1
    (by simp only [V,mem_union]; tauto) (by
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le ak.le,near z hz])).symm
  have out := paste z2 z3 (by
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      Nat.add_sub_of_le (ak.trans kl).le,Nat.add_sub_of_le il.le,far z hz])
  change c (q (b (q.symm z))) = _
  rw [back,bc z hz,out,cc z hz]

end Flow
#print axioms Flow.shifted
end KiwiLean.P25b
