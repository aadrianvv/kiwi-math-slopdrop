import KiwiLean.R412.UsedRetain
import KiwiLean.R412.UsedSubdiagram

/-! A uniform one-cut refinement of a used diagram. Every gap in the
containing split gets a named midpoint and every used edge keeps
both halves. The edge/vertex incidence embeddings extend literally,
including for loops and parallel edges. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
namespace Diagram

variable {V E Y W L : Type*}

def bisect (H : Diagram V E) : Diagram (V ⊕ E) (E × Bool) where
  src e := if e.2 then .inr e.1 else .inl (H.src e.1)
  dst e := if e.2 then .inl (H.dst e.1) else .inr e.1

def IncidenceEmbedding.bisect {H : Diagram V E} {K : Diagram W L}
    (f : H.IncidenceEmbedding K) : H.bisect.IncidenceEmbedding K.bisect where
  vertex := Function.Embedding.sumMap f.vertex f.edge
  edge := Function.Embedding.prodMap f.edge (Function.Embedding.refl _)
  src := by
    rintro ⟨e,b⟩
    cases b
    · exact congrArg Sum.inl (f.src e)
    · rfl
  dst := by
    rintro ⟨e,b⟩
    cases b
    · rfl
    · exact congrArg Sum.inl (f.dst e)

namespace Split

variable {H : Diagram V E} (S : H.Split Y)

def doubleEntry (e : E) (j : Fin (2*(S.inner e).length+1)) : Y ⊕ S.Gap :=
  if h : j.val % 2 = 0 then
    .inr (S.gapAt e (j.val / 2) (by have := j.isLt; omega))
  else
    .inl ((S.inner e)[j.val/2]'(by have := j.isLt; omega))

theorem doubleEntry_even (e : E) (j : ℕ) (hj : j≤(S.inner e).length) :
    S.doubleEntry e ⟨2*j,by omega⟩ = .inr (S.gapAt e j hj) := by
  unfold doubleEntry
  rw [dite_eq_left (by dsimp;omega)]
  exact congrArg Sum.inr (congrArg
    (fun i : Fin ((S.inner e).length+1) => (⟨e,i⟩ : S.Gap)) (Fin.ext (by change (2*j)/2=j; omega)))

theorem doubleEntry_odd (e : E) (j : ℕ) (hj : j<(S.inner e).length) :
    S.doubleEntry e ⟨2*j+1,by omega⟩ = .inl ((S.inner e)[j]) := by
  unfold doubleEntry
  rw [dite_eq_right (by dsimp;omega)]
  congr 1
  exact getElem_congr_idx (by change (2*j+1)/2=j;omega)

theorem doubleEntry_view (e : E) (j : Fin (2*(S.inner e).length+1)) :
    S.doubleEntry e j = .inr (S.gapAt e (j.val/2) (by have := j.isLt;omega)) ∨
    ∃ k : Fin ((S.inner e).length), S.doubleEntry e j = .inl ((S.inner e)[k.val]) := by
  unfold doubleEntry
  split
  · exact .inl rfl
  · exact .inr ⟨⟨j.val/2,by rename_i h; have := j.isLt;omega⟩,rfl⟩

theorem doubleEntry_inj (e : E) : Function.Injective (S.doubleEntry e) := by
  intro i j h
  apply Fin.ext
  have bi := i.isLt
  have bj := j.isLt
  unfold doubleEntry at h
  split at h <;> split at h
  · have eq := congrArg (fun g : S.Gap => g.2.val) (Sum.inr.inj h)
    change i.val/2=j.val/2 at eq
    omega
  · contradiction
  · contradiction
  · have eq := (S.simple e).getElem_inj_iff.mp (Sum.inl.inj h)
    omega

def doubled : H.Split (Y ⊕ S.Gap) where
  vertex := ⟨fun v => .inl (S.vertex v),fun _ _ h => S.vertex.injective (Sum.inl.inj h)⟩
  inner e := List.ofFn (S.doubleEntry e)
  simple e := List.nodup_ofFn.mpr (S.doubleEntry_inj e)
  fresh e x hx u eq := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
    rcases S.doubleEntry_view e i with h|⟨k,h⟩
    · have bad := eq.trans (hi.symm.trans h)
      cases bad
    · exact S.fresh e _ (List.getElem_mem k.isLt) u (Sum.inl.inj (eq.trans (hi.symm.trans h)))
  disjoint e f x he hf := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp he
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hf
    rcases S.doubleEntry_view e i with h|⟨k,h⟩ <;> rcases S.doubleEntry_view f j with h'|⟨l,h'⟩
    · exact congrArg Sigma.fst (Sum.inr.inj ((hi.symm.trans h).symm.trans (hj.symm.trans h')))
    · have bad := (hi.symm.trans h).symm.trans (hj.symm.trans h')
      cases bad
    · have bad := (hi.symm.trans h).symm.trans (hj.symm.trans h')
      cases bad
    · have eq := Sum.inl.inj ((hi.symm.trans h).symm.trans (hj.symm.trans h'))
      exact S.disjoint e f _ (List.getElem_mem k.isLt) (eq.symm ▸ List.getElem_mem l.isLt)
  covers x := by
    rcases x with y|⟨e,j⟩
    · rcases S.covers y with ⟨u,hu⟩|⟨e,he⟩
      · exact .inl ⟨u,congrArg Sum.inl hu⟩
      · obtain ⟨i,hi,hx⟩ := List.mem_iff_getElem.mp he
        exact .inr ⟨e,List.mem_ofFn.mpr ⟨⟨2*i+1,by omega⟩,
          (S.doubleEntry_odd e i hi).trans (congrArg Sum.inl hx)⟩⟩
    · exact .inr ⟨e,List.mem_ofFn.mpr ⟨⟨2*j.val,by have := j.isLt;omega⟩,
        S.doubleEntry_even e j.val (Nat.le_of_lt_succ j.isLt)⟩⟩

@[simp] theorem doubled_len (e : E) : (S.doubled.inner e).length=2*(S.inner e).length+1 := by
  simp [doubled]

theorem doubled_at_even (e : E) (j : ℕ) (hj : j<(S.path e).length) :
    (S.doubled.path e)[2*j]'(by rw [S.doubled.path_length,S.doubled_len,S.path_length] at *;omega)
      = .inl ((S.path e)[j]) := by
  by_cases h0 : j=0
  · subst j
    rfl
  by_cases hf : j=(S.inner e).length+1
  · subst j
    have eq : 2*((S.inner e).length+1)=(S.doubled.inner e).length+1 := by
      rw [S.doubled_len];omega
    have hEnd : S.doubled.vertex (H.dst e) = Sum.inl (S.vertex (H.dst e)) := rfl
    simpa only [←eq,S.path_finish_at,hEnd] using S.doubled.path_finish_at e
  have hk : j-1<(S.inner e).length := by rw [S.path_length] at hj;omega
  let k : Fin ((S.inner e).length) := ⟨j-1,hk⟩
  have hki : j=k.val+1 := by dsimp [k];omega
  have hd : 2*k.val+1<(S.doubled.inner e).length := by rw [S.doubled_len];have := k.isLt;omega
  let J : Fin ((S.doubled.inner e).length) := ⟨2*k.val+1,hd⟩
  have hJ : 2*j=J.val+1 := by dsimp [J];omega
  have L := S.doubled.path_middle_at e J
  have R := S.path_middle_at e k
  have C : (S.doubled.inner e)[J.val] = .inl ((S.inner e)[k.val]) := by
    have hd' : 2*k.val+1<(List.ofFn (S.doubleEntry e)).length := by
      rw [List.length_ofFn];have := k.isLt;omega
    change (List.ofFn (S.doubleEntry e))[2*k.val+1]'hd' = _
    rw [List.getElem_ofFn]
    exact S.doubleEntry_odd e k.val k.isLt
  have res := L.trans (C.trans (congrArg Sum.inl R.symm))
  simpa only [←hJ,←hki] using res

theorem doubled_at_odd (e : E) (j : ℕ) (hj : j≤(S.inner e).length) :
    (S.doubled.path e)[2*j+1]'(by rw [S.doubled.path_length,S.doubled_len];omega)
      = .inr (S.gapAt e j hj) := by
  let J : Fin ((S.doubled.inner e).length) := ⟨2*j,by rw [S.doubled_len];omega⟩
  refine (S.doubled.path_middle_at e J).trans ?_
  have hd : 2*j<(List.ofFn (S.doubleEntry e)).length := by rw [List.length_ofFn];omega
  change (List.ofFn (S.doubleEntry e))[2*j]'hd = _
  rw [List.getElem_ofFn]
  exact S.doubleEntry_even e j hj

def doubledGap (e : S.Gap × Bool) : S.doubled.Gap :=
  ⟨e.1.1,⟨2*e.1.2.val+e.2.toNat,by
    rw [S.doubled_len]; have := e.1.2.isLt; have := Bool.toNat_le e.2; omega⟩⟩

theorem doubledGap_inj : Function.Injective S.doubledGap := by
  rintro ⟨⟨e,i⟩,b⟩ ⟨⟨f,j⟩,c⟩ eq
  have h : e=f := congrArg Sigma.fst eq
  subst f
  have p := congrArg (fun x : S.doubled.Gap => x.2.val) eq
  change 2*i.val+b.toNat=2*j.val+c.toNat at p
  cases b <;> cases c <;> simp at p
  · have t : i=j := Fin.ext (by omega)
    rw [t]
  · omega
  · omega
  · have t : i=j := Fin.ext (by omega)
    rw [t]

def doubledIncidence : S.diagram.bisect.IncidenceEmbedding S.doubled.diagram where
  vertex := Function.Embedding.refl _
  edge := ⟨S.doubledGap,S.doubledGap_inj⟩
  src := by
    rintro ⟨⟨e,j⟩,b⟩
    have ji := j.isLt
    cases b
    · exact (S.doubled_at_even e j.val (by rw [S.path_length];omega)).symm
    · exact (S.doubled_at_odd e j.val (by omega)).symm
  dst := by
    rintro ⟨⟨e,j⟩,b⟩
    have ji := j.isLt
    cases b
    · exact (S.doubled_at_odd e j.val (by omega)).symm
    · have hj : j.val+1<(S.path e).length := by rw [S.path_length];omega
      have hh := S.doubled_at_even e (j.val+1) hj
      have eq : 2*(j.val+1)=2*j.val+1+1 := by omega
      change Sum.inl ((S.path e)[j.val+1]'hj) =
        (S.doubled.path e)[2*j.val+1+1]'(by rw [S.doubled.path_length,S.doubled_len];omega)
      simpa only [eq] using hh.symm

#print axioms IncidenceEmbedding.bisect
#print axioms doubledIncidence

end Split
end Diagram
end KiwiLean.R412.Routing

