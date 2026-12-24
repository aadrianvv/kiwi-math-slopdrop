
import KiwiLean.R412.ShortRoute

/-! The exact gap-cut lemma for a finite subdivision. Two unused
gaps of one original edge isolate the intervening internal vertices.
Thus a connected used diagram meeting an old vertex is a prefix and/or
suffix on each original edge. An isolated inner run can occur only
when every used gap is on that run. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
namespace Diagram.Split

variable {V E Y : Type*} {H : Diagram V E} (S : H.Split Y)

abbrev gapAt (e : E) (i : ℕ) (hi : i≤(S.inner e).length) : S.Gap :=
  ⟨e,⟨i,by omega⟩⟩

theorem path_start_at (e : E) :
    (S.path e)[0]'(by rw [S.path_length];omega) = S.vertex (H.src e) := rfl

theorem path_finish_at (e : E) :
    (S.path e)[(S.inner e).length+1]'(by rw [S.path_length];omega) = S.vertex (H.dst e) := by
  change ((S.inner e)++[S.vertex (H.dst e)])[(S.inner e).length]'(by simp)=_
  rw [List.getElem_append_right le_rfl]
  simp

theorem path_middle_at (e : E) (i : Fin ((S.inner e).length)) :
    (S.path e)[i.val+1]'(by rw [S.path_length];omega) = (S.inner e)[i.val] := by
  change ((S.inner e)++[S.vertex (H.dst e)])[i.val]'(by simpa only [List.length_append,List.length_cons,List.length_nil] using Nat.lt_succ_of_lt i.isLt)=_
  rw [List.getElem_append_left i.isLt]

def slice (e : E) (lo hi : ℕ) (x : Y) : Prop :=
  ∃ k : Fin ((S.inner e).length), lo≤k.val ∧ k.val<hi ∧ (S.inner e)[k.val]=x

theorem vertex_not_slice (e : E) (lo hi : ℕ) (u : V) : ¬S.slice e lo hi (S.vertex u) := by
  rintro ⟨i,_,_,hp⟩
  exact S.fresh e _ (List.getElem_mem i.isLt) u hp.symm

theorem slice_path_iff {e f : E} {lo hi k : ℕ} (hhi : hi≤(S.inner e).length)
    (hk : k<(S.path f).length) :
    S.slice e lo hi ((S.path f)[k]) ↔ e=f ∧ lo<k ∧ k≤hi := by
  by_cases h0 : k=0
  · subst k
    rw [S.path_start_at]
    exact ⟨fun h => (S.vertex_not_slice e lo hi _ h).elim,by omega⟩
  by_cases hlast : k=(S.inner f).length+1
  · subst k
    rw [S.path_finish_at]
    refine ⟨fun h => (S.vertex_not_slice e lo hi _ h).elim,?_⟩
    rintro ⟨rfl,_,hh⟩
    omega
  have klt : k≤(S.inner f).length := by rw [S.path_length] at hk;omega
  let j : Fin ((S.inner f).length) := ⟨k-1,by omega⟩
  have hj : k=j.val+1 := by dsimp [j];omega
  have hmid : (S.path f)[k]=(S.inner f)[j.val] := by
    simpa only [← hj] using S.path_middle_at f j
  rw [hmid]
  constructor
  · rintro ⟨i,hi,h'i,hmem⟩
    have eq : e=f := S.disjoint e f _ (List.getElem_mem i.isLt)
      (hmem.symm ▸ List.getElem_mem j.isLt)
    subst f
    have he := (S.simple e).getElem_inj_iff.mp hmem
    exact ⟨rfl,by omega,by omega⟩
  · rintro ⟨rfl,h₁,h₂⟩
    exact ⟨j,by omega,by omega,rfl⟩

theorem slice_src_iff {e : E} {lo hi : ℕ} (hhi : hi≤(S.inner e).length) (g : S.Gap) :
    S.slice e lo hi (S.diagram.src g) ↔ e=g.1 ∧ lo<g.2.val ∧ g.2.val≤hi :=
  S.slice_path_iff hhi (by rw [S.path_length];have := g.2.isLt;omega)

theorem slice_dst_iff {e : E} {lo hi : ℕ} (hhi : hi≤(S.inner e).length) (g : S.Gap) :
    S.slice e lo hi (S.diagram.dst g) ↔ e=g.1 ∧ lo≤g.2.val ∧ g.2.val<hi := by
  change S.slice e lo hi ((S.path g.1)[g.2.val+1]'(by rw [S.path_length];have := g.2.isLt;omega)) ↔ _
  rw [S.slice_path_iff hhi]
  constructor <;> rintro ⟨h,a,b⟩ <;> exact ⟨h,by omega,by omega⟩

theorem slice_stable {U : Finset S.Gap} {e : E} {lo hi : ℕ}
    (hlo : lo≤(S.inner e).length) (hhi : hi≤(S.inner e).length)
    (noLo : S.gapAt e lo hlo∉U) (noHi : S.gapAt e hi hhi∉U) :
    S.diagram.Stable U (S.slice e lo hi) := by
  intro g hg
  rw [S.slice_src_iff hhi,S.slice_dst_iff hhi]
  rcases g with ⟨f,k⟩
  by_cases h : e=f
  · subst f
    have hL : k.val≠lo := by
      intro H
      apply noLo
      have eq : (⟨e,k⟩ : S.Gap)=S.gapAt e lo hlo :=
        congrArg (fun j : Fin ((S.inner e).length+1) => (⟨e,j⟩ : S.Gap)) (Fin.ext H)
      rwa [←eq]
    have hH : k.val≠hi := by
      intro H
      apply noHi
      have eq : (⟨e,k⟩ : S.Gap)=S.gapAt e hi hhi :=
        congrArg (fun j : Fin ((S.inner e).length+1) => (⟨e,j⟩ : S.Gap)) (Fin.ext H)
      rwa [←eq]
    simp only [true_and]
    omega
  · simp [h]

theorem prefix_or_suffix_of_vertex {U : Finset S.Gap} {e : E} {k : ℕ}
    (hk : k≤(S.inner e).length) (he : S.gapAt e k hk∈U)
    {u : V} (h : S.diagram.Linked U (S.vertex u) (S.diagram.src (S.gapAt e k hk))) :
    (∀ i (hi : i≤k), S.gapAt e i (hi.trans hk)∈U) ∨
    (∀ j, k≤j → ∀ hj : j≤(S.inner e).length, S.gapAt e j hj∈U) := by
  by_contra! hbad
  obtain ⟨i,hi,noI⟩ := hbad.1
  obtain ⟨j,hkj,hj,noJ⟩ := hbad.2
  have hik : i<k := hi.lt_of_ne (by intro eq; subst i; exact noI he)
  have hkj' : k<j := hkj.lt_of_ne (by intro eq; subst j; exact noJ he)
  have stable := S.slice_stable (hi.trans hk) hj noI noJ
  have inside : S.slice e i j (S.diagram.src (S.gapAt e k hk)) :=
    (S.slice_src_iff hj _).mpr ⟨rfl,hik,hkj'.le⟩
  exact S.vertex_not_slice e i j u ((h _ stable).mpr inside)

theorem force_same_slice {U : Finset S.Gap} {e : E} {lo hi k : ℕ}
    (hlo : lo≤(S.inner e).length) (hhi : hi≤(S.inner e).length)
    (hk : k≤(S.inner e).length) (noLo : S.gapAt e lo hlo∉U) (noHi : S.gapAt e hi hhi∉U)
    (hlk : lo<k) (hkh : k≤hi) {g : S.Gap}
    (h : S.diagram.Linked U (S.diagram.src (S.gapAt e k hk)) (S.diagram.src g)) :
    e=g.1 ∧ lo<g.2.val ∧ g.2.val≤hi := by
  have H := (S.slice_src_iff hhi (S.gapAt e k hk)).mpr ⟨rfl,hlk,hkh⟩
  exact (S.slice_src_iff hhi _).mp ((h _ (S.slice_stable hlo hhi noLo noHi)).mp H)

theorem single_old_edge_of_no_end_gaps {U : Finset S.Gap}
    (conn : ∀ g∈U, ∀ h∈U, S.diagram.Linked U (S.diagram.src g) (S.diagram.src h))
    (noFirst : ∀ e, S.gapAt e 0 (Nat.zero_le _)∉U)
    (noLast : ∀ e, S.gapAt e (S.inner e).length le_rfl∉U)
    {e : E} {k : ℕ} (hk : k≤(S.inner e).length) (he : S.gapAt e k hk∈U) :
    ∀ g∈U, e=g.1 := by
  intro g hg
  have h0 : 0<k := Nat.pos_of_ne_zero (by intro H; subst k; exact noFirst e he)
  exact (S.force_same_slice (Nat.zero_le _) le_rfl hk (noFirst e) (noLast e)
    h0 hk (conn _ he g hg)).1

theorem interior_run_convex {U : Finset S.Gap} {e : E}
    (conn : ∀ g∈U, ∀ h∈U, S.diagram.Linked U (S.diagram.src g) (S.diagram.src h))
    (noFirst : S.gapAt e 0 (Nat.zero_le _)∉U)
    {a b k : ℕ} (ha : a≤(S.inner e).length) (hb : b≤(S.inner e).length)
    (hA : S.gapAt e a ha∈U) (hB : S.gapAt e b hb∈U) (hak : a≤k) (hkb : k≤b) :
    S.gapAt e k (hkb.trans hb)∈U := by
  by_contra! no
  have h0 : 0<a := Nat.pos_of_ne_zero (by intro H; subst a; exact noFirst hA)
  have hkl : k<b := hkb.lt_of_ne (by intro H; subst b; exact no hB)
  have HH := S.force_same_slice (Nat.zero_le _) (hkb.trans hb) ha noFirst no h0 hak
    (conn _ hA _ hB)
  exact (not_le_of_gt hkl) HH.2.2

#print axioms prefix_or_suffix_of_vertex
#print axioms single_old_edge_of_no_end_gaps
#print axioms interior_run_convex

end Diagram.Split
end KiwiLean.R412.Routing

