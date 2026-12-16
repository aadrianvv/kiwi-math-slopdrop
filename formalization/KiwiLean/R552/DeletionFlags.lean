import KiwiLean.R552.FreeGraph

/-! # Oriented flags for the exact deletion comparison

Deleting the edge covering a chosen covered neighbor of a free vertex
is bijective with adding the last edge of a free oriented wedge. In
particular each choice of the covered neighbor is counted once, not
twice. This is the counting part of PROOF.md §1.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

@[ext] structure DeleteFlag (G : SimpleGraph V) (t : ℕ) where
  large : SizedMatching G (t+1)
  u : V
  v : V
  w : V
  hu : u ∈ free large.1
  huv : G.Adj u v
  marked : s(v,w) ∈ large.1

@[ext] structure InsertFlag (G : SimpleGraph V) (t : ℕ) where
  small : SizedMatching G t
  u : V
  v : V
  w : V
  hu : u ∈ free small.1
  hv : v ∈ free small.1
  hw : w ∈ free small.1
  huv : G.Adj u v
  hvw : G.Adj v w
  hwu : w ≠ u

namespace DeleteFlag

variable {t : ℕ} (p : DeleteFlag G t)

def remove : InsertFlag G t :=
  let J := p.large.1.erase s(p.v,p.w)
  let marked := p.large.2.1.insertable_erase p.marked
  let h := insertable_mk.mp marked
  { small := ⟨J,p.large.2.1.mono (Finset.erase_subset _ _), by
      rw [Finset.card_erase_of_mem p.marked,p.large.2.2,Nat.add_sub_cancel]⟩
    u := p.u
    v := p.v
    w := p.w
    hu := mem_free.mpr fun e he => mem_free.mp p.hu e (Finset.mem_of_mem_erase he)
    hv := h.2.1
    hw := h.2.2
    huv := p.huv
    hvw := h.1
    hwu := fun he => mem_free.mp p.hu _ p.marked (Sym2.mem_iff.mpr (Or.inr he.symm)) }

end DeleteFlag

namespace InsertFlag

variable {t : ℕ} (p : InsertFlag G t)

theorem legal : Insertable G p.small.1 s(p.v,p.w) :=
  insertable_mk.mpr ⟨p.hvw,p.hv,p.hw⟩

def add : DeleteFlag G t where
  large := ⟨insert s(p.v,p.w) p.small.val,p.legal.isMatching p.small.2.1,
    by rw [Finset.card_insert_of_notMem p.legal.notMem,p.small.2.2]⟩
  u := p.u
  v := p.v
  w := p.w
  hu := by
    refine mem_free.mpr fun e he => ?_
    rcases Finset.mem_insert.mp he with rfl | he
    · exact fun h => (Sym2.mem_iff.mp h).elim p.huv.ne p.hwu.symm
    · exact mem_free.mp p.hu _ he
  huv := p.huv
  marked := Finset.mem_insert_self _ _

end InsertFlag

def flagEquiv (G : SimpleGraph V) (t : ℕ) : DeleteFlag G t ≃ InsertFlag G t where
  toFun := DeleteFlag.remove
  invFun := InsertFlag.add
  left_inv p := by
    apply DeleteFlag.ext
    · exact Subtype.ext (Finset.insert_erase p.marked)
    · rfl
    · rfl
    · rfl
  right_inv p := by
    apply InsertFlag.ext
    · exact Subtype.ext (Finset.erase_insert p.legal.notMem)
    · rfl
    · rfl
    · rfl

variable (G)

abbrev CoveredNeighbor (M : Finset (Sym2 V)) (u : V) :=
  {v : V // v ∈ covered M ∧ G.Adj u v}

omit [Fintype V] in
private theorem unique_partner {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {v : V} (hv : v ∈ covered M) : ∃! w, s(v,w) ∈ M := by
  obtain ⟨e,he,hv⟩ := mem_covered.mp hv
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hv
  refine ⟨w,he,fun u hu => ?_⟩
  have heq : s(v,u) = s(v,w) :=
    hM.eq_of_incident hu he (v := v) (Sym2.mem_iff.mpr (Or.inl rfl)) (Sym2.mem_iff.mpr (Or.inl rfl))
  rcases Sym2.eq_iff.mp heq with heq | heq
  · exact heq.2
  · exact heq.2.trans heq.1

/-- Left-hand flags first choose exactly one covered neighbor. -/
def deleteIndex (t : ℕ) :
    DeleteFlag G t ≃
      Σ M : SizedMatching G (t+1), Σ u : (↑(free M.1) : Type _), CoveredNeighbor G M.1 u where
  toFun p := ⟨p.large,⟨p.u,p.hu⟩,⟨p.v,mem_covered.mpr ⟨_,p.marked,by simp⟩,p.huv⟩⟩
  invFun p :=
    let h := unique_partner G p.1.2.1 p.2.2.2.1
    ⟨p.1,p.2.1.1,p.2.2.1,h.choose,p.2.1.2,p.2.2.2.2,h.choose_spec.1⟩
  left_inv p := by
    apply DeleteFlag.ext
    · rfl
    · rfl
    · rfl
    · have hp : p.v ∈ covered p.large.1 :=
        mem_covered.mpr ⟨s(p.v,p.w),p.marked,Sym2.mem_iff.mpr (Or.inl rfl)⟩
      let h := unique_partner G p.large.2.1 hp
      change h.choose = p.w
      exact h.unique h.choose_spec.1 p.marked
  right_inv p := by
    obtain ⟨M,u,v⟩ := p
    rfl

variable [DecidableRel G.Adj]

/-- Right-hand flags first choose an oriented free edge, then a different
free neighbor of its second vertex. -/
def insertIndex (t : ℕ) :
    InsertFlag G t ≃
      Σ M : SizedMatching G t, Σ u : (↑(free M.1) : Type _),
        Σ v : (↑(freeNeighbors G M.1 u) : Type _),
          (↑((freeNeighbors G M.1 v).erase u) : Type _) where
  toFun p := ⟨p.small,⟨p.u,p.hu⟩,⟨p.v,(mem_freeNeighbors G).mpr ⟨p.hv,p.huv⟩⟩,
    ⟨p.w,Finset.mem_erase.mpr ⟨p.hwu,(mem_freeNeighbors G).mpr ⟨p.hw,p.hvw⟩⟩⟩⟩
  invFun p := by
    obtain ⟨M,u,v,w⟩ := p
    have hv := (mem_freeNeighbors G).mp v.2
    have hw := Finset.mem_erase.mp w.2
    have he := (mem_freeNeighbors G).mp hw.2
    exact ⟨M,u.1,v.1,w.1,u.2,hv.1,he.1,hv.2,he.2,hw.1⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨M,u,v,w⟩; rfl

/-- Transport the finite summation indices without losing the free marked
vertex or the larger matching entering the weight. -/
def deletionIndicesEquiv (t : ℕ) :
    (Σ M : SizedMatching G (t+1), Σ u : (↑(free M.1) : Type _), CoveredNeighbor G M.1 u) ≃
      Σ M : SizedMatching G t, Σ u : (↑(free M.1) : Type _),
        Σ v : (↑(freeNeighbors G M.1 u) : Type _),
          (↑((freeNeighbors G M.1 v).erase u) : Type _) :=
  (deleteIndex G t).symm.trans ((flagEquiv G t).trans (insertIndex G t))

theorem deletionIndicesEquiv_weight {t : ℕ} {R : Type*} (weight : Finset (Sym2 V) → V → R)
    (p : Σ M : SizedMatching G (t+1), Σ u : (↑(free M.1) : Type _), CoveredNeighbor G M.1 u) :
    let q := deletionIndicesEquiv G t p
    weight p.1.1 p.2.1 =
      weight (insert s(q.2.2.1.1,q.2.2.2.1) q.1.1) q.2.1 := by
  let d := (deleteIndex G t).symm p
  let i := flagEquiv G t d
  calc
    _ = weight d.large.1 d.u := by
      have hh := (deleteIndex G t).apply_symm_apply p
      exact congrArg (fun z : Σ M : SizedMatching G (t+1),
        Σ u : (↑(free M.1) : Type _), CoveredNeighbor G M.1 u => weight z.1.1 z.2.1) hh.symm
    _ = weight i.add.large.1 i.add.u := congrArg (fun z : DeleteFlag G t => weight z.large.1 z.u)
      ((flagEquiv G t).symm_apply_apply d).symm
    _ = _ := rfl

end KiwiLean.R552
