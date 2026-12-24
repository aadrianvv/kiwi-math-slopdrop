import KiwiLean.S0047.CriticalHookCorners
import KiwiLean.S0047.CriticalHookArithmetic

/-! The double-count in §6 on the actual finite graph of staircase subdiagrams.
Every edge erases a retained original corner. Families of character weights
are kept parametric; the only representation-theoretic input is the pointwise
lower bound on the new weight at an edge, not the desired sum inequality. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section

def Level (m r : ℕ) := {μ : YoungDiagram // μ ≤ staircase m ∧ (deleted m μ).card = r}
instance {m r : ℕ} : Finite (Level m r) := by
  let f (z : Level m r) : ↥((staircase m).cells.powerset) :=
    ⟨z.val.cells, Finset.mem_powerset.mpr z.property.1⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply SetLike.ext
  intro t
  change t ∈ x.val.cells ↔ t ∈ y.val.cells
  rw [show x.val.cells = y.val.cells from congrArg Subtype.val h]
noncomputable instance {m r : ℕ} : Fintype (Level m r) := Fintype.ofFinite _

def isolatedCells (m : ℕ) (μ : YoungDiagram) : Finset Cell := by
  classical
  exact (deleted m μ).filter (isolated (deleted m μ))
@[simp] theorem mem_isolatedCells {m : ℕ} {μ : YoungDiagram} {x : Cell} :
    x ∈ isolatedCells m μ ↔ isolated (deleted m μ) x := by
  classical
  simp only [isolatedCells,mem_filter,and_iff_right_iff_imp]
  exact fun H=>H.1

def Link {m r : ℕ} (p : Level m r) (q : Level m (r+1)) : Prop :=
  ∃ x ∈ corners m ∩ p.val.cells, q.val.cells = p.val.cells.erase x

def descend {m r : ℕ} (p : Level m r) (x : Cell) (h : x ∈ corners m ∩ p.val.cells) :
    Level m (r+1) := by
  classical
  have B := p.property.1
  have hC := (Finset.mem_inter.mp h).1
  have hP := (Finset.mem_inter.mp h).2
  refine ⟨eraseCorner m p.val B x hC,?_,?_⟩
  · intro y hy
    exact B (Finset.mem_of_mem_erase hy)
  · rw [deleted_erase,Finset.card_insert_of_notMem]
    · exact congrArg Nat.succ p.property.2
    · exact fun hz=>(Finset.mem_sdiff.mp hz).2 hP

theorem descend_cells {m r : ℕ} (p : Level m r) (x : Cell) (h : x ∈ corners m ∩ p.val.cells) :
    (descend p x h).val.cells=p.val.cells.erase x := rfl

theorem iso_descend {m r : ℕ} (p : Level m r) (x : Cell) (h : x ∈ corners m ∩ p.val.cells) :
    isolatedCells m (descend p x h).val = insert x (isolatedCells m p.val) := by
  ext y
  rw [mem_isolatedCells,Finset.mem_insert,mem_isolatedCells]
  exact isolated_erase p.property.1 (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h).2 y

theorem descend_uniq {m r : ℕ} {p : Level m r} {q : Level m (r+1)}
    {x : Cell} (hx : x ∈ corners m ∩ p.val.cells) (eq : q.val.cells = p.val.cells.erase x) :
    q=descend p x hx := by
  apply Subtype.ext
  apply SetLike.ext
  intro t
  change t ∈ q.val.cells ↔ t ∈ (descend p x hx).val.cells
  rw [eq,descend_cells]

def outs {m r : ℕ} (p : Level m r) : Finset (Level m (r+1)) := by
  classical
  exact Finset.univ.filter (Link p)
def ins {m r : ℕ} (q : Level m (r+1)) : Finset (Level m r) := by
  classical
  exact Finset.univ.filter (Link · q)

theorem outgoing_bound {m r : ℕ} (p : Level m r) : m-r ≤ (outs p).card := by
  classical
  have A: m-r ≤ (corners m ∩ p.val.cells).card := by
    simpa only [p.property.2] using retained_corner_count m p.val
  let F (z : ↥(corners m ∩ p.val.cells)) : ↥(outs p) :=
    ⟨descend p z.val z.property,by simp only [outs,mem_filter,mem_univ,true_and];exact ⟨z.val,z.property,rfl⟩⟩
  have I : Function.Injective F := by
    intro x y e
    apply Subtype.ext
    have H := congrArg (fun z : ↥(outs p)=>z.val.val.cells) e
    change p.val.cells.erase x.val=p.val.cells.erase y.val at H
    by_contra neq
    have Y : x.val ∈ p.val.cells.erase y.val := Finset.mem_erase.mpr ⟨neq,(Finset.mem_inter.mp x.property).2⟩
    rw [←H] at Y
    exact Finset.notMem_erase _ _ Y
  exact A.trans (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F I)

theorem incoming_bound {m r : ℕ} (q : Level m (r+1)) :
    (ins q).card ≤ (isolatedCells m q.val).card := by
  classical
  have E (p : ↥(ins q)) : Link p.val q := (Finset.mem_filter.mp p.property).2
  let F (p : ↥(ins q)) : ↥(isolatedCells m q.val) := by
    let x := Classical.choose (E p)
    have h := Classical.choose_spec (E p)
    refine ⟨x,?_⟩
    rw [descend_uniq h.1 h.2,iso_descend]
    exact Finset.mem_insert_self _ _
  have ins_eq (p : ↥(ins q)) : p.val.val.cells=insert (F p).val q.val.cells := by
    have H:=Classical.choose_spec (E p)
    rw [H.2]
    exact (Finset.insert_erase ((Finset.mem_inter.mp H.1).2)).symm
  have I : Function.Injective F := by
    intro p p' h
    apply Subtype.ext
    apply Subtype.ext
    apply SetLike.ext
    intro t
    change t∈p.val.val.cells ↔ t∈p'.val.val.cells
    rw [ins_eq p,ins_eq p',h]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F I

theorem nonzero_isolated_of_link {m r : ℕ} {p : Level m r} {q : Level m (r+1)}
    (e : Link p q) : 0 < (isolatedCells m q.val).card := by
  obtain ⟨x,h,eq⟩:=e
  rw [descend_uniq h eq,iso_descend]
  exact Finset.card_pos.mpr ⟨x,Finset.mem_insert_self _ _⟩

/-- The arithmetic floor uses the lower number of possible erasures per parent
and an upper bound on the incoming multiplicity of each *actual* child. -/
theorem weighted_growth {m r : ℕ} (w : YoungDiagram → ℕ)
    (edge : ∀p : Level m r, ∀q : Level m (r+1), Link p q →
      (isolatedCells m q.val).card * w p.val ≤ w q.val) :
    (m-r)*(∑p : Level m r,w p.val) ≤ ∑q : Level m (r+1),w q.val := by
  classical
  let part (q : Level m (r+1)) := w q.val / (isolatedCells m q.val).card
  have localBound (p : Level m r) (q : Level m (r+1)) (h : Link p q) :
      w p.val ≤ part q := by
    exact (Nat.le_div_iff_mul_le (nonzero_isolated_of_link h)).mpr
      (by simpa only [Nat.mul_comm] using edge p q h)
  calc
    _ = ∑p : Level m r,(m-r)*w p.val := Finset.mul_sum ..
    _ ≤ ∑p : Level m r,(outs p).card*w p.val :=
      Finset.sum_le_sum (fun p _=>Nat.mul_le_mul_right _ (outgoing_bound p))
    _ = ∑p : Level m r, ∑q ∈ outs p,w p.val := by simp
    _ ≤ ∑p : Level m r, ∑q ∈ outs p,part q := by
      exact Finset.sum_le_sum (fun p _=>Finset.sum_le_sum (fun q h=>localBound p q (Finset.mem_filter.mp h).2))
    _ = ∑q : Level m (r+1), (ins q).card*part q := by
      simp only [outs,ins,Finset.sum_filter,←Finset.sum_const_nat]
      rw [Finset.sum_comm]
    _ ≤ ∑q : Level m (r+1), w q.val := by
      refine Finset.sum_le_sum (fun q _=>?_ )
      exact (Nat.mul_le_mul_right _ (incoming_bound q)).trans
        (by simpa only [part,Nat.mul_comm] using Nat.div_mul_le_self (w q.val) (isolatedCells m q.val).card)

/-- A direct route from the local character inequality to the single ordinary
hook multiplicity. There is no global growth assumption: it comes from the
actual corner incidence via `weighted_growth`. -/
theorem hook_floor_from_local {m : ℕ} (hm : 2 ≤ m)
    (w : YoungDiagram → ℕ) (g : ℕ → ℕ)
    (unit : 1 ≤ ∑p : Level m 0, w p.val)
    (at_zero : g 0 ≤ ∑p : Level m 0, w p.val)
    (branch : ∀k, k+1 < m → (∑p : Level m (k+1), w p.val) = g (k+1)+g k)
    (localBound : ∀k, k+1 < m → ∀p : Level m k, ∀q : Level m (k+1),
        Link p q → (isolatedCells m q.val).card*w p.val ≤ w q.val) :
    m.factorial ≤ 2*g (m-1) := by
  apply ordinary_floor hm (fun k=>∑p : Level m k, w p.val) g unit at_zero branch
  exact fun k hk=>weighted_growth w (localBound k hk)

#print axioms hook_floor_from_local

#print axioms outgoing_bound
#print axioms incoming_bound
#print axioms weighted_growth
end
end KiwiLean.S0047.CriticalHook
