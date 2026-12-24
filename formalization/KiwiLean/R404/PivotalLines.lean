import KiwiLean.R404.PivotalRanks
import KiwiLean.R404.PivotalSelect

/-! # Four arms labeled by a deterministic finite family of corners

For every spaced landing, select a transversal from the fixed angular
partition. The orientation starts at the white arm. All four arms are
drawn in the original configuration with zero available to both colors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel KiwiLean.R398.Arm.Transform.Stop.Cardy
open Nolin Nolin.Gates Clock
open scoped Classical

variable {R m : ℕ} {D : Pointed (boxAround 0 R)} {ω : Config} {T : Finset ℝ}

structure Lines (D : Pointed (boxAround 0 R)) (m : ℕ) (ω : Config) where
  x : Fin 4 → Contact D
  mid : ∀ i, (x i).isMid
  far : ∀ i j, i ≠ j → 2*m < latticeDist (x i).x (x j).x
  order : StrictMono (fun i => (x i).angle)
  first : Bool
  walk : ∀ i, Walk (usable (boxAround 0 R) ω (parityColor first i)) 0 (x i).x

theorem spaced_lines (D : Pointed (boxAround 0 R)) (rp : 2 ≤ R) (mp : 1 ≤ m)
    (sp : ω ∈ spaced R m) : Nonempty (Lines D m ω) := by
  obtain ⟨A,inside,apart⟩ := sp
  choose x edge path using first_contact rp A inside
  obtain ⟨σ,order,c,colors⟩ := sorted_alternating rp A x edge path
  choose f sites mid using fun i => Contact.have_mid D (edge (σ i))
  have keys : StrictMono (fun i => (f i).key) := by simpa only [Contact.key,sites] using order
  have far (i j : Fin 4) (ne : i ≠ j) : 2*m < latticeDist (f i).x (f j).x := by
    rw [sites,sites]
    exact apart _ _ (σ.injective.ne ne) _ (path _).target_mem.1
      (by rw [edge];omega) _ (path _).target_mem.1
  obtain ⟨τ,sorted,w,alt⟩ := ordered_contacts rp f keys
    (fun i j ne => lt_of_le_of_lt (by omega) (far i j ne)) c
  refine ⟨⟨fun i => f (τ i),fun _ => mid _,fun _ _ h => far _ _ (τ.injective.ne h),sorted,w,?_⟩⟩
  intro i
  rw [sites,← alt,← colors]
  let j := σ (τ i)
  have incl : A.region j ⊆ usable (boxAround 0 R) ω (parityColor A.first j) :=
    fun z hz => ⟨inside j hz,Or.inr (A.colored j z hz).2⟩
  have road := (path j).mono (inter_subset_left.trans incl)
  have zero : 0 ∈ usable (boxAround 0 R) ω (parityColor A.first j) :=
    ⟨(domain_box R).2.1,Or.inl rfl⟩
  exact ((Walk.refl zero).tail (neighbor_adjacent _) road.1).trans road

def labels (s a b c : ℝ) : Triple := ![advanceAngle s a,advanceAngle s b,advanceAngle s c]

theorem repoint_advance (D : Pointed (boxAround 0 R)) (s t : ℝ) :
    (D.repoint s).edge (advanceAngle s t) = D.edge t := by
  rw [D.repoint_edge,advanceAngle]
  split
  · rw [add_sub_cancel]
  rw [show s + (t-s+2*π) = t + 2*π by ring,D.edge_periodic]

def reaches (D : Pointed (boxAround 0 R)) (ω : Config) (col : Bool) (a b : ℝ) : Prop :=
  ∃ x y, Exposed (boxAround 0 R) x y ∧ D.offset (middle x y) ∈ Ioo a b ∧
    Walk (usable (boxAround 0 R) ω col) 0 x

structure Landed (D : Pointed (boxAround 0 R)) (z : Triple) (ω : Config) : Prop where
  tip : Corner (D.edge 0)
  tag : Tagged D z
  left : reaches D ω true 0 (z 0)
  right : reaches D ω true (z 1) (z 2)
  below : reaches D ω false (z 0) (z 1)
  above : reaches D ω false (z 2) (2*π)

theorem Lines.select (P : Lines D m ω) (part : Partition D m T) :
    ∃ s ∈ T, ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, Landed (D.repoint s) (labels s a b c) ω := by
  obtain ⟨s,hs,a,ha,b,hb,c,hc,τ,alt,l,d,r,u⟩ := angular_select T
    (fun i => (P.x i).angle) P.order (fun i => (P.x i).turn) part.range
    (fun i j lt => part.gaps _ _ (P.mid i) (P.mid j) (P.far i j lt.ne) (P.order lt)) P.first
  have chain := l.1.trans l.2
  have ab := d.1.trans d.2
  have bc := r.1.trans r.2
  have endp := u.1.trans u.2
  have reach (i : Fin 4) {p q : ℝ} (low : 0 ≤ p) (high : q ≤ 2*π)
      (h : advanceAngle s (P.x (τ i)).angle ∈ Ioo p q) :
      reaches (D.repoint s) ω (parityColor true i) p q := by
    obtain ⟨y,e,eq⟩ := P.mid (τ i)
    refine ⟨_,y,e,?_,by rw [←alt];exact P.walk _⟩
    rw [← eq,← repoint_advance D s]
    rwa [(D.repoint s).offset_edge ⟨low.trans_lt h.1,h.2.le.trans high⟩]
  refine ⟨s,hs,a,ha,b,hb,c,hc,?_,?_,reach 0 le_rfl (ab.le.trans (bc.le.trans endp.le)) l,
    reach 2 (chain.le.trans ab.le) endp.le r,reach 1 chain.le (bc.le.trans endp.le) d,
    reach 3 (chain.le.trans (ab.le.trans bc.le)) le_rfl u⟩
  · rw [D.repoint_edge,add_zero];exact part.marks _ hs
  refine ⟨?_,?_,ab,bc⟩
  · intro i
    fin_cases i
    · exact ⟨chain,ab.trans (bc.trans endp)⟩
    · exact ⟨chain.trans ab,bc.trans endp⟩
    exact ⟨chain.trans (ab.trans bc),endp⟩
  intro i
  fin_cases i
  · change Corner ((D.repoint s).edge (advanceAngle s a))
    rw [repoint_advance];exact part.marks _ ha
  · change Corner ((D.repoint s).edge (advanceAngle s b))
    rw [repoint_advance];exact part.marks _ hb
  change Corner ((D.repoint s).edge (advanceAngle s c))
  rw [repoint_advance];exact part.marks _ hc

#print axioms spaced_lines
#print axioms Lines.select
end KiwiLean.R404.Triangular.PivotalAngle
