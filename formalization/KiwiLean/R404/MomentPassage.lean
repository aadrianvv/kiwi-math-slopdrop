import KiwiLean.R404.CutoffFan
import KiwiLean.R398.Dec23CriticalColorReversal

/-! # The obstruction to splicing four-arm passages across a free hole -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal.Splice
open Set MeasureTheory Filter GPSMarks ArmMenger Fan
open scoped ENNReal NNReal Topology Classical

open KiwiLean.R398

def safe (u : Config) (r t : ℕ) :=
  u ∉ phaseEvent 3 0 (r+1) t ∧ flipColors u ∉ phaseEvent 3 0 (r+1) t

variable {u v : Config} {r b s t : ℕ} {a : Bool}

theorem flip_patch :
    patchSites t (flipColors u) (!a) = patchSites t u a := by
  ext;simp [patchSites,flipColors]

theorem flip_shell :
    shellSites r t (flipColors u) (!a) = shellSites r t u a := by
  rw [shellSites,flip_patch];rfl

theorem flip_color (a : Bool) (n : Fin 4) :
    Clock.parityColor (!a) n = ! Clock.parityColor a n := by
  cases a <;> fin_cases n <;> decide

def reverse (A : Clock.Threads u {z | latticeDist 0 z=t}) :
    Clock.Threads (flipColors u) {z | latticeDist 0 z=t} :=
  ⟨A.direction,A.ordered,!A.first,A.region,A.disjoint,fun n z hz =>
    ⟨(A.colored n z hz).1,by rw [flip_color,flipColors,(A.colored n z hz).2]⟩,A.reaches⟩

theorem channels {A : Clock.Threads u {z | latticeDist 0 z=t}}
    (F : Fan r t A) (P : Passage u r t a) (ok : safe u r t) :
    ∃ n : Fin 4, a = c A n ∧ Walk (shellSites r t u a) P.entry (F.port n).entry := by
  cases a
  case true => exact F.open_port P ok.1
  have eq (n) : c (reverse A) n = !(c A n) := flip_color _ _
  have patch (n) : patchSites t (flipColors u) (c (reverse A) n) = patchSites t u (c A n) := by
    rw [eq,flip_patch]
  have shell (n) : shellSites r t (flipColors u) (c (reverse A) n) = shellSites r t u (c A n) := by
    rw [eq,flip_shell]
  let G : Fan r t (reverse A) :=
    ⟨fun n => ⟨(F.port n).entry,(F.port n).tip,(F.port n).near,(F.port n).far,by
      change Walk (shellSites r t (flipColors u) (c (reverse A) n)) _ _
      rw [shell];exact (F.port n).trace⟩,
      fun n => by
        change Walk (patchSites t (flipColors u) (c (reverse A) n)) _ (F.port n).entry
        rw [patch];exact F.rooted n⟩
  have sh : shellSites r t (flipColors u) true = shellSites r t u false := flip_shell (a:=false)
  let Q : Passage (flipColors u) r t true := ⟨P.entry,P.tip,P.near,P.far,by rw [sh];exact P.trace⟩
  obtain ⟨n,col,walk⟩ := G.open_port Q ok.2
  rw [eq] at col
  rw [sh] at walk
  exact ⟨n,by cases h : c A n <;> simp_all,walk⟩

theorem patch_mono (st : s ≤ t) (u : Config) (a : Bool) :
    patchSites s u a ⊆ patchSites t u a := fun _ h => ⟨Nat.le_trans h.1 st,h.2⟩

theorem widen (rb : r ≤ b) (st : s ≤ t) (same : EqOn u v (boxAround 0 r)ᶜ) (a : Bool) :
    shellSites b s u a ⊆ shellSites r t v a := by
  intro z h
  have outside : z ∉ boxAround 0 r := fun hz => h.2 (Nat.le_trans hz rb)
  exact ⟨⟨Nat.le_trans h.1.1 st,h.1.2.1,(same outside).symm.trans h.1.2.2⟩,outside⟩

theorem truncate (P : Passage v r t a) (rb : r+1 ≤ b) (bt : b < t)
    (same : EqOn v u (boxAround 0 r)ᶜ) :
    ∃ Q : Passage u r b a, Q.entry = P.entry := by
  obtain ⟨z,hz,path⟩ := walk_first_hit_radius_prefix P.trace (c:=0) (r:=b)
    (P.near.trans_le rb) (fun h => bt.not_ge (P.far ▸ (show latticeDist 0 P.tip ≤ b from h)))
  refine ⟨⟨P.entry,z,P.near,hz,path.mono ?_⟩,rfl⟩
  intro x hx
  exact ⟨⟨hx.2,hx.1.1.2.1,(same hx.1.2).symm.trans hx.1.1.2.2⟩,hx.1.2⟩

theorem tail (P : Passage u r s a) (rb : r ≤ b) (bs : b+1 < s) :
    ∃ Q : Passage u b s a, Q.tip = P.tip := by
  let X := {z | b+1 < latticeDist 0 z}
  have away : P.tip ∈ X := bs.trans_eq P.far.symm
  rcases P.trace.symm.stay_or_first_exit away with full|⟨v,x,path,edge,reg,inside⟩
  · have far : b+1 < latticeDist 0 P.entry := full.target_mem.2
    rw [P.near] at far
    omega
  have low : b+1 < latticeDist 0 v := path.target_mem.2
  have near : latticeDist 0 x ≤ b+1 := le_of_not_gt inside
  have step := (latticeDist_triangle 0 x v).trans
    (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
  have eq : latticeDist 0 x = b+1 := by omega
  have sub : shellSites r s u a ∩ X ⊆ shellSites b s u a :=
    fun z h => ⟨h.1.1,fun hz => (show b+1 < latticeDist 0 z from h.2).not_ge
      ((show latticeDist 0 z ≤ b from hz).trans (by omega))⟩
  have new := ((path.mono sub).tail edge ⟨reg.1,fun hz =>
    (show latticeDist 0 x ≤ b from hz).not_gt (by omega)⟩).symm
  exact ⟨⟨x,P.tip,eq,P.far,new⟩,rfl⟩

#print axioms channels
#print axioms tail
end KiwiLean.R404.Triangular.GPSLocal.Splice
