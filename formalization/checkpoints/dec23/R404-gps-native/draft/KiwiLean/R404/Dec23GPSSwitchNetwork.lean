import KiwiLean.R404.Dec23GPSLocalTilePath
import KiwiLean.R404.Dec23GPSLocalSignedWindow

/-! The finite physical switching network. Its wires and terminal attachments
are computed once in the initial open background with all potentially
marked sites removed. For EVERY activation pattern, and hence at every
signed time, it recovers the true discrete tube event exactly. No assumption
about convergence of a continuum network is hidden in the truth table. -/
noncomputable section
open Real Set Function Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork

def paths (V A B : Set Site) : Prop := ∃a∈A, ∃b∈B,Walk V a b
def start (U A : Set Site) (i : Site) : Prop := ∃a∈A,Walk (U∪{i}) a i
def stop (U B : Set Site) (i : Site) : Prop := ∃b∈B,Walk (U∪{i}) i b
def link (U : Set Site) (i j : Site) : Prop := Walk (U∪{i,j}) i j

structure Net (v : Type*) where
  direct : Bool
  start : v→Bool
  stop : v→Bool
  edge : v→v→Bool

def layout (F : Finset Site) (U A B : Set Site) : Net F where
  direct := decide (paths U A B)
  start i := decide (start U A i.val)
  stop i := decide (stop U B i.val)
  edge i j := decide (link U i.val j.val)

def Net.accepts {v : Type*} (N : Net v) (enabled : v→Bool) : Prop := N.direct=true ∨
  ∃i j : v,enabled i=true ∧ N.start i=true ∧ ReflTransGen (fun h k => N.edge h k=true ∧ enabled k=true) i j ∧ N.stop j=true

def live (F : Finset Site) (enabled : F→Bool) : Set Site := {z | ∃i:F,i.val=z ∧ enabled i=true}

theorem exact_reach (F : Finset Site) (U A B : Set Site) (enabled : F→Bool) :
    paths (U∪live F enabled) A B ↔ (layout F U A B).accepts enabled := by
  let V := U∪live F enabled
  let E := fun h k : F => link U h.val k.val ∧ enabled k=true
  let route (i : F) := ∃b : F, enabled b=true ∧ start U A b.val ∧ ReflTransGen E b i
  have act {i : F} (en : enabled i=true) : i.val∈V := Or.inr ⟨i,rfl,en⟩
  have sv {i : F} (en : enabled i=true) : U∪{i.val} ⊆ V := union_subset subset_union_left (singleton_subset_iff.mpr (act en))
  have snd {i j : F} (oi : enabled i=true) (oj : enabled j=true) : U∪{i.val,j.val} ⊆ V :=
    union_subset subset_union_left (insert_subset (act oi) (singleton_subset_iff.mpr (act oj)))
  simp only [Net.accepts,layout,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ma,b,mb,hw⟩
    let pref (z : Site) := Walk U a z ∨ ∃i : F,route i ∧ Walk (U∪{i.val}) i.val z
    have H (z : Site) (W : ReflTransGen (fun u v => adjacent u v ∧ v∈V) a z) : pref z := by
      induction W with
      | refl =>
        rcases hw.1 with init|⟨i,hi,en⟩
        · exact Or.inl (Walk.refl init)
        · have atI : start U A i.val := ⟨a,ma,by rw [←hi]; exact Walk.refl (Or.inr (mem_singleton _))⟩
          exact Or.inr ⟨i,⟨i,en,atI,.refl⟩,by rw [←hi]; exact Walk.refl (Or.inr (mem_singleton _))⟩
      | @tail y z _ edge ih =>
        rcases edge.2 with bg|⟨j,hj,en⟩
        · rcases ih with aU|⟨i,r,W⟩
          · exact Or.inl (aU.tail edge.1 bg)
          · exact Or.inr ⟨i,r,W.tail edge.1 (Or.inl bg)⟩
        · have adj : adjacent y j.val := hj.symm ▸ edge.1
          have rj : route j := by
            rcases ih with P|⟨i,⟨k,ak,sk,trace⟩,W⟩
            · exact ⟨j,en,⟨a,ma,(P.mono subset_union_left).tail adj (Or.inr (mem_singleton _))⟩,.refl⟩
            · have e : link U i.val j.val := (W.mono (union_subset_union_right U (singleton_subset_iff.mpr (mem_insert _ _)))).tail adj
                (Or.inr (mem_insert_of_mem _ (mem_singleton _)))
              exact ⟨k,ak,sk,trace.tail ⟨e,en⟩⟩
          exact Or.inr ⟨j,rj,by rw [←hj]; exact Walk.refl (Or.inr (mem_singleton _))⟩
    rcases H b hw.2 with direct|⟨j,⟨i,en,sU,reach⟩,W⟩
    · exact Or.inl ⟨a,ma,b,mb,direct⟩
    · exact Or.inr ⟨i,j,en,sU,reach,b,mb,W⟩
  · rintro (⟨a,ha,b,hb,W⟩|⟨i,j,ei,⟨a,ha,front⟩,trace,b,hb,back⟩)
    · exact ⟨a,ha,b,hb,W.mono subset_union_left⟩
    · have walk (j : F) (p : ReflTransGen E i j) : enabled j=true ∧ Walk V i.val j.val := by
        induction p with
        | refl => exact ⟨ei,Walk.refl (act ei)⟩
        | tail q e ih => exact ⟨e.2,ih.2.trans ((show link U _ _ from e.1).mono (snd ih.1 e.2))⟩
      obtain ⟨ej,mid⟩:=walk j trace
      exact ⟨a,ha,b,hb,(front.mono (sv ei)).trans (mid.trans (back.mono (sv ej)))⟩

def background (F : Finset Site) (D : Set Site) (w : Config) := (openSites w∩D)\(F:Set Site)
def active (F : Finset Site) (D : Set Site) (w : Config) (i : F) : Bool := w i && decide (i.val∈D)

theorem network_of_fixed_background (F : Finset Site) (D A B : Set Site) (w after : Config)
    (fixed : EqOn w after (D\(F:Set Site))) :
    GPSLocal.connects D A B after ↔ (layout F (background F D w) A B).accepts (active F D after) := by
  have eq : openSites after ∩ D=background F D w ∪ live F (active F D after) := by
    ext z
    constructor
    · rintro ⟨white,inD⟩;by_cases memF : z∈F
      · exact Or.inr ⟨⟨z,memF⟩,rfl,by simp [active,inD,(show after z=true from white)]⟩
      · exact Or.inl ⟨⟨(fixed ⟨inD,memF⟩).trans white,inD⟩,memF⟩
    · rintro (⟨⟨white,inD⟩,miss⟩|⟨i,hi,enabled⟩)
      · exact ⟨(fixed ⟨inD,miss⟩).symm.trans white,inD⟩
      · rw [active,Bool.and_eq_true,decide_eq_true_eq] at enabled
        exact hi ▸ enabled
  change paths (openSites after ∩ D) A B ↔ _
  rw [eq,exact_reach]
#print axioms network_of_fixed_background
end KiwiLean.R404.Triangular.GPSNetwork
