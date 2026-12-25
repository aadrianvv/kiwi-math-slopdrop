import KiwiLean.R404.Dec25CorridorSeamWalk
import KiwiLean.R404.RingWiredExterior

/-! A finite positive-read oracle on overlapping rooms. The combinatorial
read never checks that representatives chosen at a gate by two adjacent
room crossings coincide. Away from the physical four-arm obstruction
uniqueness of the long gate component supplies exactly this gluing.
Banks containing a whole gate are handled directly, so no artificial
separation between a bank and all the rails is needed. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set RimRead
variable {ι : Type*}

inductive Reach (W : Bool → Set Site) (P : Set Site) (patch : ι → Set Site)
    (side : ι → Bool) : ι → Prop
  | start {j} (p : across (W (side j)) P (patch j)) : Reach W P patch side j
  | hop {j k} (prev : Reach W P patch side j) (opp : side k = !(side j))
      (leg : across (W (side k)) (patch j) (patch k)) : Reach W P patch side k

def read (W : Bool → Set Site) (P Q : Set Site) (patch : ι → Set Site)
    (side : ι → Bool) : Prop :=
  (∃b, across (W b) P Q) ∨ ∃j, Reach W P patch side j ∧ across (W (!(side j))) (patch j) Q

private theorem from_stops {D P : Set Site} {lo hi : ℤ} {first b : Bool} {a z : Site}
    {patch : ι → Set Site} {side : ι → Bool} (ap : a∈P) (ad : a∈D)
    (cover : ∀ b x, Walk D a x → x.1 = rail lo hi b → ∃j,side j = b ∧ x∈patch j)
    (s : Stops D lo hi a first b z) :
    (b=first ∧ z=a) ∨ ∃j,side j = !b ∧ z∈patch j ∧
       Reach (fun c=>D ∩ room lo hi c) P patch side j := by
  induction s with
  | start => exact .inl ⟨rfl,rfl⟩
  | @clear b u v st w exit ih =>
    obtain ⟨k,ks,vk⟩ := cover b v ((stops_walk ad st).trans (w.mono inter_subset_left)) exit
    refine .inr ⟨k,by simpa using ks,vk,?_⟩
    rcases ih with ⟨_,rfl⟩ | ⟨j,js,uj,prior⟩
    · exact .start ⟨_,ap,_,vk,by simpa only [ks] using w⟩
    · exact .hop prior (by simp only [js,Bool.not_not,ks])
        ⟨_,uj,_,vk,by simpa only [ks] using w⟩

theorem read_of_walk {D P Q : Set Site} {lo hi : ℤ} (gap : lo≤hi)
    {patch : ι → Set Site} {side : ι → Bool}
    (cover : ∀ a∈P,∀z∈Q,∀b x,Walk D a x → Walk D x z → x.1=rail lo hi b → ∃j,side j=b ∧ x∈patch j)
    (original : across D P Q) : read (fun b=>D∩room lo hi b) P Q patch side := by
  obtain ⟨a,ap,z,zq,p⟩ := original
  obtain ⟨first,ar⟩ : ∃first,a∈room lo hi first := by
    by_cases h : a.1≤hi
    · exact ⟨false,h⟩
    · exact ⟨true,show lo≤a.1 by omega⟩
  obtain ⟨b,last,st,w⟩ := split_walk gap ar p
  rcases from_stops ap p.1 (fun c x w e=>cover a ap z zq c x w (w.symm.trans p) e) st with ⟨_,rfl⟩ | ⟨j,sidej,mem,hist⟩
  · exact .inl ⟨b,_,ap,z,zq,w⟩
  · exact .inr ⟨j,hist,last,mem,z,zq,by simpa [sidej] using w⟩

def Relay (D : Set Site) (patch wide : ι → Set Site) : Prop :=
  ∀i,∀x∈patch i,∀y∈patch i,∀a∉wide i,∀b∉wide i,Walk D x a → Walk D y b → Walk D x y

/-- A terminal can either lie completely away from a buffered gate, or fill
its entire small patch. In the latter case no splicing is necessary. -/
def TerminalSafe (P : Set Site) (patch wide : ι → Set Site) : Prop :=
  ∀i,patch i ⊆ P ∨ Disjoint P (wide i)

private theorem realize {W : Bool → Set Site} {D P : Set Site} {patch wide : ι → Set Site}
    {side : ι → Bool} (found : ∀b,W b ⊆ D) (glue : Relay D patch wide)
    (safe : TerminalSafe P patch wide)
    (separate : ∀i j,side j = !(side i) → Disjoint (patch j) (wide i))
    {i : ι} (h : Reach W P patch side i) : across D P (patch i) := by
  induction h with
  | start h =>
    obtain ⟨a,ap,x,xp,w⟩ := h
    exact ⟨a,ap,x,xp,w.mono (found _)⟩
  | @hop j k _ opp leg ih =>
    obtain ⟨a,ap,x,xp,p⟩ := ih
    obtain ⟨y,yp,z,zp,q⟩ := leg
    have q' := q.mono (found _)
    rcases safe j with fill|away
    · exact ⟨y,fill yp,z,zp,q'⟩
    · have join:=glue j x xp y yp a (disjoint_left.mp away ap) z
               (disjoint_left.mp (separate j k opp) zp) p.symm q'
      exact ⟨a,ap,z,zp,p.trans (join.trans q')⟩

theorem walk_of_read {W : Bool→Set Site} {D P Q : Set Site} {patch wide : ι → Set Site}
    {side : ι→Bool} (found : ∀ b,W b ⊆ D) (glue : Relay D patch wide)
    (ps : TerminalSafe P patch wide) (qs : TerminalSafe Q patch wide)
    (separate : ∀i j,side j = !(side i) → Disjoint (patch j) (wide i))
    (h : read W P Q patch side) : across D P Q := by
  rcases h with ⟨b,z,zp,v,vq,p⟩ | ⟨j,start,y,yp,z,zq,q⟩
  · exact ⟨z,zp,v,vq,p.mono (found _)⟩
  obtain ⟨a,ap,x,xp,p⟩ := realize found glue ps separate start
  have q':=q.mono (found _)
  rcases ps j with fill|away
  · exact ⟨y,fill yp,z,zq,q'⟩
  rcases qs j with fill|far
  · exact ⟨a,ap,x,fill xp,p⟩
  have join:=glue j x xp y yp a (disjoint_left.mp away ap) z (disjoint_left.mp far zq) p.symm q'
  exact ⟨a,ap,z,zq,p.trans (join.trans q')⟩

theorem seam_oracle {D P Q : Set Site} {lo hi : ℤ} (gap : lo≤hi)
    {patch wide : ι→Set Site} {side : ι → Bool}
    (cover : ∀ a∈P,∀z∈Q,∀b x,Walk D a x → Walk D x z → x.1=rail lo hi b → ∃j,side j=b ∧ x∈patch j)
    (glue : Relay D patch wide) (ps : TerminalSafe P patch wide)
    (qs : TerminalSafe Q patch wide)
    (separate : ∀i j,side j = !(side i) → Disjoint (patch j) (wide i)) :
    across D P Q ↔ read (fun b=>D∩room lo hi b) P Q patch side :=
  ⟨read_of_walk gap cover,walk_of_read (fun _=>inter_subset_left) glue ps qs separate⟩

#print axioms seam_oracle
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
