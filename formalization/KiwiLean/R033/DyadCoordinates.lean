import Mathlib.Data.Nat.Log
import Mathlib.Tactic
/-! Exact original positions in the infinite independent dyadic coupling.
The first block is sites 0,1. Thus the physical location of raw site j is
always j+2, without an artificial terminal hole. -/
set_option autoImplicit false
namespace KiwiLean.R033
abbrev DyadSite:= (i:ℕ) × Fin ((2^i)*2)
def firstDyadSite (i:ℕ):ℕ:=(2^i)*2-2
theorem firstDyad_next (i:ℕ):firstDyadSite (i+1)=firstDyadSite i+(2^i)*2:=by
  unfold firstDyadSite;rw [pow_succ]
  have h:0<(2:ℕ)^i:=by positivity
  omega
theorem firstDyad_strict:StrictMono firstDyadSite:=by
  apply strictMono_nat_of_lt_succ;intro i;rw [firstDyad_next]
  exact Nat.lt_add_of_pos_right (by positivity)
theorem firstDyad_above (i:ℕ):i≤firstDyadSite i:=by
  induction i with
  | zero=>exact Nat.zero_le _
  | succ i h=>exact (Nat.succ_le_succ h).trans (firstDyad_strict (Nat.lt_succ_self _))
def siteNumber (z:DyadSite):ℕ:=firstDyadSite z.1+z.2.val

theorem dyad_site_bijective:Function.Bijective siteNumber:=by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ e
    have order {i j:ℕ}(u:Fin ((2^i)*2))(v:Fin ((2^j)*2))(ij:i<j):
        siteNumber ⟨i,u⟩ < siteNumber ⟨j,v⟩:=by
      have g:=firstDyad_strict.monotone (show i+1≤j by omega)
      rw [firstDyad_next] at g
      dsimp only [siteNumber]
      omega
    obtain x|rfl|x:=lt_trichotomy i j
    · exact False.elim ((order u v x).ne e)
    · have h:u=v:=Fin.ext (Nat.add_left_cancel (show firstDyadSite i+u.val=firstDyadSite i+v.val from e))
      cases h;rfl
    · exact False.elim ((order v u x).ne e.symm)
  · have H(n:ℕ):∀j<firstDyadSite n,∃z:DyadSite,siteNumber z=j:=by
      induction n with
      | zero=>simp [firstDyadSite]
      | succ i ih=>
        intro j hj
        by_cases small:j<firstDyadSite i
        · exact ih j small
        · rw [firstDyad_next] at hj
          exact ⟨⟨i,⟨j-firstDyadSite i,by omega⟩⟩,by dsimp only [siteNumber];omega⟩
    intro j
    exact H (j+1) j ((Nat.lt_succ_self _).trans_le (firstDyad_above (j+1)))

noncomputable def dyadSiteEquiv:DyadSite ≃ ℕ:=Equiv.ofBijective siteNumber dyad_site_bijective

theorem physical_site (i:ℕ)(v:Fin ((2^i)*2)):dyadSiteEquiv ⟨i,v⟩+2=(2^i)*2+v.val:=by
  change firstDyadSite i+v.val+2=_
  unfold firstDyadSite
  have pos:0<(2:ℕ)^i:=by positivity
  omega
#print axioms dyad_site_bijective
end KiwiLean.R033