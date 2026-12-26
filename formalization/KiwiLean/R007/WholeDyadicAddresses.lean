import Mathlib.Data.Nat.Log
import Mathlib.Data.Sigma.Basic
import Mathlib.Tactic.Positivity
/-! Genuine physical partition of {1,…,m} into dyadic packets, including
the final partial packet. All index independence and locality statements
can now specialize to the original adjacent cells without an assumption. -/
set_option autoImplicit false
namespace KiwiLean.R007.BlockApprox
abbrev PacketIndex (m:ℕ):=Fin (Nat.log 2 m+1)
def packetStart {m:ℕ}(b:PacketIndex m):ℕ:=2^b.val
def packetCount {m:ℕ}(b:PacketIndex m):ℕ:=min (packetStart b) (m+1-packetStart b)
def cellAddress {m:ℕ}(j:Σ b:PacketIndex m, Fin (packetCount b)):ℕ:=packetStart j.1+j.2.val

theorem packet_limits {m:ℕ}(hm:0<m)(b:PacketIndex m):
    0<packetStart b ∧ 0<packetCount b ∧ packetCount b≤packetStart b ∧
    packetStart b+packetCount b≤m+1:=by
  have B:packetStart b≤m:=Nat.pow_le_of_le_log hm.ne' (Nat.le_of_lt_succ b.isLt)
  have P:0<packetStart b:=by unfold packetStart;positivity
  have K:0<m+1-packetStart b:=by omega
  exact ⟨P,lt_min P K,min_le_left _ _,by
    have H:packetCount b≤m+1-packetStart b:=min_le_right _ _
    omega⟩

theorem cellAddress_log {m:ℕ}(j:Σ b:PacketIndex m,Fin (packetCount b)):
    Nat.log 2 (cellAddress j)=j.1.val:=by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact Nat.le_add_right _ _
  · have hj:=j.2.isLt
    have hn:packetCount j.1≤packetStart j.1:=min_le_left _ _
    change 2^j.1.val+j.2.val<2^(j.1.val+1)
    change min (2^j.1.val) (m+1-2^j.1.val)>_ at hj
    rw [pow_succ];omega

theorem cellAddress_injective (m:ℕ):Function.Injective (@cellAddress m):=by
  rintro ⟨b,i⟩ ⟨c,j⟩ eq
  have E:b.val=c.val:=(cellAddress_log ⟨b,i⟩).symm.trans ((congrArg (Nat.log 2) eq).trans (cellAddress_log ⟨c,j⟩))
  have bc:b=c:=Fin.ext E
  subst c
  have ij:i=j:=Fin.ext (Nat.add_left_cancel eq)
  subst j;rfl

theorem cellAddress_range {m:ℕ}(hm:0<m)(k:ℕ):
    (∃j:Σ b:PacketIndex m,Fin (packetCount b),cellAddress j=k) ↔ 1≤k ∧ k≤m:=by
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨a,_,_,b⟩:=packet_limits hm j.1
    have i:=j.2.isLt
    unfold cellAddress
    omega
  · rintro ⟨kp,km⟩
    let b:PacketIndex m:=⟨Nat.log 2 k,Nat.lt_succ_of_le (Nat.log_monotone km)⟩
    have low:packetStart b≤k:=Nat.pow_log_le_self 2 (by omega)
    have hi:k<packetStart b*2:=by
      simpa only [packetStart,b,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) k
    have i:k-packetStart b<packetCount b:=by
      apply lt_min <;>omega
    exact ⟨⟨b,⟨k-packetStart b,i⟩⟩,by change packetStart b+(k-packetStart b)=k;omega⟩
#print axioms cellAddress_injective
#print axioms cellAddress_range
end KiwiLean.R007.BlockApprox
