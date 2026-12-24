import KiwiLean.R007.TerminalBridgeSplit
import KiwiLean.R007.FullBoltzmannLocal
import KiwiLean.R007.TerminalBridgeWeight
/-! Genuine conditional local central limit theorem at the midpoint
of a terminal partition wing, conditioned on an exact integer total.
The three limiting densities are obtained from the three actual
consecutive Boltzmann arrays. No Gaussian bridge, path invariance or
independence after conditioning is a hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Real
open scoped Topology

def packetSD (q:Tilt) (k N:ℕ):ℝ:=terminalSd N (k+1) (fun i:Fin (2*N)=>geomSuccess q (k+i.val))
def packetMean (q:Tilt) (k d:ℕ):ℝ:=chargeMean (k+1) (fun i:Fin d=>geomSuccess q (k+i.val))
def packetOffset (q:Tilt) (k N n:ℕ):ℝ:=(packetMean q k (2*N)-(n:ℝ))/packetSD q k N

theorem packet_local (N k n:ℕ→ℕ) (M:ℕ→ℝ) (P:∀j,0<M j)
    (hN:∀j,1≤N j) (div:Tendsto N atTop atTop) {u v B x:ℝ}
    (hu:0<u) (hv:0<v) (hB:0<B)
    (lo:∀j,u*(N j:ℝ)≤M j) (hi:∀j,M j≤v*(N j:ℝ))
    (endp:∀j,((k j+2*N j:ℕ):ℝ)≤B*M j)
    (H:Tendsto (fun j=>packetOffset (boltzTilt (M j) (P j)) (k j) (N j) (n j)) atTop (𝓝 x)):
    Tendsto (fun j=>packetSD (boltzTilt (M j) (P j)) (k j) (N j)*
      packetPrice (boltzTilt (M j) (P j)) (k j) (2*N j) (n j)) atTop (𝓝 (normalDensity x)) :=
  full_boltzmann_lattice_local_limit N k n M P hN div hu hv hB lo hi endp H

/-- After exact pinning, the conditional mass at any standardized
interior split is Gaussian with the correct bridge normalization
sd_left sd_right / sd_whole. This statement concerns the original
two *full* geometric vectors and includes the atom of the pin itself. -/
theorem pinned_interior_lattice_limit (N k s t:ℕ→ℕ) (M:ℕ→ℝ) (P:∀j,0<M j)
    (hN:∀j,1≤N j) (div:Tendsto N atTop atTop) {u v B x y z:ℝ}
    (hu:0<u) (hv:0<v) (hB:0<B) (lo:∀j,u*(N j:ℝ)≤M j) (hi:∀j,M j≤v*(N j:ℝ))
    (endp:∀j,((k j+4*N j:ℕ):ℝ)≤B*M j):
    let q:=fun j=>boltzTilt (M j) (P j)
    let w:=fun j=>2*N j
    let l:=fun j=>k j+w j
    Tendsto (fun j=>packetOffset (q j) (k j) (N j) (s j)) atTop (𝓝 x) →
    Tendsto (fun j=>packetOffset (q j) (l j) (N j) (t j)) atTop (𝓝 y) →
    Tendsto (fun j=>packetOffset (q j) (k j) (w j) (s j+t j)) atTop (𝓝 z) →
    Tendsto (fun j=>((packetSD (q j) (k j) (N j)*packetSD (q j) (l j) (N j))/packetSD (q j) (k j) (w j))*
      bridgeSplitPrice (q j) (k j) (w j) (w j) (s j+t j) (s j)) atTop
      (𝓝 (normalDensity x*normalDensity y/normalDensity z)):=by
  intro q w l X Y Z
  have two (j): (2*w j)=4*N j:=by dsimp only [w];omega
  have eL(j):((k j+2*N j:ℕ):ℝ)≤B*M j:=((by exact_mod_cast
    (show k j+2*N j≤k j+4*N j by omega) : ((k j+2*N j:ℕ):ℝ)≤((k j+4*N j:ℕ):ℝ))).trans (endp j)
  have eR(j):((l j+2*N j:ℕ):ℝ)≤B*M j:=by
    convert endp j using 1; dsimp only [l,w];congr 1;omega
  have eW(j):((k j+2*w j:ℕ):ℝ)≤B*M j:=by rw [two];exact endp j
  have wN(j):1≤w j:=by dsimp only [w];have:=hN j;omega
  have divW:Tendsto w atTop atTop:=tendsto_atTop_mono (fun j=>by dsimp only [w];omega : ∀j,N j≤w j) div
  have low(j):u/2*(w j:ℝ)≤M j:=by
    have e:u/2*(w j:ℝ)=u*(N j:ℝ):=by dsimp only [w];push_cast;ring
    rw [e];exact lo j
  have high(j):M j≤v/2*(w j:ℝ):=by
    have e:v/2*(w j:ℝ)=v*(N j:ℝ):=by dsimp only [w];push_cast;ring
    rw [e];exact hi j
  have A:=packet_local N k s M P hN div hu hv hB lo hi eL X
  have E:=packet_local N l t M P hN div hu hv hB lo hi eR Y
  have W:=packet_local w k (fun j=>s j+t j) M P wN divW (u:=u/2) (v:=v/2)
    (by positivity) (by positivity) hB low high eW Z
  have nz:normalDensity z≠0:=by unfold normalDensity;positivity
  apply ((A.mul E).div W nz).congr';filter_upwards with j
  change (_*_)*(_*_)/(_*_)=_ * bridgeSplitPrice (q j) (k j) (w j) (w j) (s j+t j) (s j)
  rw [bridge_split_price,show w j+w j=2*w j by omega]
  dsimp only [q,w,l];simp only [div_eq_mul_inv,mul_inv_rev];ring

#print axioms pinned_interior_lattice_limit
end KiwiLean.R007.BlockFourier
