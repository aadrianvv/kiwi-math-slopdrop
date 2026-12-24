import KiwiLean.R404.Dec24GPSParticleBuffers
import KiwiLean.R404.Dec24GPSActualDiskRemote

/-! No fitted boundary conditions. A concrete probe at any mesoscopic
tile uses precisely the digital Euclidean disk of radius 2b·1024^k
as its conditioning reference. Only distance-to-the-outer-rim and the
ordinary sizes of the buffers are needed. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real Metric KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross

theorem translate_rounded_circle (q w : Site) (B : ℝ) :
    translatedRegion q (gpsCenterDisk (center w) B) = gpsCenterDisk (center (w-q)) B := by
  ext s
  change dist (center (q+s)) (center w)≤B ↔ dist (center s) (center (w-q))≤B
  rw [gps_center_distance,gps_center_distance,show q+s-w=s-(w-q) by abel]

def canonicalProbe {c ℓ B : ℝ} (q w z : Site) (b k : ℕ) (lp : 1≤ℓ)
    (wide : 200*ℓ≤(b:ℝ)) (cheap : (1-c)^k≤1/2) (close : z∈disk ℓ)
    (space : dist (center q) (center w)+2*((b*1024^k)*4^k:ℕ)≤B) :
    AreaProbe c (gpsCenterDisk (center w) B) := by
  let n:=b*1024^k
  let N:=n*4^k
  have grow : b≤n:=le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow k 1024 (by decide))
  have gn : (b:ℝ)≤(n:ℝ):=by exact_mod_cast grow
  have sn : 0≤(N:ℝ):=Nat.cast_nonneg _
  have sr : dist (center q) (center w)≤B:=by
    change dist (center q) (center w)+2*(N:ℝ)≤B at space;linarith
  have nb : 20≤n:=by exact_mod_cast (show (20:ℝ)≤(n:ℝ) by linarith only [gn,wide,lp])
  have incl (a : ℕ) : boxAround 0 a⊆disk (2*(a:ℝ)):=by
    intro x hx
    have H : (siteRadius x:ℝ)≤(a:ℝ):=by exact_mod_cast mem_boxAround_zero.mp hx
    exact (euclideanRadius_le_lattice x).trans (by linarith only [H])
  have C : disk (100*ℓ)⊆boxAround 0 b := by
    intro x hx
    apply mem_boxAround_zero.mpr
    exact_mod_cast (show (siteRadius x:ℝ)≤(b:ℝ) by
      linarith only [latticeRadius_le_twice_euclidean x,show euclideanRadius x≤100*ℓ from hx,wide])
  have D : Domain (translatedRegion q (gpsCenterDisk (center w) B)):=by
    rw [translate_rounded_circle]
    apply lattice_circle_is_domain (dist_nonneg.trans sr)
    rw [←translate_rounded_circle]
    change dist (center (q+0)) (center w)≤B
    rwa [add_zero]
  exact {
    center:=q
    offset:=z
    scale:=ℓ
    scale_pos:=lp
    close:=close
    b:=b
    m:=k
    j:=k
    bmin:=by exact_mod_cast (show (5:ℝ)≤(b:ℝ) by linarith only [wide,lp])
    bwide:=nb
    cheap:=cheap
    target:=C
    refDomain:=disk (2*(n:ℝ))
    dom:=D
    refDom:=disk_domain (by positivity : 0≤2*(n:ℝ))
    mainRoom:=(incl N).trans (disk_buffer_interior q space)
    refRoom:=incl n
    fresh:=by
      intro x hx
      exact (show euclideanRadius x≤50*ℓ+1 from hx).trans (by linarith only [wide,lp,gn]) }

#print axioms canonicalProbe
end KiwiLean.R404.GPSOccupation
end
