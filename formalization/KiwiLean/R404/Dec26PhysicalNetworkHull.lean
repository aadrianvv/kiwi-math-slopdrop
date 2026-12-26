import KiwiLean.R404.Dec26CommonBankLaw
import KiwiLean.R404.Dec25CorridorSlitRectangles
import KiwiLean.R404.RingWiredExterior

/-! Common-probe queries to variable west boundary intervals on the very same
critical field.  All lattice formulas include n=0.  In particular no equality
between an exterior site and an inside boundary vertex is assumed. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead
open Set MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open scoped Topology Classical
noncomputable section

def blown (R : Rect) (n : ℕ) : Rect :=
  ⟨R.xlo*n,R.xhi*n,R.ylo*n,R.yhi*n⟩

def netSites {τ : Type*} (P : τ → Rect) (n : ℕ) : Set Site :=
  ⋃ i, (blown (P i) n).sites

def boardAt (k : ℕ) : Rect := ⟨-(k:ℤ),k,-(k:ℤ),k⟩
def westAt (k : ℕ) (u v : ℤ) : Rect := ⟨-(k:ℤ),-(k:ℤ),u,v⟩

def physicalNetHit {τ : Type*} (k : ℕ) (P : τ → Rect) (u v : ℤ) (n : ℕ) : Set Config :=
  ⋃ i, {ω | RimRead.across ((blown (boardAt k) n).sites ∩ {z | ω z=true})
                  (blown (P i) n).sites (blown (westAt k u v) n).sites}

def physicalNetPattern {τ ι : Type*} (k : ℕ) (P : τ → Rect) (u v : ι → ℤ)
    (yes no : Finset ι) (n : ℕ) : Set Config :=
  {ω | (∀ i ∈ yes,ω ∈ physicalNetHit k P (u i) (v i) n) ∧
        ∀ i ∈ no,ω ∉ physicalNetHit k P (u i) (v i) n}

theorem blown_west (k n : ℕ) (u v : ℤ) :
    (blown (westAt k u v) n).sites = westPort (k*n) (u*(n:ℤ)+1) (v*(n:ℤ)) := by
  ext y
  simp only [blown,westAt,westPort,Rect.sites,Set.mem_ofPred_eq,Nat.cast_mul,
    neg_mul,add_sub_cancel_right]
  omega

theorem physical_network_exact {τ : Type*} (k : ℕ) (P : τ → Rect) (u v : ℤ) (n : ℕ) :
    physicalNetHit k P u v n =
      bankEvent (fun m => (blown (boardAt k) m).sites) (netSites P) (fun m => k*m) u v n := by
  ext ω
  simp only [physicalNetHit,RimRead.across,bankEvent,netSites,Set.mem_ofPred_eq,mem_iUnion,
    blown_west]
  change (∃ i, ∃ x ∈ (blown (P i) n).sites, ∃ y ∈ _,
    Walk ((blown (boardAt k) n).sites ∩ openSites ω) x y) ↔ _
  rw [inter_comm (blown (boardAt k) n).sites (openSites ω)]
  constructor
  · rintro ⟨i,x,hx,y,hy,path⟩
    exact ⟨x,⟨i,hx⟩,y,hy,path⟩
  rintro ⟨x,⟨i,hx⟩,y,hy,path⟩
  exact ⟨i,x,hx,y,hy,path⟩

theorem physical_network_patterns {τ ι : Type*} (k : ℕ) (P : τ → Rect)
    (c : ℤ) (u v : ι → ℤ) (mid : ∀ i, u i ≤ c ∧ c ≤ v i)
    (long : ∀ i, u i < v i)
    (single : ∀ i j, u i < v j → ∃ L : ℝ, Tendsto (fun n =>
      (siteLaw critical).real (physicalNetHit k P (u i) (v j) n)) atTop (𝓝 L))
    (yes no : Finset ι) :
    ∃ L : ℝ, Tendsto (fun n =>
      (siteLaw critical).real (physicalNetPattern k P u v yes no n)) atTop (𝓝 L) := by
  have p := patterns_from_single_banks (fun m => (blown (boardAt k) m).sites)
    (netSites P) (fun m => k*m) (siteLaw critical) c u v mid long
    (by simpa only [← physical_network_exact] using single) yes no
  simpa only [physicalNetPattern,bankPattern,physical_network_exact] using p

#print axioms physical_network_exact
#print axioms physical_network_patterns
end
end KiwiLean.R404.Triangular.Drive.ArcRead

