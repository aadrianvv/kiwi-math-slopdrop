import KiwiLean.R404.RingRoughRailChild
import KiwiLean.R404.Dec25CorridorSeamTranspose

/-! A horizontal split is a vertical split in the transposed query.
This changes the read of the same sampled field by a deterministic
permutation. Neither a second random field nor an independence
assumption enters the recursion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {A : Banks} {w : Seam.Window} {p q : Tile}

theorem flip_sites (p : Tile) (n : ℕ) : (flipped p n).sites = swapSet (p n).sites := by
  ext
  simp only [flipped,Rect.sites,swapSet,mem_preimage,mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap]
  tauto

theorem exchanged (A : Banks) (n : ℕ) : sites (exchange A) n = swapSet (sites A n) := by
  ext x
  constructor
  · rintro ⟨d,h,hx⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    rw [flip_sites] at hx
    exact ⟨p,hp,hx⟩
  rintro ⟨d,h,hx⟩
  exact ⟨flipped d,Finset.mem_image_of_mem flipped h,by rw [flip_sites];exact hx⟩

theorem flipped_rated (h : Rated p) : Rated (flipped p) := by
  rw [Rated,flipped_margins];exact h

theorem Regular.swap (h : Regular A w) : Regular (exchange A) (reversed w) := by
  refine ⟨?_,h.vertical,h.horizontal,?_⟩
  · intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
    exact flipped_rated (h.rated _ hd)
  intro x hx
  rw [grades,exchange_catalog] at hx
  obtain ⟨a,b,c,d⟩ := h.free x hx
  exact ⟨c,d,a,b⟩

theorem Tip.swap (h : Tip A w p) : Tip (exchange A) (reversed w) (flipped p) := by
  refine ⟨flipped_rated h.rated,?_,h.long.symm,?_,?_,h.clearY,h.clearX⟩
  · filter_upwards [h.live] with n hit
    obtain ⟨x,hx⟩ := hit
    rw [flip_sites]
    exact ⟨x.swap,by change x.swap.swap ∈ (p n).sites;rwa [Prod.swap_swap]⟩
  · filter_upwards [h.inside] with n sub
    rw [flip_sites,exchanged]
    exact preimage_mono sub
  rw [flipped_margins,exchange_catalog]
  exact h.fixed

theorem Remote.swap (far : Remote p q) : Remote (flipped p) (flipped q) := by
  obtain ⟨c,cp,h⟩ := far
  refine ⟨c,cp,?_⟩
  filter_upwards [h] with n high x hx y hy
  rw [flip_sites] at hx hy
  have eq : latticeDist x.swap y.swap = latticeDist x y := latticeDist_orientSite true false x y
  rw [← eq]
  exact high x.swap hx y.swap hy

def swapField := orientConfig true false

theorem swap_twice (u : Config) : swapField (swapField u) = u := by
  funext x
  change u x.swap.swap = u x
  rw [Prod.swap_swap]

theorem swap_read (A : Banks) (w : Seam.Window) (p q : Tile) (b : Bool) (n : ℕ) :
    passage A w p q b n =
      swapField ⁻¹' passage (exchange A) (reversed w) (flipped p) (flipped q) b n := by
  have dom : slab (exchange A) (reversed w) n = swapSet (slab A w n) := by
    rw [slab,exchanged,show drawn (reversed w) = flipped (drawn w) by rfl,flip_sites];rfl
  ext u
  simp only [passage,mem_preimage,mem_ofPred_eq,sameColour_sites,dom,flip_sites]
  exact swap_across _ _ _

#print axioms Tip.swap
#print axioms swap_read
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
