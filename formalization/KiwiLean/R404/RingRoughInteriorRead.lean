import KiwiLean.R404.RingRoughDeleteFork
import KiwiLean.R404.RingMarkedMosaic
import KiwiLean.R404.RingRawOpposite
import KiwiLean.R404.RingWireDefs

/-! A deterministic two-sided comparison between a true marked crossing
and every interior discretization between the indicated port bounds. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead

def interiorRead {V : Set Site} (D : Pointed V) (z : Triple) (d w : ℝ) (ω : Config) : Prop :=
  ∀ W : Set Site, D.rimAgreement W ω → ∀ S P Q : Set Site,
    D.deepSites d ⊆ S →
    D.arcTube 0 (z 0) w ⊆ P → P ⊆ D.arcTube 0 (z 0) (2*w) →
    D.arcTube (z 1) (z 2) w ⊆ Q → Q ⊆ D.arcTube (z 1) (z 2) (2*w) →
    (D.whiteWire z W ↔ across ((W ∩ V) ∩ S) P Q)

theorem read_after_deletion {V : Set Site} (D : Pointed V) (z : Triple) {g cut out h b : ℝ}
    (gp : 0 < g) (first : g ≤ z 0) (mid : g ≤ z 1-z 0) (third : g ≤ z 2-z 1)
    (last : g ≤ 2*π-z 2) (cp : 0 < cut) (co : cut ≤ out) (small : out ≤ 1/100)
    (wide : 8*out ≤ g/8) (hp : 0 < h) (hb : h ≤ b) (bc : 16*b ≤ cut)
    (fine : 4*(tileConstant*(radius V)^(-holder)) ≤ h)
    {ω : Config} (safe : ω ∉ D.forkEscape h b out) (tips : ω ∉ D.dualTipBad z cut out)
    (attach : D.localAttachment (8*b) (cut/8) ω)
    (reverse : D.localAttachment (8*b) (cut/8) (flipColors ω)) :
    D.interiorRead z (h/2) (4*b) ω := by
  intro W same S P Q core pl pu ql qu
  rw [show 2*(4*b) = 8*b by ring] at pu qu
  let e := tileConstant*(radius V)^(-holder)
  change 4*e ≤ h at fine
  have ep : 0 < e := mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos _)
  have room : out+2*e ≤ 1/4 := by linarith only [fine,hb,bc,co,small]
  have mesh : 16*e ≤ cut := by linarith only [fine,hb,bc,hp]
  have space : 3*out < g/8-2*(8*b) := by linarith only [wide,bc,co,cp]
  have span : 8*b ≤ cut/2 := by linarith only [bc]
  have a0 : 0 ≤ z 0 := gp.le.trans first
  have ab : z 0 ≤ z 1 := sub_nonneg.mp (gp.le.trans mid)
  have cd : z 1 ≤ z 2 := sub_nonneg.mp (gp.le.trans third)
  have top : z 2 ≤ 2*π := sub_nonneg.mp (gp.le.trans last)
  have right : g ≤ 2*π+0-z 2 := by simpa only [add_zero] using last
  have left : g ≤ 2*π+z 0-2*π := by linarith only [first]
  have sub (l u : ℝ) : D.arcTiles l u ⊆ D.arcTube l u (8*b) :=
    D.tile_in_tube (by change e ≤ 8*b; linarith only [fine,hb,hp])
  constructor
  · intro full
    rcases D.marked_arc_alternative a0 ab cd top (W \ D.forkZone h b ω) with
      ⟨x,hx,y,hy,path⟩ | ⟨x,hx,y,hy,path⟩
    · have gap := D.tube_apart gp mid right (sub _ _ hx) (sub _ _ hy)
      obtain ⟨i,hi,j,hj,p⟩ := D.fork_free_crop same hb fine
        (by change b+2*e ≤ 1/4; linarith only [room,bc,co,cp]) hx hy
        (by linarith only [gap,space,bc,co,cp]) path
      exact ⟨i,pl hi,j,ql hj,p.mono (V:=(W ∩ V) ∩ S) (fun _ hz => ⟨hz.1,core hz.2⟩)⟩
    have gap := D.tube_apart gp third left (sub _ _ hx) (sub _ _ hy)
    have realPath := D.remove_dark_fakes same (cp.trans_le co)
      (by change h+out+2*e ≤ 1/4; linarith only [hb,fine,bc,co,small]) safe
      (by linarith only [space,gap,cp,co]) path
    have dark : D.rimAgreement Wᶜ (flipColors ω) := by
      intro i vi t low
      rw [spin_flip_open]
      exact not_congr (same i vi t low)
    have opp := D.tube_to_true_banks dark gp third left a0 le_rfl cp co span space mesh room
      reverse (fun ht => tips (Or.inr ht)) (sub _ _ hx) (sub _ _ hy) realPath
    exact (D.raw_opposite z W full opp).elim
  rintro ⟨x,hx,y,hy,path⟩
  exact D.tube_to_true_banks same gp mid right le_rfl top cp co span space mesh room
    attach (fun ht => tips (Or.inl ht)) (pu hx) (qu hy) (path.mono inter_subset_left)

#print axioms read_after_deletion
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
