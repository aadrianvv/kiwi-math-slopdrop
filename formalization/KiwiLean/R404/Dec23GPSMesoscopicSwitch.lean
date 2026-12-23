import KiwiLean.R404.Dec23GPSFourAnnularChannels

/-! A true single-hex toggle can be replaced by painting the complete
mesoscopic ball in its toggle color, without changing *any* connection
among exterior boundary sites, simultaneously in either color and either
toggle state. The certificates are the ordinary initial four arms at the
marked hex and the absence of an ordinary fifth annular arm. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal

def pointPalette (t:ℕ) (u:Config) (b state:Bool) : Set Site :=
  patchSites t u b ∪ {z|z=0 ∧ state=b}
def diskPalette (r t:ℕ) (u:Config) (b state:Bool) : Set Site :=
  shellSites r t u b ∪ {z|z∈boxAround 0 r ∧ state=b}

private theorem port_or_away {r t:ℕ} {u:Config} {b:Bool} {x y:Site} {V:Set Site}
    (wide:r<t) (rim:latticeDist 0 x=t) (W:Walk V x y)
    (out:∀z∈V,z∉boxAround 0 r→z∈shellSites r t u b) :
    Walk (shellSites r t u b) x y ∨ ∃P:Passage u r t b,P.tip=x := by
  let D:=(boxAround 0 r)ᶜ
  have far:x∈D:=by change ¬latticeDist 0 x≤r;omega
  have sub:V∩D ⊆ shellSites r t u b:=fun z h=>out z h.1 h.2
  rcases W.stay_or_first_exit far with stay | ⟨v,z,p,adj,_,inside⟩
  · exact Or.inl (stay.mono sub)
  · have inB:z∈boxAround 0 r:=by simpa only [D,mem_compl_iff,not_not] using inside
    have l1:latticeDist 0 z≤r:=inB
    have l2:¬latticeDist 0 v≤r:=p.target_mem.2
    have l3:=(latticeDist_triangle 0 z v).trans
      (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm adj)))
    exact Or.inr ⟨⟨v,x,by omega,rim,(p.mono sub).symm⟩,rfl⟩

private theorem fan_to_center {r t:ℕ} {u:Config} {b:Bool}
    {A:Clock.Threads u {z|latticeDist 0 z=t}} (F:Fan r t A) (sep:(r+1)+1<t)
    (sealed:¬∃w:Nolin.MixedWord 5,u∈Nolin.relaxedEvent w (r+1) t)
    (P:Passage u r t b) : Walk (pointPalette t u b b) P.tip 0 := by
  obtain ⟨n,cn,wire⟩:=F.all_channels P sep sealed
  have connector:Walk (patchSites t u b) (Clock.neighbor (A.direction n)) (F.port n).entry:=
    by rw [cn];exact F.rooted n
  have back:Walk (patchSites t u b) P.tip (Clock.neighbor (A.direction n)) :=
    ((P.trace.symm.trans wire).mono sdiff_subset).trans connector.symm
  exact (back.mono subset_union_left).tail (adjacent_symm (Clock.neighbor_adjacent _)) (Or.inr ⟨rfl,rfl⟩)

theorem Fan.switch_iff_disk {r t:ℕ} {u:Config} {A:Clock.Threads u {z|latticeDist 0 z=t}}
    (F:Fan r t A) (sep:(r+1)+1<t)
    (sealed:¬∃w:Nolin.MixedWord 5,u∈Nolin.relaxedEvent w (r+1) t)
    (b state:Bool) {x y:Site} (rx:latticeDist 0 x=t) (ry:latticeDist 0 y=t) :
    Walk (pointPalette t u b state) x y ↔ Walk (diskPalette r t u b state) x y := by
  have w:r<t:=by omega
  have hub:(0:Site)∈boxAround 0 r:=by simp [boxAround,latticeDist_self]
  have px {z:Site} (h:z∈pointPalette t u b state) (off:z∉boxAround 0 r):z∈shellSites r t u b := by
    rcases h with p | ⟨eq,_⟩
    · exact ⟨p,off⟩
    · exact (off (eq ▸ hub)).elim
  have dx {z:Site} (h:z∈diskPalette r t u b state) (off:z∉boxAround 0 r):z∈shellSites r t u b := by
    rcases h with p | ⟨inr,_⟩
    · exact p
    · exact (off inr).elim
  have sp:shellSites r t u b⊆pointPalette t u b state:=fun _ h=>Or.inl h.1
  have sd:shellSites r t u b⊆diskPalette r t u b state:=subset_union_left
  by_cases active:state=b
  · subst state
    constructor
    · apply Walk.mono
      intro z h
      by_cases inside:z∈boxAround 0 r
      · exact Or.inr ⟨inside,rfl⟩
      · exact Or.inl (px h inside)
    · intro conn
      rcases port_or_away w rx conn (fun _=>dx) with avoid|⟨P,idP⟩
      · exact avoid.mono sp
      rcases port_or_away w ry conn.symm (fun _=>dx) with avoid|⟨Q,idQ⟩
      · exact avoid.symm.mono sp
      rw [←idP,←idQ]
      exact (fan_to_center F sep sealed P).trans (fan_to_center F sep sealed Q).symm
  · have notHub : pointPalette t u b state⊆patchSites t u b :=
      fun _ h=>h.elim id (fun e=>(active e.2).elim)
    constructor
    · intro conn
      rcases port_or_away w rx conn (fun _=>px) with avoid|⟨P,idP⟩
      · exact avoid.mono sd
      rcases port_or_away w ry conn.symm (fun _=>px) with avoid|⟨Q,idQ⟩
      · exact avoid.symm.mono sd
      rw [←idP,←idQ] at conn ⊢
      exact (F.annular_detour P Q sep sealed (conn.mono notHub)).mono sd
    · exact Walk.mono (fun _ h=>h.elim (fun s=>sp s) (fun e=>(active e.2).elim))

/-- The palette equalities are with the actual Boolean site configurations,
not a new abstract switching relation. -/
theorem single_vs_painted_disk {r t:ℕ} {u:Config} (four:physicalArms 0 t u)
    (sep:(r+1)+1<t) (sealed:¬∃w:Nolin.MixedWord 5,u∈Nolin.relaxedEvent w (r+1) t)
    (b state:Bool) {x y:Site} (rx:latticeDist 0 x=t) (ry:latticeDist 0 y=t) :
    Walk {z|z∈boxAround 0 t ∧ Function.update u 0 state z=b} x y ↔
      Walk {z|z∈boxAround 0 t ∧ (if z∈boxAround 0 r then state else u z)=b} x y := by
  obtain ⟨A,loc⟩:=(at_origin t u).mp four
  obtain ⟨F⟩:=make_fan (by omega: r+1<t) A loc
  have point : {z|z∈boxAround 0 t ∧ Function.update u 0 state z=b}=pointPalette t u b state := by
    ext z;by_cases e:z=0
    · subst z;simp [pointPalette,patchSites,boxAround,latticeDist_self]
    · simp [pointPalette,patchSites,e]
  have disk : {z|z∈boxAround 0 t ∧ (if z∈boxAround 0 r then state else u z)=b}=diskPalette r t u b state := by
    ext z;by_cases h:z∈boxAround 0 r
    · have h':z∈boxAround 0 t:=(show latticeDist 0 z≤r from h).trans (by omega)
      simp [diskPalette,shellSites,h,h']
    · have e:z≠0:=by rintro rfl;exact h (by simp [boxAround,latticeDist_self])
      simp [diskPalette,shellSites,patchSites,h,e]
  rw [point,disk]
  exact F.switch_iff_disk sep sealed b state rx ry

#print axioms Fan.switch_iff_disk
#print axioms single_vs_painted_disk
end KiwiLean.R404.Triangular.GPSLocal
