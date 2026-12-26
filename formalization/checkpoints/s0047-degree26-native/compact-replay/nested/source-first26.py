#!/usr/bin/env python3
"""Projection of native source-only bills out of unresolved suffix blocks.
No new numerical source values. All extracted declarations retain names/types/proofs.
Takes the SHA-bound output of reconstruct-suffix26.py; originals 0..3 untouched."""
from pathlib import Path
import argparse, sys, json, hashlib, re
p=argparse.ArgumentParser();p.add_argument('overlay',type=Path);p.add_argument('v1',type=Path);p.add_argument('--manifest',type=Path,required=True);a=p.parse_args()
o=a.overlay/'KiwiLean/S0047';M=json.loads(a.v1.read_bytes());old=dict(M['source_blobs']);N='Finite26Suffix';NS='FiniteAtlas26.NativeSuffix'
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
def src(n):
 p=o/(N+n+'.lean');b=p.read_bytes()
 if git(b)!=old[N+n]:raise ValueError('unexpected original '+n)
 return b.decode()
def emit(n, imports, body,ns=NS):
 v=''.join('import KiwiLean.S0047.'+q+'\n' for q in imports)+'\nnamespace KiwiLean.S0047.'+ns+'\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'+body.strip()+'\n\nend\nend KiwiLean.S0047.'+ns+'\n'
 (o/(N+n+'.lean')).write_text(v);M['source_blobs'][N+n]=git(v.encode())
def body(s):return s.split('set_option maxRecDepth 35000\n\n',1)[1].split('\nend\nend KiwiLean',1)[0].strip()
oldblocks=[src('Block'+str(i)) for i in range(68)]; oldcomplete=body(src('Complete')); origjoin=body(src('Join'))
sdecls={};tdecls={}
for i in range(4,68):
 oldbody=body(oldblocks[i]); ds=re.split(r'(?=^(?:private theorem|theorem|def) )',oldbody,flags=re.M);sdecls[i]=[];tdecls[i]=[]
 for d in ds:
  if not d.strip():continue
  name=re.match(r'(?:private theorem|theorem|def) (\w+)',d)[1]
  dest=sdecls[i] if re.fullmatch(r'(?:srows|src|slab|slab_src)\d+',name) else tdecls[i] if re.fullmatch(r'(?:tr\d+(?:_\d+)?|slab_tr\d+)',name) else None
  assert dest is not None, name;dest.append(d.strip())
 assert len(re.findall(r'^theorem src\d+ :',oldbody,re.M))==sum(d.startswith('theorem src') for d in sdecls[i])
 assert len(re.findall(r'^private theorem tr',oldbody,re.M))==sum(d.startswith('private theorem tr') for d in tdecls[i])
for j in range(8):
 ks=range(4+8*j, min(12+8*j,68)); pack='SourcePack'+str(j);emit(pack,[N+'Inputs'],'\n\n'.join(d for i in ks for d in sdecls[i]))
 for i in ks:emit('Block'+str(i),[N+pack],'\n\n'.join(tdecls[i]))
a1=oldcomplete.index('theorem all_tr :');a2=oldcomplete.index('#print axioms all_src')
emit('AllSource',[N+'Correct',*[N+'Block'+str(i) for i in range(4)],*[N+'SourcePack'+str(i) for i in range(8)]],oldcomplete[:a1]+'#print axioms all_src\n')
# Full target aggregate now transparently inherits the exact same all_src and cover.
emit('Complete',[N+'AllSource',*[N+'Block'+str(i) for i in range(68)]],oldcomplete[a1:a2]+'#print axioms all_src\n#print axioms all_tr\n')
# Verify the actual group characters as soon as the source prefix and source-only pack have passed.
prefix=origjoin[origjoin.index('private theorem prefix_cover'):origjoin.index('private theorem all_trg')]
srcEq=origjoin[origjoin.index('private theorem src_eq'):origjoin.index('private theorem trg_eq')]
compat=origjoin[origjoin.index('def convert'):origjoin.index('private theorem src_eq')]+origjoin[origjoin.index('private theorem trg_eq'):origjoin.index('private theorem prefix_cover')]
# Symmetry of an irreducible isn't assumed: normalization + pointwise equality gives the real source.
physical='''open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset FiniteCore

'''+srcEq+prefix+'''
theorem table_genuine : ∀ u ∈ quickClassCatalogue 26,
    X u = directEndpoint (finiteSource 16).rowLens (quickFullRows 26 u) := by
  apply sparse_source (n:=26) (canonicalTableau _ (finiteSource_card 16)) X
  · exact NativeWeights.complete_norm
  · rw [source_rows]
    exact all_src

theorem actual_character (a : Tableau 26 (finiteSource 16)) (g : Equiv.Perm (Fin 26)) :
    (X g.cycleType : ℂ) = (spechtRep a).character g := by
  rw [table_genuine _ (by rw [quickClassCatalogue_eq]; exact cycleType_mem g),quickFullRows_eq,fullCycleRows_perm]
  exact (directEndpoint_correct 26).genuine le_rfl a g

theorem actual_energies (p : Bool) :
    energy (quickClassCatalogue 26) (classSize 26) (twiceSignedRow p X) = U p := by
  rw [class_energy_ordered]
  cases p
  · exact NativeWeights.complete_neg
  · exact NativeWeights.complete_pos

#print axioms actual_character
#print axioms actual_energies
'''
emit('PhysicalSource',[N+'AllSource','Finite26DirectAgrees','FiniteOracle26WeightsComplete',*['FiniteAtlas26Block'+str(i) for i in range(7)]],physical,'FiniteAtlas26.NativeSuffixEarly')
early='''open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset FiniteCore

'''+compat+'''
/-- Converts each certified numerical target in the spectral (non-structural) regime
into the two positive multiplicities of the actual Specht exchange operators. -/
attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem actual_spectral_row (a : Tableau 26 (finiteSource 16)) {μ : YoungDiagram}
    (t : Tableau 26 μ) (hr : ExteriorRequired μ) (h7 : 6 < μ.colLen 0)
    (h23 : μ.colLen 0 < 23) (hgap : μ.rowLen 0 < max 2 (μ.rowLen 1)+4)
    (ok : NativeSuffix.targetOK μ.rowLens = true) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  have H : targetCheck μ.rowLens = true := by
    rw [trg_eq, ← NativeSuffix.fitted_eq]
    exact ok
  have S : shortPairCheck 26 directEndpoint X U (entries.map FiniteCore.Entry.cls) limit μ.rowLens = true := by
    rw [FiniteCore.check_eq verified]
    unfold targetCheck FiniteCore.sixOffCheck at H
    simpa only [length_rowLens,readRow_rowLens,ite_eq_right (by omega :
      ¬ (μ.colLen 0 ≤ 6 ∨ 26 ≤ μ.colLen 0 + 3 ∨ max 2 (μ.rowLen 1) + 4 ≤ μ.rowLen 0))] using H
  have hb : rowNeedsBoth μ.rowLens = true := by simpa only [rowNeedsBoth,length_rowLens,
    readRow_rowLens,decide_eq_true_eq,ExteriorRequired] using hr
  simp only [shortPairCheck,hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at S
  let Y := shortTarget 26 directEndpoint μ.rowLens
  let cut := prefixAt (entries.map FiniteCore.Entry.cls) (limit μ.rowLens)
  have hh (p : Bool) (hc : prefixGood 26 X Y U cut p = true) : 0 < signedMultiplicity a t p := by
    have V := of_decide_eq_true hc
    apply signedMultiplicity_pos_of_class_certificate a t p X Y _ _ cut _ V.1
    · simpa only [←quickClassCatalogue_eq,actual_energies] using V.2
    · exact actual_character a
    · exact fun g => shortTarget_genuine t le_rfl directEndpoint (directEndpoint_correct 26) g
    · intro u hu
      rw [←quickClassCatalogue_eq]
      exact order_valid u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
  exact ⟨hh true S.1,hh false S.2⟩

theorem first_128_actual (a : Tableau 26 (finiteSource 16)) {μ : YoungDiagram}
    (t : Tableau 26 μ) (hr : ExteriorRequired μ) (h7 : 6 < μ.colLen 0)
    (h23 : μ.colLen 0 < 23) (hgap : μ.rowLen 0 < max 2 (μ.rowLen 1)+4)
    (mem : μ.rowLens ∈ NativeSuffix.slab0 ++ NativeSuffix.slab1 ++ NativeSuffix.slab2 ++ NativeSuffix.slab3) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  have all128 : (NativeSuffix.slab0 ++ NativeSuffix.slab1 ++ NativeSuffix.slab2 ++ NativeSuffix.slab3).all NativeSuffix.targetOK = true := by
    simp only [List.all_append,NativeSuffix.slab_tr0,NativeSuffix.slab_tr1,NativeSuffix.slab_tr2,NativeSuffix.slab_tr3,Bool.and_true]
  exact actual_spectral_row a t hr h7 h23 hgap (List.all_eq_true.mp all128 μ.rowLens mem)

#print axioms actual_spectral_row
#print axioms first_128_actual
'''
emit('PhysicalFirst128',[N+'PhysicalSource'],early,'FiniteAtlas26.NativeSuffixEarly')
assert all(M['source_blobs'][N+'Block'+str(i)]==old[N+'Block'+str(i)] for i in range(4))
M['source_first']={'untouched_checked_blocks':[0,1,2,3],'separated_source_packs':8,'original_manifest_git_blob':git(a.v1.read_bytes()),'source_only_endpoint':'KiwiLean.S0047.FiniteAtlas26.NativeSuffixEarly.actual_character','early_two_sign_endpoint':'KiwiLean.S0047.FiniteAtlas26.NativeSuffixEarly.first_128_actual'}
a.manifest.write_text(json.dumps(M,sort_keys=True,indent=2)+'\n')
print('Source-first files:',len(M['source_blobs']),'; 64 uncompiled late blocks refactored, first four byte-identical.')
