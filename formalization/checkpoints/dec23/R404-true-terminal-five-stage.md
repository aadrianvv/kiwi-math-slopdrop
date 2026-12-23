# R404 · true untruncated terminal Fourier shell: strict native receipt

Status: verified component of rank 7, **not the full near-critical profile**. Ordinary percolation geometry remains explicit. For the actual untruncated Bernoulli exterior, the characteristic function decays at Fisher scale and the finite-size mass has all differences uniformly bounded, with the original 4s shell radius. No finite-horizon truncation, idealized exterior, assumed shell smoothness, or extra axiom.

Five sequential one-file strict Lean replays, one shared compiler at a time; each with `-j1 -DwarningAsError=true --error=hasSorry`. All exit 0. Terminal declarations audit [propext, Classical.choice, Quot.sound]. The previous strict eight-endpoint front is `f899a53107a27f64dfe3916f0db85a416e8d1a4a` (`R404-first-eight-strict.md`); the exact new terminal source is carried here and in the original critical-terminal checkpoint `5da44baa500b6385478c2a5371ed4cbad5d62716`.

## Exact replay

The mechanical source bundler below preserves declarations and original proof terms, using scoped sections and redirecting original cross-module imports to earlier strict aggregates. For the following 48 original source files plus the earlier two front-stage inputs, the manifest gives exact source fingerprints. The large generated blocks are reconstructed without a second copy of the preexisting proof corpus. No stub .oleans or assumed theorem declarations are used.

### Dependency order and original SHA256

```text
35c7f77f8d4134f934b7b61e956a6b911ae94a0254001b328e04640595c5711d  KiwiLean.R404.TriangularTerminalRecords
aebc4fac0678e71d7ac2fb629d8492dd7ad5ee65d86b5734ee0af6855f6f1e12  KiwiLean.R404.Dec23TerminalIntegral
012e531e250e4f7352c0606fbbc55397cecaa70d593eb5d452b612c4bb3460e4  KiwiLean.R404.ReservoirTrials
98be694e6eb3642a2a08d60e80dd8a9cd71967d7afa7423f1a8258aaf506d96c  KiwiLean.R404.TriangularFreshTrialConditioning
810b61911816abb467adee93b09971b080bb95973ef1e6c1779a882bbbeae3c9  KiwiLean.R404.TriangularLowerRepresentative
5323a7d75ff503398e6d48b9d391ee3c7f3a7ca9fe0b71b0b85e07adad25df3a  KiwiLean.R404.TriangularRepresentativeTrials
fdf4dca727ee234505517473bad79d4c7b28ef4e2a6954ab8975f1518ca4c81b  KiwiLean.R404.TriangularRepresentativeAttachment
9f7b79872fe495104bcb5fc6bc5b5bcdbb5d34418762b054ce66a2757cf8b0a9  KiwiLean.R404.TriangularGridOrient
e1bd485e19a87718fdaa57dc2100f2d291b23a394073bdeb31ee34372b01d3ab  KiwiLean.R404.TriangularShellAttachmentCount
c33915be177514bda5f8cc45dcbbb62b557c29f29f37e62ed67c441363f8f5de  KiwiLean.R404.TriangularContourNesting
a5f6d1c5fd40c21fbd5c47441243ca78e25f975ba922bcb8208e9432ad522213  KiwiLean.R404.TriangularArmProbabilityBounds
7215650031d1eeadcfa56bc3219563d3b0818eaeeb224a85c8acab1ee326daaa  KiwiLean.R404.TriangularReservoirGainGeometry
18c1607841eb22b2976e83c6ae6343c5e5d30978f3812febc77abe0255008661  KiwiLean.R404.TriangularReservoirGainMoments
c91de286df679d299755e639d297c9c8c5983eead0c6354f73cd8e23a755c05a  KiwiLean.R404.TriangularReservoirHighFreq
919cd063a7bb66fce7614fa11f03e8fc5daa10137c03d94142f53e5ba43ea52a  KiwiLean.R404.ReservoirCentral
a8bd6e9587e3e5bb46d5177d3aedebe88e1ac6a3006cacda3fdb1de56102b3a6  KiwiLean.R404.TriangularReservoirModerate
9895f0069cffc07e0f20606db790f63351780766972cefaf3947dfd3ae441efb  KiwiLean.R404.TriangularArmCoreBounds
afc3e2a8f9759e62c802d6513c48d32d709589f9af068c935d9f398c33ae633c  KiwiLean.R404.TriangularArmTranslation
07c70ef96becdd9a9f854213d4b6d11d890d66cb9d732de5744cf47ef9e018bc  KiwiLean.R404.TriangularSingleEdgeContact
8c7ab08c6b5e7d7f43ba76c1a97c67c7618e1e26b2bf277e7dc2a7eb76fe14ca  KiwiLean.R404.TriangularSimpleCrossings
7a581d32446687de2f848b20170c7dd7b38d61eb18c6cc49e4de2814fcc691a7  KiwiLean.R404.TriangularCycleAvoidVertex
11b48ea7a3c5525fcf5e5ce79f01f6d18660ba94f80c5484f427c87164932353  KiwiLean.R404.TriangularSingleContactNesting
7ea0b8cc889a156a72c8f3ce3368ed9e844d21b7576e11f5462e87e604a95b6a  KiwiLean.R404.TriangularBiconnectedContours
58a79f905e4ca63567720cf3b1f718efd9bc9c270b79f0c8562446485743adad  KiwiLean.R404.TriangularOuterFaceBridge
ad8c464c24e5bb09bb940f3c0f40d2303eaeb68a070080b46b4b10ff74eee1b0  KiwiLean.R404.TriangularRepresentativeExistence
168d613af35a0e273c25d54190a2090183de506c3eb6371a9bde08af5f44d74a  KiwiLean.R404.TriangularCrosscutGraphWalk
263cbce12ee3976aed66bbfd0782a329fc7ac0d79bcd87435f7204cb2a06d68f  KiwiLean.R404.TriangularCrosscutLowerEdges
80ebb12d1dcbfcd14c2eab81c08fe5f4aa58b54a9e5046b42087c99c0a69dba8  KiwiLean.R404.TriangularCrosscutExcursionSide
3dddc1bac212bbe6c6c211c276593b63849dcdd9a1f7b7899eb605f7a849a762  KiwiLean.R404.TriangularCrosscutContactBracket
aaa66197a0808b7a2a538256cbc3a989e336807bd77cad04aaca0dc35a8e0173  KiwiLean.R404.TriangularCrosscutInternalSplice
75afba9da0df7d397fef67ced427959614decd55177f458d7b779165c6763e72  KiwiLean.R404.TriangularCrosscutSideSplices
babc384c9c342a8c7bc731ec4dedb20f92ec94b6ac7f1b0e535e1a4c92767dc6  KiwiLean.R404.TriangularCrosscutStrictLowerSplice
2c4aedc869a024470abf72a13313b54c63367f6d538dbc2ded6f6615b200eb04  KiwiLean.R404.TriangularRepresentativeDisjoint
50bd0abf27c826f9e83840c5f7ad3277b13916aaa03f9e71bbccf0711082b101  KiwiLean.R404.TriangularClosedCrossingBlocks
88dc63ecc958d1e4242dc99fc2514888778c02c2fff1c836ebec2acb7ba5a801  KiwiLean.R404.TriangularRepresentativeBK
b9d47cadba62cc4dc419397be930768f907d2ae4ffd48b2e4e1d41c6d77ad7dc  KiwiLean.R404.TriangularRepresentativeOuterProbability
b8b3e1e11d0054ec83f69e17ab2a764bc7db07c123314de2b0662160470718e0  KiwiLean.R404.TriangularShellAttachmentProbability
8ce6d43939e9d3bb00cb6f5fc6c94ea6f0b270fe814db6eed9e706b54833766f  KiwiLean.R404.TriangularFisherAttachmentBound
69b7c46994934ee337c11d24c2a1a2be5ff6d6f65eaf7d28fbf4c7daf8da9b12  KiwiLean.R404.TriangularTerminalAttachment
a8937a8df1b3d9fca2bfd68797207ff39b9c2e4a5fb62ad08b5a46c64b2ce59f  KiwiLean.R404.TriangularFisherWidth
42ec1aa92d8f61fc31ea77bc461acc4a1c3e136c4f338c320c30fcb82b66f0e2  KiwiLean.R404.TriangularCentralConditioning
62afd322bbfb3d81a1f2cfed6d1129fe1544e45888f092450f39018533a5a91c  KiwiLean.R404.TriangularCentralCircuitGap
5a5c037e00ca5b19cffa93202983316df398f2fbdc780f90e7eacbfc8a8f1c52  KiwiLean.R404.TriangularPlanarShield
57468f0c71a16c11d2d5b7b4bc3ab785f850c1ac530f303c9be0de6b51449f1d  KiwiLean.R404.TriangularCircuitRSWInterface
3d91cd04a7b871981a5b5bec296ee62139d480483c511701fa36b6f3e50a9210  KiwiLean.R404.TriangularFisherGridPhase
6d833409cd9335e911a88caa9caa9d1841018baabc20fe3253f05bf091237416  KiwiLean.R404.TriangularTerminalPhase
b0d71d358c8c213ab08bdee43be542477a8fbc8ee8bc214acd1a3567ce143d05  KiwiLean.R404.TriangularFisherActualEnvelope
904b4482a75dc418574e1e66ecf10a22be64c7e357d32451841b91cc8be3b5b4  KiwiLean.R404.Dec23ActualTerminalShell
```

### Exact generator files

#### `r404-termshell-topo.txt`

```text
KiwiLean.R404.TriangularTerminalRecords
KiwiLean.R404.Dec23TerminalIntegral
KiwiLean.R404.ReservoirTrials
KiwiLean.R404.TriangularFreshTrialConditioning
KiwiLean.R404.TriangularLowerRepresentative
KiwiLean.R404.TriangularRepresentativeTrials
KiwiLean.R404.TriangularRepresentativeAttachment
KiwiLean.R404.TriangularGridOrient
KiwiLean.R404.TriangularShellAttachmentCount
KiwiLean.R404.TriangularContourNesting
KiwiLean.R404.TriangularArmProbabilityBounds
KiwiLean.R404.TriangularReservoirGainGeometry
KiwiLean.R404.TriangularReservoirGainMoments
KiwiLean.R404.TriangularReservoirHighFreq
KiwiLean.R404.ReservoirCentral
KiwiLean.R404.TriangularReservoirModerate
KiwiLean.R404.TriangularArmCoreBounds
KiwiLean.R404.TriangularArmTranslation
KiwiLean.R404.TriangularSingleEdgeContact
KiwiLean.R404.TriangularSimpleCrossings
KiwiLean.R404.TriangularCycleAvoidVertex
KiwiLean.R404.TriangularSingleContactNesting
KiwiLean.R404.TriangularBiconnectedContours
KiwiLean.R404.TriangularOuterFaceBridge
KiwiLean.R404.TriangularRepresentativeExistence
KiwiLean.R404.TriangularCrosscutGraphWalk
KiwiLean.R404.TriangularCrosscutLowerEdges
KiwiLean.R404.TriangularCrosscutExcursionSide
KiwiLean.R404.TriangularCrosscutContactBracket
KiwiLean.R404.TriangularCrosscutInternalSplice
KiwiLean.R404.TriangularCrosscutSideSplices
KiwiLean.R404.TriangularCrosscutStrictLowerSplice
KiwiLean.R404.TriangularRepresentativeDisjoint
KiwiLean.R404.TriangularClosedCrossingBlocks
KiwiLean.R404.TriangularRepresentativeBK
KiwiLean.R404.TriangularRepresentativeOuterProbability
KiwiLean.R404.TriangularShellAttachmentProbability
KiwiLean.R404.TriangularFisherAttachmentBound
KiwiLean.R404.TriangularTerminalAttachment
KiwiLean.R404.TriangularFisherWidth
KiwiLean.R404.TriangularCentralConditioning
KiwiLean.R404.TriangularCentralCircuitGap
KiwiLean.R404.TriangularPlanarShield
KiwiLean.R404.TriangularCircuitRSWInterface
KiwiLean.R404.TriangularFisherGridPhase
KiwiLean.R404.TriangularTerminalPhase
KiwiLean.R404.TriangularFisherActualEnvelope
KiwiLean.R404.Dec23ActualTerminalShell
```

#### `r404-aggregate.py`

```python
from pathlib import Path
import re,sys
w=Path('formalization');names=[x if '.' in x else 'KiwiLean.R404.'+x for x in sys.argv[2:]];spec=sys.argv[1]
src=[];deps=[];off=[]
for n in names:
 f=w/('/'.join(n.split('.'))+'.lean');t=f.read_text(); ds=re.findall(r'^(?:private |public )?import (\S+).*$',t,re.M)
 for d in ds:
  if d not in deps and d not in names:deps.append(d)
 t=re.sub(r'^(?:(?:private |public )?import [^\n]*\n)+','',t,flags=re.M)
 stack=0;comments=re.sub(r'/-.*?-/',' ',t,flags=re.S)
 for line in comments.splitlines():
  if re.match(r'^\s*(?:(?:noncomputable|public|private|meta)\s+)*(namespace|section)\b',line):stack+=1
  if re.match(r'^\s*end(?:\s|$)',line) and not re.match(r'^\s*end\s*(,|:=)',line):stack-=1
 print(n,stack)
 assert 0<=stack<=2
 src+=['section R404_'+n.split('.')[-1]+'\n'+t.rstrip()+'\n'+'end\n'*stack+'end R404_'+n.split('.')[-1]+'\n']
out=''.join('import '+x+'\n' for x in deps)+'/-! One-process strict source replay. The component source proofs are unchanged. -/\n'
for i,t in enumerate(src):
 off.append(str(out.count('\n')+1)+' '+names[i]);out+=t
f=w/f'KiwiLean/R404/{spec}.lean';f.write_text(out);Path(f'{spec}.lines').write_text('\n'.join(off)+'\n')
print(f,len(out),deps)
```

#### `r404-terminal-stages.py`

```python
import sys,re,subprocess
from pathlib import Path
w=Path('formalization');s=(Path('r404-termshell-topo.txt')).read_text().split(); K='KiwiLean.R404.'; parts=[s[2:12],s[12:22],s[22:33],s[33:43],s[43:]];orig={n:K+'Dec23FirstAggregate' for n in s[:2]}; out=[]
for j,part in enumerate(parts):
 f='Dec23TermStage'+str(j+1);subprocess.run(['python','r404-aggregate.py',f]+part,check=True,stdout=subprocess.DEVNULL); p=w/'KiwiLean/R404'/(f+'.lean');data=p.read_text();seen=set()
 def edit(m):
  old=m[1];new=orig.get(old,old)
  if new in seen:return ''
  seen.add(new);return 'import '+new+'\n'
 data=re.sub(r'^import (\S+)\n',edit,data,flags=re.M);p.write_text(data)
 print(f,len(part),len(data.splitlines()),[(n,x) for n,x in orig.items() if x in seen][-1:]);orig.update({k:K+f for k in part});out.append(f)
```

### Exact aggregate receipts

#### Stage 1 (`8cdf8cf1842e3d411fdb96efd5f4e8c510eeac3ab84b6af4ec65ceeb19b8545f` log)

```text
START=2026-12-23T04:16:59Z
ce27d07dccb1400ff9018f8799dfaae32419408f05bae295e31fe7a26e9243a0  KiwiLean/R404/Dec23TermStage1.lean
'KiwiLean.R404.independent_trial_lower_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.conditional_trial_lower_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.shell_failure_le_of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.conditional_freshTrial_measureReal' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.conditional_freshTrial_lower_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.exists_exteriorTrialRecord_eq_representative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.prepareStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.weighted_representative_trial_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.measurableSet_gridAttachedFrom' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.gridAttachedFrom_iff_of_agrees_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.attachedFrom_of_preparedTrial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.trialCount_le_gridAttachmentCountFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.weighted_representative_attachment_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.measurePreserving_orientConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.originCluster_orientConfig_iff' depends on axioms: [propext, Quot.sound]
'KiwiLean.R404.Triangular.LatticeCycle.orient_mem_inside_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnnularCandidate.orient' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.gridAttachedToOrigin_of_oriented' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.gridAttachmentCountFrom_oriented_le_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.gridActualCount_eq_record_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnnularCandidate.inside_comparable_of_boundary_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.AnnularCandidate.exteriorEnvelope_of_boundary_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.fullPlaneArm_pair_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ncard_latticeLayer_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.lattice_decay_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.mem_wiredCluster_of_fullPlaneArm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.centralMass_le_wiredLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.wiredLoss_prob_ge_openArmCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=21.088 CPU=19.394+1.642
EXIT=0
END=2026-12-23T04:17:20Z
ce27d07dccb1400ff9018f8799dfaae32419408f05bae295e31fe7a26e9243a0  KiwiLean/R404/Dec23TermStage1.lean
b220a07d79aee0aacde890c6d267294860f2a086d9699cf223c9c439ca29031c  .lake/build/lib/lean/KiwiLean/R404/Dec23TermStage1.olean
```

#### Stage 2 (`c5e9f50366fa83029e6e667eb93bfbb094b0297d42fcbaf9c145419778c0840f` log)

```text
START=2026-12-23T04:17:51Z
3ee1bf152306fdc186f90875debe733ec64704daafb2011b8d1c764edf202999  KiwiLean/R404/Dec23TermStage2.lean
'KiwiLean.R404.Triangular.measureReal_half_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.integral_fullPlaneArmCount_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.wiredLoss_prob_ge_moment_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirExploration.conditional_interiorLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirExploration.conditional_wiredMassLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirExploration.uniform_high_frequency_shell_le_bad_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.conditional_pushforward_density_of_real_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.bounded_difference_window_of_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.phaseCouplingCertificate_of_mean_and_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.wiredMassLaw_phaseCoupling_of_resampling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.integral_reservoirCore_armCount_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.integral_reservoirCore_armCount_sq_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.wiredMassLaw_phaseCoupling_of_oneArm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.measurePreserving_shiftConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.fullPlaneArm_measureReal_eq_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.origin_fullPlaneArm_eq_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.LatticeCycle.trace_inter_subset_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.exists_vertices_subset_of_walk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.radius_arm_contains_rectangleCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.LatticeCycle.walk_delete_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnnularCandidate.inside_comparable_of_one_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=13.680 CPU=12.597+1.106
EXIT=0
END=2026-12-23T04:18:04Z
3ee1bf152306fdc186f90875debe733ec64704daafb2011b8d1c764edf202999  KiwiLean/R404/Dec23TermStage2.lean
333c40ec1342c052d41a724d87f53d3b53ad74b9aeb30936cfe3b4bfaf869fe5  .lake/build/lib/lean/KiwiLean/R404/Dec23TermStage2.olean
```

#### Stage 3 (`a91d37bcd747a027e906bb6b13853278147ca70d7f0142ad1b9adb26982c4d38` log)

```text
START=2026-12-23T04:19:17Z
ec6287af8a18e809fe907cb02dd4be4e7f7bbdf882b2a2dd511f606b04bcd8c5  KiwiLean/R404/Dec23TermStage3.lean
'KiwiLean.R404.Triangular.connectedAfterDeletion_union_of_twoContacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.AnnularCandidate.twoContacts_of_not_inside_comparable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.AnnularCandidate.three_le_ncard_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.upperPlane_ssubset_of_lowerCompetitor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.exists_representative_in_same_crossing_cluster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.graphWalkTrace_graphWalk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.of_graphWalk' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.sitePoint_mem_trace_iff_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.edgeImage_subset_lower_of_strictLower_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.graphWalkTrace_subset_lower_of_excursion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.exists_contact_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.SimpleGraphWalk.edgeImage_subset_trace_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.exists_lowerCompetitor_of_internal_excursion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.exists_lowerCompetitor_of_initial_excursion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.exists_lowerCompetitor_of_final_excursion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.exists_lowerCompetitor_of_touch_and_strictLower_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.disjoint_vertices_of_distinct_trace_representatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RectangleCrossing.canonicalCrossing_disjoint_of_representatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=17.894 CPU=16.750+1.149
EXIT=0
END=2026-12-23T04:19:35Z
ec6287af8a18e809fe907cb02dd4be4e7f7bbdf882b2a2dd511f606b04bcd8c5  KiwiLean/R404/Dec23TermStage3.lean
77b68f95a37483f9041e07bdbad28c971d29a9e6157c55df2457112a6e41053b  .lake/build/lib/lean/KiwiLean/R404/Dec23TermStage3.olean
```

#### Stage 4 (`cfd50093db114afe360ec032eb17c23901bc9303419115c69b79c5a2d3de160e` log)

```text
START=2026-12-23T04:20:54Z
74c6feab904aad4045aa44786331bae6909c78da2a104d9445677c7abc3195dc  KiwiLean/R404/Dec23TermStage4.lean
'KiwiLean.R404.Triangular.openHorizontalCrossing_disjoint_closedVerticalCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.measureReal_openHorizontalCrossing_le_one_sub_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.representative_large_subset_disjointCrossings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.total_representative_mass_eq_tails' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.total_representative_mass_le_inv_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.exists_read_of_representativeExteriorBad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.measureReal_innerArm_inter_representativeExteriorBad_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.measureReal_representativeExteriorBad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.shellAttachmentBad_subset_oriented_arm_and_outerBad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.measureReal_shellAttachmentBad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.measureReal_shellAttachmentBad_le_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.measureReal_grid_badEvent_le_FISHER4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.gridActualCount_eq_terminal_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.measureReal_terminal_grid_badEvent_le_FISHER4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.fisherWidth_ge_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.fisherWidth_moderate_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.enough_columns_of_large_frequencyScale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.coreShield_downward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.exists_resampling_of_coreShield_coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.exists_resampling_of_coreShield' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.wiredMassLaw_phaseCoupling_of_originArm_and_shield' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.closedAnnularCircuit_subset_coreShield' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.wiredMassLaw_phaseCoupling_of_originArm_and_closedAnnularCircuit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=10.598 CPU=9.663+0.918
EXIT=0
END=2026-12-23T04:21:05Z
74c6feab904aad4045aa44786331bae6909c78da2a104d9445677c7abc3195dc  KiwiLean/R404/Dec23TermStage4.lean
37b6efe4b0004c031a64c82221a70286eb5082f08f1a1dc962d3b5f6d1638ece  .lake/build/lib/lean/KiwiLean/R404/Dec23TermStage4.olean
```

#### Stage 5 (`213028bde8357bcfa47695461360d16e7791a8ec808469e42e306134fe0da90f` log)

```text
START=2026-12-23T04:22:23Z
e4e9f7e50a90144acb454dfffddd63e95a40cb8f98add76eb85afa36496dcbc1  KiwiLean/R404/Dec23TermStage5.lean
'KiwiLean.R404.Triangular.ReservoirGeometry.closedAnnularCircuit_measureReal_eq_siteLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirGeometry.wiredMassLaw_phaseCoupling_from_RSW_and_originArm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.conditional_gridModerate_phaseCoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.exists_fisher_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.exists_uniform_grid_phase_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.exists_uniform_grid_wired_phase_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.innerArm_mass_le_of_originArm' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.exists_actual_triangular_shellFourier_FISHER3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.exists_actual_terminal_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.exists_actual_terminal_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
WALL=10.096 CPU=9.136+0.913
EXIT=0
END=2026-12-23T04:22:33Z
e4e9f7e50a90144acb454dfffddd63e95a40cb8f98add76eb85afa36496dcbc1  KiwiLean/R404/Dec23TermStage5.lean
97f878079fce2b34d97091f208b758caf13ec3e95eeb03dcdea3409e7a14ec06  .lake/build/lib/lean/KiwiLean/R404/Dec23TermStage5.olean
```

### Native endpoint source for direct inspection

```lean
import KiwiLean.R404.Dec23TerminalIntegral
import KiwiLean.R404.TriangularTerminalAttachment
import KiwiLean.R404.TriangularTerminalPhase
import KiwiLean.R404.TriangularFisherActualEnvelope
/-! The last dyadic spatial shell, on the actual triangular Bernoulli law.
No diameter cutoff on the exterior and no Fourier, phase, attachment, or local
limit hypothesis. The same ordinary finite-scale crossing/arm estimates used
for bounded shells suffice for this genuinely infinite-exterior branch. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem finiteTerminal_mass_le_of_originArm {s : ℕ} {p : Set.Icc (0 : ℝ) 1}
    {K : ℝ} (h : (siteLaw p).real {ω | ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω} ≤
      K * ((4*s : ℕ) : ℝ)^(-armExponent)) :
    (siteLaw p).real (finiteShell (terminalShell clusterRadius ((4*s : ℕ) : ℝ)) clusterVolume) ≤
      K * ((4*s : ℕ) : ℝ)^(-armExponent) := by
  refine (measureReal_mono ?_).trans h
  rintro ω ⟨hω,_⟩
  simpa only [mem_ofPred_eq,ENNReal.ofReal_natCast] using hω.1

theorem exists_actual_terminal_fourier {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ShellFourierEnvelope (lastShellMass p ((4*s : ℕ) : ℝ))
        (E * ((4*s : ℕ) : ℝ)^(-armExponent)) γ ((4*s : ℕ) : ℝ) volumeExponent := by
  obtain ⟨α,hα,hαπ,hαhi,hαlo⟩ := exists_fisher_alpha hK hk
  obtain ⟨κ,hκ,hPhase⟩ := exists_uniform_grid_wired_phase_gap hK hk hShield hε hα ht₀ hαπ hαhi hαlo
  let T := fisherWidthCeiling α t₀
  let s₀ := 1920*T
  let η := (c₁*c₂*c₃/2)/s₀
  let c := (attachmentRate*(c₁*c₂*c₃))/s₀
  let A := K*(20 : ℝ)^armExponent
  let Cbad := 4*A*c₀⁻¹
  let γ := reservoirRate κ η c
  let E := reservoirPrefactor κ η c s₀ K Cbad
  have hT : 0 < T := fisherWidthCeiling_pos hα t₀
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : 0 < c := by have h := attachmentRate_pos; dsimp [c]; positivity
  have hCbad : 0 ≤ Cbad := by unfold Cbad A; positivity
  refine ⟨E,reservoirPrefactor_nonneg hK hCbad,γ,reservoirRate_pos hκ hη hc,?_⟩
  intro s hs hSides p hp hp' H θ hθI
  let R : ℕ := 4*s
  let r : ℝ := R
  let u := fisherFrequencyUnit θ
  let L := r*u
  have hR : 0 < R := by dsimp [R]; omega
  have hr : 0 < r := by change (0 : ℝ) < (R : ℝ); exact_mod_cast hR
  have hL : 0 ≤ L := mul_nonneg hr.le (fisherFrequencyUnit_nonneg θ)
  have hπ : |θ| ≤ π := abs_le.mpr hθI
  have hMass := finiteTerminal_mass_le_of_originArm (H.arm_upper R hR le_rfl)
  have hExp : -(γ*r) * |θ|^(1/volumeExponent) = -(γ*L) := by
    unfold L u fisherFrequencyUnit
    ring
  change _ ≤ (E * r^(-armExponent)) * Real.exp (-(γ*r) * |θ|^(1/volumeExponent))
  rw [hExp]
  have hSmallBound : ‖shellCharacteristic (lastShellMass p r) θ‖ ≤ K * r^(-armExponent) :=
    (norm_measuredShellCharacteristic_le_mass (terminalShell_measurable measurable_clusterRadius r)
      measurable_clusterVolume θ).trans hMass
  by_cases hBig : s₀ < L
  · have hNonzero : θ ≠ 0 := by
      intro h
      have hzero : u = 0 := by rw [show u = |θ|^(1/volumeExponent) from rfl,h,abs_zero,
        Real.zero_rpow (by positivity [volumeExponent_pos] : (1 / volumeExponent) ≠ 0)]
      have : L = 0 := by simp [L,hzero]
      linarith
    let t := fisherWidth α t₀ θ
    have ht₀' : t₀ ≤ t := fisherWidth_ge_base hNonzero hα (by omega)
    have ht : 20 ≤ t := ht₀.trans ht₀'
    have htPos : 0 < t := by omega
    let _ : Fact (0 < t) := ⟨htPos⟩
    have hlarge : 480*t ≤ s := enough_columns_of_large_frequencyScale hNonzero hα hπ
      (by simpa only [L,u,r,R,Nat.cast_mul,Nat.cast_ofNat,s₀,T] using hBig)
    let cols := spacedStripColumns htPos hlarge
    let henv (b : GridBox R t) : AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t :=
      AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary hFace
    let X := gridExploration hR henv
    let P := X.terminalPartition hR p
    have hPhase' := hPhase hNonzero hπ hR p hp hp' (H.shield t ht₀' hlarge)
      (fun z hz hzt => H.arm_upper z hz (by omega))
      (H.arm_lower (3*t) (by omega) (by omega))
    have hBound:=X.terminal_characteristic_le_wired hR p θ (η*L) hκ.le hPhase'
    have hArm : (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) ≤
        A * (4*(s : ℝ))^(-armExponent) := by
      simpa only [A,Nat.cast_mul,Nat.cast_ofNat] using innerArm_mass_le_of_originArm ht hlarge hK H.arm_upper
    have hBad₀ := measureReal_terminal_grid_badEvent_le_FISHER4 hs ht hlarge cols hSides p H.bk hc₀ hc₀₁
      H.blocker h₁.le h₂.le h₃.le hArm henv (H.strip t htPos ht₀' hlarge)
    have hWide : L/s₀ ≤ attachmentScale s t := by
      have hWidth := fisherWidth_mul_unit_le_ceiling (t₀ := t₀) hNonzero hα hπ
      have ht' : 0 < (t : ℝ) := by exact_mod_cast htPos
      have hT' : 0 < 1920*(t : ℝ) := by positivity
      unfold attachmentScale
      rw [le_div_iff₀ hT']
      have hLeft : L / s₀ * (1920*(t : ℝ)) = r * ((t : ℝ)*u) / T := by
        unfold L s₀
        field_simp
      rw [hLeft,div_le_iff₀ hT]
      have hW : (t : ℝ)*u ≤ T := hWidth
      have h := mul_le_mul_of_nonneg_left hW hr.le
      simpa only [r,R,Nat.cast_mul,Nat.cast_ofNat] using h
    have hCut : η*L ≤ (c₁*c₂*c₃/2)*attachmentScale s t := by
      have he : η*L = (c₁*c₂*c₃/2)*(L/s₀) := by unfold η; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hWide (by positivity)
    have hRate : c*L ≤ attachmentRate*(c₁*c₂*c₃)*attachmentScale s t := by
      have he : c*L = (attachmentRate*(c₁*c₂*c₃))*(L/s₀) := by unfold c; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hWide (mul_nonneg attachmentRate_pos.le (by positivity))
    have hBad : (siteLaw p).real (P.badEvent (η*L)) ≤ Cbad * r^(-armExponent) * Real.exp (-(γ*L)) := by
      refine ((measureReal_mono ?_).trans hBad₀).trans ?_
      · intro ω hw
        obtain ⟨i,hi⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨⟨i.val,i.property.trans_le hCut⟩,hi⟩
      · have heR : 4*(s : ℝ) = r := by simp [r,R]
        rw [heR]
        change Cbad * r^(-armExponent) * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*attachmentScale s t)) ≤ _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        exact neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_left c (κ*η)) hL).trans hRate)
    have hGood : (siteLaw p).real (finiteShell (terminalShell clusterRadius r) clusterVolume) *
          Real.exp (-(κ*(η*L))) ≤ K * r^(-armExponent) * Real.exp (-(γ*L)) := by
      apply mul_le_mul hMass _ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      rw [← mul_assoc]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right c (κ*η)) hL)
    refine hBound.trans ((add_le_add hBad hGood).trans ?_)
    calc
      _ = ((K+Cbad)*r^(-armExponent))*Real.exp (-(γ*L)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hSmall : L ≤ s₀ := le_of_not_gt hBig
    refine hSmallBound.trans ?_
    have hγ : 0 < γ := reservoirRate_pos hκ hη hc
    have hFactor : Real.exp (γ*L) * Real.exp (-(γ*L)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = ((K * Real.exp (γ*L))*r^(-armExponent))*Real.exp (-(γ*L)) := by
        calc
          _ = (K * r^(-armExponent)) * (Real.exp (γ*L) * Real.exp (-(γ*L))) := by rw [hFactor,mul_one]
          _ = _ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply le_trans _ (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSmall hγ.le)) hK

/-- The literal untruncated finite-volume law on the last shell has the required
unit-lattice factor for every difference order, independent of the exterior mass. -/
theorem exists_actual_terminal_local_bound {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) (j:ℕ) :
    ∃ B ≥ 0, ∀ {s:ℕ}, 0<s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0:ℝ) 1, ε ≤ (p:ℝ) → ε ≤ 1-(p:ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ n:ℕ, let r:ℝ:=(4*s:ℕ); |diff j (lastShellMass p r) n| ≤ B*r^(-(armExponent+volumeExponent*(1+(j:ℝ)))) := by
  obtain ⟨E,hE,γ,hγ,env⟩:=exists_actual_terminal_fourier ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  let B:=fourierConstant volumeExponent γ j*E
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro s hs sides p plo phi H n r
  have hr:0<r:=by change (0:ℝ)<((4*s:ℕ):ℝ); exact_mod_cast (show 0<4*s by omega)
  have he:=env hs sides p plo phi H
  have ht:=terminalShell_measurable measurable_clusterRadius r
  have sum:Summable (fun l=>|lastShellMass p r l|):=by
    have nonneg (i:ℕ):0≤lastShellMass p r i:=measuredShellMass_nonneg _ _ _ _
    simpa only [abs_of_nonneg (nonneg _)] using (show Summable (lastShellMass p r) from measuredShellMass_summable ht measurable_clusterVolume)
  have b:=diff_le_of_shellFourier sum (mul_nonneg hE (by positivity)) hγ hr volumeExponent_pos he j n
  have powid: -armExponent-volumeExponent*((j+1:ℕ):ℝ)= -(armExponent+volumeExponent*(1+(j:ℝ))):=by push_cast; ring
  rw [←mul_assoc,mul_div_assoc,←Real.rpow_natCast (r^volumeExponent),←Real.rpow_mul hr.le,←Real.rpow_sub hr,powid] at b
  exact b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms exists_actual_terminal_fourier
#print axioms exists_actual_terminal_local_bound
end KiwiLean.R404.Triangular
```

## Separate forward work: critical sharp-amplitude branch

**Source-only at this checkpoint**. These five files are *not* covered by the strict terminal-shell receipts. A geometric construction proves actual lower tails even for supercritical p by independent trapping under a closed annulus. At criticality the complete proposed corollary gives n^(-5/91) two-sided cumulative estimates and n^(187/91)N_n(1/2) bounded away from 0 infinitely often. This is not a limit assertion.

### `KiwiLean/R404/Dec23CoreToClusterTail.lean`, SHA256 `c44f5a20ca8ce5e07a14025dfbde5b304b3faa783d93f4a6657fbb533b9e0ac8`

```lean
import KiwiLean.R404.TriangularArmCoreBounds
import KiwiLean.R404.TriangularAnnularTrialsHarris

/-! A nontrivial piece of the literal Stauffer critical amplitude: a large
finite cluster at the origin with probability of the one-arm order. The
first and second moments of the translated core arm count, monotone
gluing, finite-range independence and actual separation give the result.
The black outer circuit is kept outside the observation region. Therefore
the cluster is finite even when p is above its critical value. -/
noncomputable section
open Set MeasureTheory Function
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular

/-- Literal black surrounding circuit, not a bound on the chance that the
origin cluster is finite. -/
def coreOuterSeal (t:ℕ) : Set Config :=
  {ω|∃ C:AnnularCandidate 0 t,∀z∈C.boundary,ω z=false}

private theorem seal_reads (t:ℕ) : ReadsColors (circuitTestBand 0 t) (coreOuterSeal t) := by
  intro ω ν he
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun z hz=>(he (show z∈circuitTestBand 0 t from ⟨C.boundary_lower hz,C.boundary_subset_box hz⟩)).symm.trans (h z hz)⟩
  · rintro ⟨C,h⟩
    exact ⟨C,fun z hz=>(he (show z∈circuitTestBand 0 t from ⟨C.boundary_lower hz,C.boundary_subset_box hz⟩)).trans (h z hz)⟩

private theorem prefix_to_boundary {t:ℕ} (C:AnnularCandidate 0 t) {V:Set Site} {x y:Site}
    (inside:x∈C.inside) (outside:y∉C.inside) (walk:Walk V x y) :
    ∃z∈C.boundary,Walk V x z := by
  rcases walk.stay_or_first_exit inside with stay|⟨a,b,wa,hab,hb,bo⟩
  · exact (outside stay.target_mem.2).elim
  · exact ⟨b,C.val.adjacent_leave_inside wa.target_mem.2 hab bo,(wa.mono inter_subset_left).tail hab hb⟩

/-- The seal alone traps every open path out of 0; this is a pointwise fact. -/
theorem finite_cluster_of_coreOuterSeal {t:ℕ} {ω:Config} (h:ω∈coreOuterSeal t) :
    clusterVolume ω≠⊤ := by
  obtain ⟨C,black⟩:=h
  apply Set.encard_ne_top_iff.mpr (s:=originCluster ω)
  apply C.finite_inside.subset
  intro x hx
  by_contra outside
  obtain ⟨z,hz,wz⟩:=prefix_to_boundary C (C.val.center_mem_inside C.property.1.1) outside (mem_originCluster_iff_walk.mp hx)
  have impossible:ω z=true:=wz.target_mem
  simp [black z hz] at impossible

/-- On the red ring and one red source arm, every vertex counted by the
actual translated arm count belongs to the actual origin cluster. -/
theorem coreArmCount_le_originVolume {t:ℕ} (ht:20≤t) {ω:Config}
    (origin:ω∈fullPlaneArm 0 (3*t)) (ringOpen:ω∈openSurroundingCircuit 0 t) :
    (fullPlaneArmCount (reservoirCore 0 t) (3*t) ω:ℕ∞)≤clusterVolume ω := by
  obtain ⟨C,red⟩:=ringOpen
  obtain ⟨v,hv,wv⟩:=origin
  have far:v∉C.inside:=by intro h;have h':latticeDist 0 v≤t:=C.inside_subset_box h;omega
  obtain ⟨a,ha,wa⟩:=prefix_to_boundary C (C.val.center_mem_inside C.property.1.1) far wv
  let A:=(reservoirCore 0 t).filter fun z=>ω∈fullPlaneArm z (3*t)
  have sub:(A:Set Site)⊆originCluster ω:=by
    intro x hx
    obtain ⟨xc,y,hy,wy⟩:=Finset.mem_filter.mp (show x∈A from hx)
    have xc':latticeDist 0 x≤t/20:=mem_reservoirCore.mp xc
    have xin:x∈C.inside:=C.inner_box_inside ht (show latticeDist 0 x≤t/4 by omega)
    have fout:y∉C.inside:=by
      intro h
      have yc:latticeDist 0 y≤t:=C.inside_subset_box h
      have tri:=latticeDist_triangle x 0 y
      rw [latticeDist_comm x 0] at tri
      omega
    obtain ⟨b,hb,wb⟩:=prefix_to_boundary C xin fout wy
    exact mem_originCluster_iff_walk.mpr ((wa.trans ((C.val.walk_vertices ha hb).mono red)).trans wb.symm)
  change (A.card:ℕ∞)≤(originCluster ω).encard
  rw [←Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard sub

private theorem arm_reads_here (x:Site) (r:ℕ) : ReadsColors (boxAround x r) (fullPlaneArm x r) := by
  rw [fullPlaneArm_eq_preimage_box]
  intro ω ν eq
  have same:(fun q:boxAround x r=>ω q.val)=(fun q:boxAround x r=>ν q.val):=funext fun q=>eq q.property
  change (fun q:boxAround x r=>ω q.val)∈localBoxArm x r ↔ (fun q:boxAround x r=>ν q.val)∈localBoxArm x r
  rw [same]

private theorem arm_is_increasing (x:Site) (r:ℕ) : IncreasingColors (fullPlaneArm x r) := by
  rintro ω ν ⟨y,hy,wy⟩ h
  exact ⟨y,hy,wy.mono (fun z hz=>h z hz)⟩

private theorem coreCount_reads (t:ℕ) (u:ℝ) : ReadsColors (boxAround 0 (4*t))
    {ω|u≤(fullPlaneArmCount (reservoirCore 0 t) (3*t) ω:ℝ)} := by
  intro ω ν same
  suffices (reservoirCore 0 t).filter (fun x=>ω∈fullPlaneArm x (3*t)) = (reservoirCore 0 t).filter (fun x=>ν∈fullPlaneArm x (3*t)) by
    change u≤((Finset.card _):ℝ) ↔ u≤((Finset.card _):ℝ)
    rw [this]
  apply Finset.filter_congr
  intro x hx
  apply arm_reads_here x (3*t)
  intro z hz
  have xc:latticeDist 0 x≤t/20:=mem_reservoirCore.mp hx
  have xz:latticeDist x z≤3*t:=hz
  have tri:=latticeDist_triangle 0 x z
  exact same (show latticeDist 0 z≤4*t by omega)

private theorem coreCount_increasing (t:ℕ) (u:ℝ) : IncreasingColors
    {ω|u≤(fullPlaneArmCount (reservoirCore 0 t) (3*t) ω:ℝ)} := by
  intro ω ν h inc
  apply h.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨a,b⟩:=Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨a,arm_is_increasing _ _ b inc⟩

private theorem same_inter {S:Set Site} {E F:Set Config} (e:ReadsColors S E) (f:ReadsColors S F) :
    ReadsColors S (E∩F) := fun _ _ h=>and_congr (e h) (f h)

private theorem ring_product (p:Icc (0:ℝ) 1) {S T:Set Site} (s:S.Finite) (t:T.Finite)
    (dis:Disjoint S T) {E F:Set Config} (e:ReadsColors S E) (f:ReadsColors T F) :
    (siteLaw p).real (E∩F)=(siteLaw p).real E*(siteLaw p).real F := by
  let U:Bool→Set Site:=fun i=>if i then T else S
  let V:Bool→Set Config:=fun i=>if i then F else E
  have fin(i:Bool):(U i).Finite:=by cases i;exacts [s,t]
  have read(i:Bool):ReadsColors (U i) (V i):=by cases i;exacts [e,f]
  have d:Pairwise (Disjoint on U):=by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact dis
    · exact dis.symm
    · exact (h rfl).elim
  have h:=siteLaw_iInter_eq_prod_of_disjoint_support p U d fin V read
  have eq:(⋂i,V i)=E∩F:=by ext ω;simp [V,Bool.forall_bool]
  rw [eq] at h
  simpa [V,mul_comm] using h

/-- Finite-volume lower bound for either sign of p-1/2. Neither a volume
estimate, a two-point estimate, an infinite-cluster null event, nor any
conditioning on the volume is an input. -/
theorem finite_tail_at_core_scale (p:Icc (0:ℝ) 1) {t n:ℕ} (ht:20≤t) {K k q:ℝ}
    (K0:0≤K) (kp:0<k) (q0:0≤q)
    (upper:∀ x L,0<L→L≤3*t→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    (lower:∀ x,k*((3*t:ℕ):ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm x (3*t)))
    (red:q≤(siteLaw p).real (openSurroundingCircuit 0 t))
    (black:q≤(siteLaw p).real (coreOuterSeal (10*t)))
    (size:(n:ℝ)≤(coreFirstConstant k/2)*(t:ℝ)^volumeExponent) :
    k*((3*t:ℕ):ℝ)^(-armExponent)*q*((coreFirstConstant k)^2/(4*coreSecondConstant K))*q ≤
    (siteLaw p).real {ω|(n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≠⊤} := by
  let U:=boxAround 0 (4*t)
  let A:=fullPlaneArm 0 (3*t)
  let B:=openSurroundingCircuit 0 t
  let u:=(coreFirstConstant k/2)*(t:ℝ)^volumeExponent
  let D:Set Config:={ω|u≤(fullPlaneArmCount (reservoirCore 0 t) (3*t) ω:ℝ)}
  have tp:0<t:=by omega
  have fu:=finite_boxAround 0 (4*t)
  have ra:ReadsColors U A:=(arm_reads_here 0 (3*t)).mono (fun z hz=>by
    have h:latticeDist 0 z≤3*t:=hz;change latticeDist 0 z≤4*t;omega)
  have rb:ReadsColors U B:=(readsColors_openSurroundingCircuit 0 t).mono (by
    intro z hz;have h:latticeDist 0 z≤t:=hz.2;change latticeDist 0 z≤4*t;omega)
  have rd:ReadsColors U D:=coreCount_reads t u
  have dlow:=(fullPlaneArmCount_lower_of_moments p (reservoirCore 0 t) (3*t)
    (coreFirstConstant_pos kp) (coreSecondConstant_pos K) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr tp) _)
    (integral_reservoirCore_armCount_lower p 0 tp kp.le (fun x _=>lower x))
    (integral_reservoirCore_armCount_sq_upper p 0 tp K0 upper))
  have ab:=siteLaw_finite_harris p fu fu ra rb (arm_is_increasing 0 _) (openSurroundingCircuit_increasing 0 t)
  have abd:=siteLaw_finite_harris p fu fu (same_inter ra rb) rd
    ((arm_is_increasing 0 _).inter (openSurroundingCircuit_increasing 0 t)) (coreCount_increasing t u)
  have dis:Disjoint U (circuitTestBand 0 (10*t)):=by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h₁:latticeDist 0 z≤4*t:=hz
    have h₂:(10*t)/2≤latticeDist 0 z:=hz'.1
    omega
  have E:=ring_product p fu (finite_circuitTestBand 0 _) dis (same_inter (same_inter ra rb) rd) (seal_reads (10*t))
  have cost0:0≤(coreFirstConstant k)^2/(4*coreSecondConstant K):=div_nonneg (sq_nonneg _) (by have:=coreSecondConstant_pos K;positivity)
  have prod:=mul_le_mul ((mul_le_mul ((mul_le_mul (lower 0) red q0 measureReal_nonneg).trans ab)
    dlow cost0 measureReal_nonneg).trans abd) black q0 measureReal_nonneg
  exact (prod.trans_eq E.symm).trans (measureReal_mono (fun ω hw=>by
    have small:n≤fullPlaneArmCount (reservoirCore 0 t) (3*t) ω:=by exact_mod_cast (size.trans hw.1.2)
    exact ⟨(show (n:ℕ∞)≤(fullPlaneArmCount (reservoirCore 0 t) (3*t) ω:ℕ∞) by exact_mod_cast small).trans
      (coreArmCount_le_originVolume ht hw.1.1.1 hw.1.1.2),finite_cluster_of_coreOuterSeal hw.2⟩) (measure_ne_top _ _))

#print axioms coreArmCount_le_originVolume
#print axioms finite_cluster_of_coreOuterSeal
#print axioms finite_tail_at_core_scale

end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23TailScaleLower.lean`, SHA256 `f488cd039b7c632b125d6f709a380a2c1f111e71c43aaf03563bc3274732a6c0`

```lean
import KiwiLean.R404.TriangularShell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Remove integer mesoscopic radii in a lower bound. Keeping the ceiling
and twenty-site offset gives the claimed power at *every* positive size. -/
noncomputable section
open Real
namespace KiwiLean.R404.Triangular

theorem lower_all_cardinalities {f:ℕ→ℝ} {a b:ℝ} (ap:0<a) (bp:0<b)
    (H:∀ t n:ℕ,20≤t→(n:ℝ)≤b*(t:ℝ)^volumeExponent→a*(t:ℝ)^(-armExponent)≤f n) :
    ∃ c:ℝ,0<c ∧ ∀n:ℕ,0<n→c*(n:ℝ)^(-(5/91:ℝ))≤f n := by
  let d:=volumeExponent
  let g:=armExponent
  let T:=(1/b)^(1/d)
  have dp:0<d:=by norm_num [d,volumeExponent]
  have gp:0<g:=by norm_num [g,armExponent]
  have Tp:0<T:=Real.rpow_pos_of_pos (one_div_pos.mpr bp) _
  have Td:T^d=1/b:=by
    dsimp only [T]
    rw [←Real.rpow_mul (one_div_pos.mpr bp).le,one_div_mul_cancel dp.ne',Real.rpow_one]
  refine ⟨a*(21+T)^(-g),by positivity,?_⟩
  intro n hn
  have np:0<(n:ℝ):=Nat.cast_pos.mpr hn
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  let x:=(n:ℝ)^(1/d)
  have x1:1≤x:=Real.one_le_rpow n1 (one_div_pos.mpr dp).le
  have xp:0<x:=Real.rpow_pos_of_pos np _
  have xd:x^d=n:=by
    dsimp only [x]
    rw [←Real.rpow_mul np.le,one_div_mul_cancel dp.ne',Real.rpow_one]
  let t:ℕ:=20+⌈T*x⌉₊
  have tr:(t:ℝ)=20+(⌈T*x⌉₊:ℝ):=by norm_cast
  have ht:20≤t:=by dsimp only [t];omega
  have tp:0<(t:ℝ):=Nat.cast_pos.mpr (by omega)
  have tl:T*x≤(t:ℝ):=by rw [tr];linarith only [Nat.le_ceil (T*x)]
  have tu:(t:ℝ)≤(21+T)*x:=by
    rw [tr]
    have hceil:=Nat.ceil_lt_add_one (mul_pos Tp xp).le
    nlinarith only [hceil,x1]
  have nt:(n:ℝ)≤b*(t:ℝ)^d:=by
    have hh:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos Tp xp).le tl dp.le) bp.le
    rw [Real.mul_rpow Tp.le xp.le,Td,xd,←mul_assoc,mul_one_div_cancel bp.ne',one_mul] at hh
    exact hh
  have lower:=H t n ht nt
  have coeff:(1/d)*(-g)= -(5/91:ℝ):=by norm_num [d,g,volumeExponent,armExponent]
  have xx:x^(-g)=(n:ℝ)^(-(5/91:ℝ)):=by dsimp only [x];rw [←Real.rpow_mul np.le,coeff]
  have h:=Real.rpow_le_rpow_of_nonpos tp tu (neg_nonpos.mpr gp.le)
  rw [Real.mul_rpow (by positivity : 0≤21+T) xp.le,xx] at h
  exact ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h ap.le)).trans lower

#print axioms lower_all_cardinalities
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23TailScaleUpper.lean`, SHA256 `72be09a211d784fff2c0604ac16d317a3e6f4c262b67d56a694eaa54a4827ed0`

```lean
import KiwiLean.R404.TriangularClippedTail
import Mathlib.Algebra.Order.Floor.Semifield
/-! An upper bound for the true finite-cluster tail from only ordinary
one-arm upper bounds up to the physical length n^(48/91). Neither a
correlation length nor subcritical or supercritical exponential decay is
needed at that size. The proof uses the first volume moment, not a local
limit or a bound on the mass function. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace KiwiLean.R404.Triangular

theorem finite_tail_upper_at_cardinality (p:Icc (0:ℝ) 1) {B:ℝ} (B0:0≤B)
    {n:ℕ} (hn:0<n)
    (arms:∀L:ℕ,0<L→(L:ℝ)≤(n:ℝ)^(1/volumeExponent)→
      (siteLaw p).real {ω|(L:ℝ≥0∞)≤clusterRadius ω}≤B*(L:ℝ)^(-armExponent)) :
    (siteLaw p).real {ω|(n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≠⊤}≤
      (B*(2:ℝ)^armExponent+latticeVolumeMomentConstant B)*(n:ℝ)^(-(5/91:ℝ)) := by
  let d:=volumeExponent
  let x:=(n:ℝ)^(1/d)
  have dp:0<d:=by norm_num [d,volumeExponent]
  have np:0<(n:ℝ):=Nat.cast_pos.mpr hn
  have n1:(1:ℝ)≤n:=by exact_mod_cast hn
  have x1:1≤x:=Real.one_le_rpow n1 (one_div_pos.mpr dp).le
  have xp:0<x:=Real.rpow_pos_of_pos np _
  have xd:x^d=n:=by dsimp only [x];rw [←Real.rpow_mul np.le,one_div_mul_cancel dp.ne',Real.rpow_one]
  let L:=⌊x⌋₊
  have Lx:(L:ℝ)≤x:=Nat.floor_le xp.le
  have L1:1≤L:=(Nat.le_floor_iff xp.le).mpr (by simpa using x1)
  have xL:x/2≤(L:ℝ):=(Nat.div_two_lt_floor x1).le
  have rad:(siteLaw p).real (terminalShell clusterRadius x)≤B*(2:ℝ)^armExponent*x^(-armExponent):=by
    have si:terminalShell clusterRadius x⊆{ω|(L:ℝ≥0∞)≤clusterRadius ω}:=by
      intro ω hw
      have z:ENNReal.ofReal (L:ℝ)≤ENNReal.ofReal x:=ENNReal.ofReal_le_ofReal Lx
      simpa only [ENNReal.ofReal_natCast] using z.trans hw.1
    have h:=(measureReal_mono si (measure_ne_top _ _)).trans (arms L L1 Lx)
    have power:=Real.rpow_le_rpow_of_nonpos (half_pos xp) xL (by norm_num [armExponent]:-armExponent≤0)
    refine h.trans ((mul_le_mul_of_nonneg_left power B0).trans_eq ?_)
    rw [Real.div_rpow xp.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
    ring
  have mom:=integral_truncatedVolume_pow_le_Volume2_raw x1 (le_refl (1:ℝ)) (by decide : 0<1) p B0 (by
    intro L hL hx;apply arms L hL;dsimp only [d,x] at *;linarith)
  simp only [one_mul,Real.one_rpow,mul_one,pow_one,Nat.factorial_one,Nat.cast_one] at mom
  have eq:x^(-armExponent)=(n:ℝ)^(-(5/91:ℝ)):=by
    dsimp only [x]
    rw [←Real.rpow_mul np.le]
    congr 1;norm_num [d,volumeExponent,armExponent]
  have inv:x^(d-armExponent)/(n:ℝ)=x^(-armExponent):=by
    rw [←xd,sub_eq_add_neg,Real.rpow_add xp]
    field_simp
  have moment:(∫ω,truncatedVolume x ω ∂siteLaw p)/(n:ℝ) ≤ latticeVolumeMomentConstant B*x^(-armExponent):=by
    refine (div_le_div_of_nonneg_right mom np.le).trans_eq ?_
    rw [mul_div_assoc];exact congrArg _ inv
  have bound:=finiteVolume_tail_le_radius_and_moment p xp.le hn 1
  simp only [pow_one] at bound
  exact bound.trans ((add_le_add rad moment).trans_eq (by rw [←add_mul,eq]))

#print axioms finite_tail_upper_at_cardinality
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23CriticalTailAmplitude.lean`, SHA256 `7210ba030cd57295811239dfc6572fc467e20dc77f3892a657db4ad48f767b59`

```lean
import KiwiLean.R404.Dec23CoreToClusterTail
import KiwiLean.R404.Dec23TailScaleLower
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularCriticalNormalization
import KiwiLean.R398.StripRSWUnconditional

/-! The native critical disk one-arm law suffices for a strictly positive
lower amplitude in the true cumulative law. No GPS limit, no four-arm
input and no critical cluster-volume asymptotic are used. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

private theorem seal_at_half (t:ℕ) : (siteLaw critical).real (coreOuterSeal t)=
    (siteLaw critical).real (openSurroundingCircuit 0 t) := by
  have eq:coreOuterSeal t=KiwiLean.R398.flipColors ⁻¹' openSurroundingCircuit 0 t:=by
    ext ω
    constructor
    · rintro ⟨C,h⟩
      exact ⟨C,fun x hx=>by change (!ω x)=true;rw [h x hx];rfl⟩
    · rintro ⟨C,h⟩
      exact ⟨C,fun x hx=>by have e:(!ω x)=true:=h hx;simpa using e⟩
  rw [eq,←map_measureReal_apply KiwiLean.R398.measurable_flipColors (measurableSet_openSurroundingCircuit 0 t)]
  exact congrArg (fun μ:Measure Config=>μ.real (openSurroundingCircuit 0 t)) KiwiLean.R398.criticalLaw_map_flip

theorem critical_tail_lower_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) :
    ∃ b:ℝ,0<b ∧ ∀n:ℕ,0<n→b*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n := by
  obtain ⟨K,k,Kp,kp,A⟩:=critical_box_arms_from_disk_limit hc lim
  obtain ⟨_,strip⟩:=critical_stripRSW
  obtain ⟨q,hq⟩:=strip.annularSearch
  have Qp:=hq.pos
  have red(t:ℕ)(ht:20≤t):q≤(siteLaw critical).real (openSurroundingCircuit 0 t):=hq.lower t ht
  have arm(x:Site)(L:ℕ)(hL:0<L):k*(L:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x L) ∧
      (siteLaw critical).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent):=by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius hL]
    exact A L hL
  let s:=(coreFirstConstant k)^2/(4*coreSecondConstant K)
  have sp:0<s:=div_pos (sq_pos_of_pos (coreFirstConstant_pos kp)) (mul_pos (by norm_num) (coreSecondConstant_pos K))
  apply lower_all_cardinalities (a:=k*(3:ℝ)^(-armExponent)*q*s*q) (b:=coreFirstConstant k/2)
    (by positivity) (half_pos (coreFirstConstant_pos kp))
  intro t n ht size
  have h:=finite_tail_at_core_scale critical ht Kp.le kp Qp.le (fun x L hL _=>(arm x L hL).2)
    (fun x=>(arm x (3*t) (by omega)).1) (red t ht) (by rw [seal_at_half];exact red (10*t) (by omega)) size
  change _≤(siteLaw critical).real _ at h ⊢
  refine le_trans (le_of_eq ?_) h
  push_cast
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (Nat.cast_nonneg _)]
  dsimp only [s];ring

/-- The normalized literal fixed-size mass cannot decay to zero: a sharp
positive amplitude occurs infinitely often. This is not a claim that the
limit exists. -/
theorem critical_size_positive_frequently_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) :
    ∃ δ:ℝ,0<δ ∧ ∃ᶠ n:ℕ in atTop,δ≤(n:ℝ)^(1+5/91:ℝ)*fullVolumeMass critical n := by
  obtain ⟨b,bp,hl⟩:=critical_tail_lower_from_disk hc lim
  by_contra! h
  have z:Tendsto (fun n:ℕ=>(n:ℝ)^(1+5/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 0):=by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Filter.Eventually.of_forall fun n=>ha.trans_le (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg)
    · intro d hd
      exact h d hd
  have lim0:=finiteClusterVolumeTail_tendsto_of_scaled_mass critical (by norm_num : (0:ℝ)<5/91) z
  rw [zero_div] at lim0
  have low:∀ᶠ n:ℕ in atTop,b≤(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hh:=mul_le_mul_of_nonneg_left (hl n hn) (Real.rpow_nonneg (Nat.cast_nonneg n) (5/91:ℝ))
    rwa [mul_left_comm,←Real.rpow_add (Nat.cast_pos.mpr hn),add_neg_cancel,Real.rpow_zero,mul_one] at hh
  exact bp.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds lim0 low)

#print axioms critical_tail_lower_from_disk
#print axioms critical_size_positive_frequently_from_disk
end KiwiLean.R404.Triangular
```

### `optional/r404/KiwiLean/R404/Dec23CriticalTailTwoSided.lean`, SHA256 `10b690fa1ab616c9c098695141f01a5806d03dc884e97b754b6d7bf73842ef71`

```lean
import KiwiLean.R404.Dec23CriticalTailAmplitude
import KiwiLean.R404.Dec23TailScaleUpper
import KiwiLean.R398.SharpOneArm
/-! Sharp finite-volume power and nonvanishing normalized exact-size mass
on infinitely many integers, without any GPS or critical-volume prior.
Neither asserts convergence of the normalized mass. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem critical_tail_sharp_two_sided :
    ∃ b B:ℝ,0<b ∧ 0<B ∧ ∀n:ℕ,0<n→
      b*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)) := by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  have lim:=one.limit (lt_min hη zero_lt_one)
  obtain ⟨b,bp,lower⟩:=critical_tail_lower_from_disk hc lim
  obtain ⟨K,k,Kp,_,arms⟩:=critical_box_arms_from_disk_limit hc lim
  exact ⟨b,K*(2:ℝ)^armExponent+latticeVolumeMomentConstant K,bp,
    add_pos (mul_pos Kp (Real.rpow_pos_of_pos (by norm_num) _)) (latticeVolumeMomentConstant_pos _),
    fun n hn=>⟨lower n hn,finite_tail_upper_at_cardinality critical Kp.le hn (fun L hL _=>(arms L hL).2)⟩⟩

theorem critical_exact_size_positive_frequently :
    ∃ δ:ℝ,0<δ ∧ ∃ᶠ n:ℕ in atTop,δ≤(n:ℝ)^(187/91:ℝ)*(fullVolumeMass critical n/n):= by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  obtain ⟨δ,pδ,fre⟩:=critical_size_positive_frequently_from_disk hc (one.limit (lt_min hη zero_lt_one))
  refine ⟨δ,pδ,(fre.and_eventually (eventually_gt_atTop (0:ℕ))).mono ?_⟩
  rintro n ⟨h,hn⟩
  rw [scaled_clusterNumber_eq critical n hn,scaledCardinalityDiff,sizeExponent_eq]
  exact h

#print axioms critical_tail_sharp_two_sided
#print axioms critical_exact_size_positive_frequently
end KiwiLean.R404.Triangular
```
