// Exact diagonal-deletion diagnostics; run with Node.js.
function* parts(n,hi=n){ if(n===0){yield [];return;} for(let q=Math.min(n,hi);q>=1;q--)for(const p of parts(n-q,q))yield [q,...p]; }
const tr=p=>Array.from({length:p[0]??0},(_,i)=>p.filter(x=>x>i).length);
let fixtures=0,mergers=0;
for(let n=3;n<=24;n++)for(const p of parts(n)){
 if(p.join()!=tr(p).join())continue;
 let d=p.filter((x,i)=>x>=i+1).length;
 let vals=[...new Set(p.filter(x=>x<d))].sort((a,b)=>a-b);
 for(let parity=0;parity<2;parity++){
  let opt=vals.filter((_,i)=>i%2===parity);
  for(let mask=0;mask<2**opt.length;mask++)for(let B=1;B<=3;B++)for(let s=1;s<=3;s++){
   let optional=new Set(opt.filter((_,i)=>mask&(1<<i)));
   let deleted=new Set(),weight=0;
   for(const x of vals){
    let ids=p.map((q,i)=>q===x?i:null).filter(q=>q!==null);
    let num=s*Math.floor(Math.max(0,ids.length-B)/s)+(optional.has(x)?1:0);
    for(const i of ids.slice(0,num)){deleted.add(i);weight+=x;}
   }
   let residue=[],fibres=new Map();
   for(let i=0;i<p.length;i++)if(!deleted.has(i)){
    let len=p[i]-[...deleted].filter(j=>j<p[i]).length;
    if(len>0){residue.push(len);if(!fibres.has(len))fibres.set(len,new Set());fibres.get(len).add(p[i]);}
   }
   if(residue.join()!=tr(residue).join()||residue.reduce((a,b)=>a+b,0)!==n-2*weight||[...fibres.values()].some(S=>S.size>2))throw Error("deletion fixture failed");
   fixtures++; if([...fibres.values()].some(S=>S.size===2))mergers++;
  }
 }
}
if(fixtures!==2358||mergers!==346)throw Error(`counts ${fixtures} ${mergers}`);

console.log(fixtures + ' exact deletions, ' + mergers + ' mergers.');
