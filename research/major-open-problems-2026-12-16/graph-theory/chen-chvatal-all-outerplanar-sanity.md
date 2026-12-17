# Optional finite sanity check for the outerplanar metric-line proof

This is **not used in the theorem**. A labeled convex (n)-gon with all boundary edges fixed is dissected by an arbitrary mutually noncrossing chord subset. Enumerate each once in increasing chord order, compute graph distances by Floyd–Warshall, and store each line by the bit mask of omitted vertices. The assertions check the edge counting budget from the gap cycles and actual distinctness of the selected face lines, including the proof's specified square–triangle repair (first adjacent pair, then a branch with a tie). This tests only the finite range (3le nle10), not the general theorem or priority. Run the JavaScript below with Node.js (no inputs or dependencies).

```javascript
const check=(ok,hint)=>{if(!ok)throw Error(JSON.stringify(hint));};
let results=[];
for(let n=3;n<=10;n++){
  // Fixed clockwise boundary labels 0,...,n-1. Every possible nonboundary chord.
  const chords=[];
  for(let a=0;a<n;a++)for(let b=a+2;b<n;b++)
    if(a!==0||b!==n-1)chords.push([a,b]);
  const follow=chords.map(([a,b],i)=>new Set(chords.flatMap(([c,d],j)=>
    j>i&&!((a<c&&c<b&&b<d)||(c<a&&a<d&&d<b))?[j]:[])));
  let total=0,withoutUniversalEdge=0,critical=0;
  function visit(A,candidates){
    total++;
    const faces=[[...Array(n).keys()]];
    for(let[a,b]of A){
      const at=faces.findIndex(face=>face.includes(a)&&face.includes(b));
      check(at>=0,{failure:"chord has no containing face",n,A,a,b});
      const face=faces[at];
      let i=face.indexOf(a),j=face.indexOf(b);
      if(i>j)[i,j]=[j,i];
      faces.splice(at,1,face.slice(i,j+1),[...face.slice(j),...face.slice(0,i+1)]);
    }
    const boundary=Array.from({length:n},(_,i)=>[i,(i+1)%n]);
    const E=boundary.concat(A);
    const d=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:n));
    for(let[a,b]of E)d[a][b]=d[b][a]=1;
    for(let q=0;q<n;q++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)
      d[i][j]=Math.min(d[i][j],d[i][q]+d[q][j]);
    // Represent a line by the n-bit mask of its omitted vertices.
    const line=(a,b)=>{
      let mask=0;
      for(let z=0;z<n;z++)if(d[a][z]+d[z][b]!==d[a][b]&&
        Math.abs(d[a][z]-d[z][b])!==d[a][b])mask|=1<<z;
      return mask;
    };
    const edgeLines=new Set(E.map(([a,b])=>line(a,b)));
    if(!edgeLines.has(0)){
      withoutUniversalEdge++;
      const label=Array(n).fill(-1),cycles=[];
      const w2=(i,j)=>d[i][j]+d[(i+1)%n][(j+1)%n]-d[i][(j+1)%n]-d[(i+1)%n][j];
      for(let i=0;i<n;i++)if(label[i]<0){
        const Q=[i];
        label[i]=cycles.length;
        for(let a of Q)for(let j=0;j<n;j++)if(w2(a,j)>0&&label[j]<0){
          label[j]=label[i];Q.push(j);
        }
        cycles.push(Q);
      }
      const b=cycles.filter(c=>c.length===4).length;
      const o=faces.filter(F=>F.length%2).length;
      const evens=faces.filter(F=>F.length%2===0);
      const cuts=evens.reduce((s,F)=>s+F.length/2-1,0);
      const boundaryLines=new Set(boundary.map(([x,y])=>line(x,y)));
      check(boundaryLines.size>=n-2*b,{failure:"boundary line budget",n,A,b});
      check(edgeLines.size>=n-2*b+o-1-cuts,{failure:"edge line budget",n,A,b,o,cuts});
      const recorded=new Set(edgeLines);
      const add=(x,y,kind)=>{
        const l=line(x,y);
        check(!recorded.has(l),{failure:"duplicate selected line",n,A,x,y,kind,l});
        recorded.add(l);
      };
      for(let F of evens){
        if(F.length===4)add(F[0],F[2],"square diagonal");
        else for(let i=0;i<F.length;i++)add(F[i],F[(i+2)%F.length],"long even face");
      }
      if(o===2*b&&evens.every(F=>F.length===4)){
        critical++;
        if(!evens.length){
          check(n===4&&faces.length===2,{failure:"not a diamond",n,A,faces});
          const apices=faces.map((face,i)=>face.find(a=>!faces[1-i].includes(a)));
          check(line(...apices)===0,{failure:"not the universal apex line",n,A,apices});
          add(...apices,"diamond");
        }else{
          // Use the repair prescribed by the proof, not a search over all vertex pairs:
          // first adjacent square and triangle, then the D branch with a tied vertex.
          const ties=(u,v)=>{
            for(let z=(u+1)%n;z!==v;z=(z+1)%n)if(d[u][z]===d[v][z])return true;
            return false;
          };
          let extra;
          outer:for(let F of evens)for(let i=0;i<4;i++){
            const[u,v,w,x]=[0,1,2,3].map(j=>F[(i+j)%4]);
            const T=faces.find(g=>g.length===3&&g.includes(u)&&g.includes(v));
            if(!T)continue;
            const a=T.find(z=>z!==u&&z!==v);
            check(ties(v,w)||ties(x,u),{failure:"no tied D branch",n,A,F,T});
            extra=[a,ties(v,w)?w:x];
            break outer;
          }
          check(extra,{failure:"no adjacent square/triangle",n,A,faces});
          add(...extra,"critical square-triangle repair");
        }
      }
      check(recorded.size>=n,{failure:"final line budget",n,A,recorded:recorded.size});
    }
    for(let k=0;k<candidates.length;k++){
      let i=candidates[k];
      visit(A.concat([chords[i]]),candidates.slice(k+1).filter(j=>follow[i].has(j)));
    }
  }
  visit([],chords.map((_,i)=>i));
  results.push([n,total,withoutUniversalEdge,critical]);
}
console.log("n dissections without-universal-edge critical");
for(let line of results)console.log(line.join(" "));
```

Expected output:

```text
n dissections without-universal-edge critical
3 1 1 0
4 3 2 2
5 11 6 0
6 45 26 0
7 197 106 0
8 903 442 50
9 4279 1963 0
10 20793 8902 0
```
