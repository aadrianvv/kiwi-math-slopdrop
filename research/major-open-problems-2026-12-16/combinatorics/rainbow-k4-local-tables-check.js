// Replays the two K4 path tables and the six-line Fano gadget; no dependencies.
"use strict";
const e=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],paths=[];
for(let m=0;m<64;m++){
 const a=[0,0,0,0],b=[0,0,0,0];
 for(let i=0;i<6;i++)for(const x of e[i])((m>>i)&1?a:b)[x]++;
 // On four vertices, a three-edge simple graph with degrees 1,1,2,2 is a path.
 if(a.sort().join("")==="1122"&&b.sort().join("")==="1122")paths.push(m);
}
const groups={};for(const m of paths){const k=[0,1,2].map(i=>m>>i&1).join("");groups[k]=(groups[k]??0)+1;}
const occ=paths.filter(m=>(m>>2&1)!==(m>>3&1)).map(m=>[0,1,4,5].map(i=>m>>i&1).join("")).sort();
const lines=[[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
const fano={};for(let m=0;m<128;m++){if(lines.slice(1).every(l=>new Set(l.map(i=>m>>i&1)).size===2)){const k=[0,1,2].map(i=>m>>i&1).join("");fano[k]=(fano[k]??0)+1;}}
if(Object.keys(groups).length!==6||groups["000"]||groups["111"]||Object.values(groups).some(n=>n!==2))throw Error("clause table");
if(occ.join(",")!=="0110,0110,1001,1001")throw Error("occurrence table");
if(Object.keys(fano).length!==2||fano["000"]!==5||fano["111"]!==5)throw Error("Fano table");
console.log({groups,occ,fano});
