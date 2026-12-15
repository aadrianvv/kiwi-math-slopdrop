const r = ((lo=2,hi=9)=>{
let spatial=0, pointed=0, colorings=0, failures=0, omitted=0,cases=0;
for(let n=lo;n<=hi;n++){
let M=1<<n, pc=Array(M).fill(0);for(let i=1;i<M;i++)pc[i]=pc[i>>1]+(i&1);
let Uminus=Array(n);
for(let U=0;U<M;U++){
for(let y=0;y<n;y++){let w=0;for(let u=0;u<n;u++)if(U&(1<<u))w|=1<<((n+y-u)%n);Uminus[y]=w}
for(let S=1;S<M-1;S++){let mult=1<<pc[S],pts=Array(n*n).fill(0),rhs=Array(n).fill(0);cases++;
for(let D=S;;D=(D-1)&S){let B=S^D;colorings++;for(let y=0;y<n;y++){let F=(pc[B&Uminus[y]]&1)?-1:1;rhs[y]+=F;for(let w=D;w;w&=w-1){let s=31-Math.clz32(w&-w);pts[y*n+s]+=2*F}}if(!D)break}
for(let y=0;y<n;y++){let target=(S&Uminus[y])?0:mult;spatial++;if(rhs[y]!==target)failures++;
for(let w=S;w;w&=w-1){let s=31-Math.clz32(w&-w);if(Uminus[y]&(1<<s)){if(pts[y*n+s]!==target)omitted++;continue}pointed++;if(pts[y*n+s]!==target)failures++}}
}}}
return{lo,hi,cases,spatial,pointed,colorings,failures,omitted}
})();
console.log(JSON.stringify(r));
if (r.failures!==0 || r.omitted!==718144 || r.pointed!==6568356) process.exitCode=1;
