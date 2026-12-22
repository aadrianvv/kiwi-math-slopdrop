const tab = [
 [[1]], [[1]], [[2],[1]], [[2],[3]], [[1],[2],[3]], [[1],[3],[2]],
 [[1],[2],[4],[3]], [[2],[5],[3],[4]], [[1],[2],[4],[5],[3,9]],
 [[1],[2],[3],[4],[5,10]]
];
function need(v){ if(!v) throw Error("failed"); }
function test(s,j){
 const t=2*Math.ceil(s/2)-1, u=2*(s-1)-t, n=t+u+2*j;
 for(let d=0;4*d<=n;d++) for(let c=0;4*d+3*c<=n;c++)
 for(let b=0;4*d+3*c+2*b<=n;b++) {
   let a=n-4*d-3*c-2*b, l=a+b+c+d, ok=false;
   for(let D=0;D<=d&&!ok;D++) for(let C=0;C<=c&&!ok;C++)
   for(let B=0;B<=b&&!ok;B++) for(let A=0;A<=a&&!ok;A++){
     let h=A+2*B+3*C+4*D, m=A+B+C+D;
     ok=0<=h-t && h-t<=m && 0<=n-h-u && n-h-u<=l-m;
   }
   need(ok);
 }
}
for(let k=2;k<=11;k++){
 let used=new Set(), cap=Math.floor(3*k*k/Math.floor(96*k/55));
 need(k+(k%2)<=cap);
 need(tab[k-2].length===Math.floor(k/2));
 tab[k-2].forEach((js,i)=>{
   let s=3*k-1-4*i; test(s,js[0]);
   let n=2*s-2;
   for(let j of js){ need(j>=1&&j<k&&!used.has(j)); used.add(j); n+=2*j; }
   need(Math.ceil(n/4)<=cap);
 });
 for(let j=1;j<k;j++) need(used.has(j)||2*j<=cap);
}
