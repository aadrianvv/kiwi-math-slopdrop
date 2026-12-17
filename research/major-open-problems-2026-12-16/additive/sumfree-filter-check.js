// Node.js, no dependencies. Exact integer tests for the finite centered-arc filter.
"use strict";
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43], D=53;
const rem=(x,m)=>((x%m)+m)%m;
let checked=0;
for(let M=3;M<=24;M++) for(const p of primes) if((p+1)%M===0){
  const m=p*D;
  for(let a=1;a<M-1;a++) for(let b=a+1;b<M;b++){
    const f=(num)=>{const z=M*rem(num,m);return M*(z>=a*m&&z<b*m)-(b-a);};
    const g=(num)=>p*f(num)+f(-p*num);
    for(let t=1;t<D;t++){
      const n=p*t;let F=0,G=0;
      for(let h=0;h<p;h++){F+=f(n+h*D);G+=g(n+h*D);}
      if(F!==-f(-p*n)||G!==0)throw new Error(JSON.stringify([M,p,a,b,t,F,G]));
      checked++;
    }
  }
}
if(checked!==99476) throw new Error("test count "+checked);
console.log(checked+" exact tests");
