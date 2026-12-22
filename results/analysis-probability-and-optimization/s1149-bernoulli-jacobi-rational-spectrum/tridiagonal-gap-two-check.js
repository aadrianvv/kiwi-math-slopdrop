// Exact recurrence check for all fair binary words through size sixteen.
"use strict";
for(let n=1;n<=16;n++){
  const events=Array(5).fill(0);
  for(let w=0;w<1<<n;w++)for(let e=-2;e<=2;e++){
    let a=1,b=0;
    for(let i=0;i<n;i++){
      const c=(e-(((w>>i)&1)?1:-1))*a-b;b=a;a=c;
    }
    if(a===0)events[e+2]++;
  }
  if(n%3!==2&&events[0]+events[2]+events[4]!==0)throw Error("even energies at n="+n);
  const wants=(n&1)?2**((n-1)/2):0;
  if(events[1]!==wants||events[3]!==wants)throw Error("odd energies at n="+n);
  console.log(n,...events);
}
