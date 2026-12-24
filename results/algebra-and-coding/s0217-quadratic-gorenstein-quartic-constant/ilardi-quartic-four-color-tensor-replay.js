// Four-color relation witness: dimensions (7,7,7,7), nine relations per pair.
// Pair order: 01, 02, 03, 12, 13, 23. Bit 7*a+b is coordinate (a,b).
const rows2 = [
  [0x188629022f18cn,0x5e329c2ebcc2n,0xe51e640ff7ffn,0x10c2da9a1117dn,0x178f1a86f1e82n,0x1ca5762617a96n,0x104ffc149ead4n,0x3ea2a95e880dn,0xf349828dc829n],
  [0x10c7e59c64421n,0xb6fb32075d41n,0x11c2175bdddc4n,0x104aa2c02cdd4n,0xf17b48e2c8een,0x3891e5b15e97n,0x1acd5c8274f41n,0xd0a40ddd8038n,0x99a24ee100ean],
  [0xb999a2203f5n,0x16b9e9fad6fb7n,0x10cbce06c3632n,0x1be313b67652fn,0x10429bc88b978n,0x81a6fd7896d4n,0x9ad2b591b65en,0x1c9865e073687n,0x57919ef6be01n],
  [0x1e3ac184b91en,0x9196987fe49dn,0x16bfe91601f96n,0x15f5fb60129fan,0x160b01d9d1c2fn,0x1e4b7e1e2ef94n,0x5cd05cc55455n,0x13dcb01da754an,0x1c745eb560c7dn],
  [0x98cb1707b2a3n,0xb554b433d437n,0x1662476292e74n,0xefa130bb150fn,0xd3f3b3bfbeb6n,0x1982c13de482dn,0x2ef801ec2c95n,0xe3dc6b0198bfn,0x1702070a7b008n],
  [0x357020dd7381n,0xc808fa22da6cn,0xd1e990deec21n,0x11f7d4640cd81n,0x40753958963bn,0x740504540c19n,0x19a4d0fb85bddn,0x1371ef5f81692n,0x92037774ecb8n],
];
const n=7, cols=n**4, powers=[n**3,n**2,n,1],pivots=Array(cols).fill(0n);
let p=0,rank=0,rows=0;
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const [k,l]=[0,1,2,3].filter(h=>h!==i&&h!==j);
  for(const mask of rows2[p++])for(let s=0;s<n;s++)for(let t=0;t<n;t++){
    const outside=s*powers[k]+t*powers[l];
    let row=0n;++rows;
    for(let a=0;a<n;a++)for(let b=0;b<n;b++)
      if(mask & (1n<<BigInt(7*a+b)))row|=1n<<BigInt(outside+a*powers[i]+b*powers[j]);
    while(row){
      const h=row.toString(2).length-1;
      if(pivots[h])row^=pivots[h];else{pivots[h]=row;++rank;break;}
    }
  }
}
if(rows!==2646||rank!==2401)throw Error("bad span rank: "+rows+" x "+cols+" rank "+rank);
console.log({rows,cols,rank});
