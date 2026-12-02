import{mkdirSync as md,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join as jn}from'node:path';
const F=1,E=2,F6=Float64Array,I3=Int32Array,I8=Int8Array,M=Math,mx=M.max,mn=M.min,fl=M.floor,ab=M.abs,A2=n=>Array.from({length:n},()=>[]);
const rp=s=>{
  const a=s.trim().split(/\r?\n/),[w,h]=a[0].trim().split(/\s+/).map(Number),cl=l=>{const t=l.trim();return!t||t==='0'?[]:t.split(/\s+/).map(Number);},b=[];
  for(let y=0;y<h;y++)b.push([w,cl(a[1+y]),y*w,1]);
  for(let x=0;x<w;x++)b.push([h,cl(a[1+h+x]),x,w]);
  return{w,h,b};
};
const vr=(b,g)=>{
  for(const[L,c,o,s]of b){let k=0,r=0;for(let i=0;i<L;i++)if(g[o+i*s]===F)r++;else if(r){if(k>=c.length||c[k++]!==r)return 0;r=0;}if((r&&(k>=c.length||c[k++]!==r))||k!==c.length)return 0;}
  return 1;
};
const cdcl=(N,cls,vP,vA,mC)=>{
  const A=new I8(N),L=new I3(N),R=new I3(N).fill(-1),B=new I3(N).fill(-1),P=I8.from(vP),V=F6.from(vA),H=new I3(N),hp=new I3(N),T=new I3(N),lm=[],C=[],W=A2(N*2),bn=A2(N*2),sn=new Uint8Array(N);
  let hs=0,vB=1,tl=0,qh=0,cf=0,bA=0,bB=0;
  const sw=(i,j)=>{const a=H[i],b=H[j];H[i]=b;H[j]=a;hp[b]=i;hp[a]=j;},
  up=i=>{for(;i;){const p=(i-1)>>1;if(V[H[i]]<=V[H[p]])break;sw(i,p);i=p;}},
  dn=i=>{for(;;){let b=i,l=(i<<1)+1,r=l+1;if(l<hs&&V[H[l]]>V[H[b]])b=l;if(r<hs&&V[H[r]]>V[H[b]])b=r;if(b===i)break;sw(i,b);i=b;}},
  pop=()=>{const t=H[0];hs--;if(hs){H[0]=H[hs];hp[H[0]]=0;dn(0);}hp[t]=-1;return t;},
  ins=v=>{if(hp[v]===-1){const i=hs++;H[i]=v;hp[v]=i;up(i);}},
  bmp=v=>{V[v]+=vB;if(V[v]>1e100){for(let i=0;i<N;i++)V[i]*=1e-100;vB*=1e-100;}if(hp[v]!==-1)up(hp[v]);},
  val=d=>(d&1)?-A[d>>1]:A[d>>1],
  enq=(d,fc,pt=-1)=>{const v=d>>1,s=(d&1)?-1:1,c=A[v];if(c)return c===s;A[v]=s;L[v]=lm.length;R[v]=fc;B[v]=pt;P[v]=s>0?1:0;T[tl++]=d;return 1;},
  add=a=>{const i=C.length;C.push(a);W[a[0]^1].push(a[1],i);W[a[1]^1].push(a[0],i);return i;};
  for(const ls of cls){
    const m=new Map(),c=[];let st=0;
    for(const x of ls){const d=x>0?(x-1)<<1:((-x-1)<<1)|1,v=d>>1,s=(d&1)?-1:1;if(A[v]===s){st=1;break;}if(A[v]===-s)continue;const q=m.get(v);if(q===-s){st=1;break;}if(q===void 0){m.set(v,s);c.push(d);}}
    if(st)continue;if(!c.length)return{st:-1,cf,A};
    if(c.length===1){if(!enq(c[0],-1))return{st:-1,cf,A};}
    else if(c.length===2){const a=c[0],b=c[1];bn[a^1].push(b);bn[b^1].push(a);}
    else add(I3.from(c));
  }
  for(let v=0;v<N;v++)if(!A[v]){const i=hs++;H[i]=v;hp[v]=i;}else hp[v]=-1;
  for(let i=(hs>>1)-1;i>=0;i--)dn(i);
  const prop=()=>{
    for(;qh<tl;){
      const p=T[qh++],bl=bn[p];
      for(let i=0;i<bl.length;i++){const q=bl[i],v=val(q);if(v===-1){bA=p^1;bB=q;return-2;}if(!v)enq(q,-2,p^1);}
      const ws=W[p],ln=ws.length,fl=p^1;let i=0,j=0;
      for(;i<ln;){
        const bk=ws[i++],ci=ws[i++];if(val(bk)===1){ws[j++]=bk;ws[j++]=ci;continue;}
        const c=C[ci];if(c[0]===fl){c[0]=c[1];c[1]=fl;}
        const f=c[0],fv=val(f);if(fv===1){ws[j++]=f;ws[j++]=ci;continue;}
        let ok=0;for(let k=2;k<c.length;k++)if(val(c[k])!==-1){c[1]=c[k];c[k]=fl;W[c[1]^1].push(f,ci);ok=1;break;}
        if(ok)continue;ws[j++]=f;ws[j++]=ci;if(fv===-1){for(;i<ln;){ws[j++]=ws[i++];ws[j++]=ws[i++];}ws.length=j;return ci;}enq(f,ci);
      }
      ws.length=j;
    }
    return-1;
  };
  if(prop()!==-1)return{st:-1,cf,A};
  const lb=i=>{let s=1,q=0;while(s<i+1){q++;s=2*s+1;}while(s-1!==i){s=(s-1)>>1;q--;i%=s;}return 1<<q;},
  bt=lv=>{if(lm.length<=lv)return;const l=lm[lv];for(let i=tl-1;i>=l;i--){const v=T[i]>>1;A[v]=0;R[v]=-1;B[v]=-1;ins(v);}tl=qh=l;lm.length=lv;};
  let rI=0,nR=64,cR=0;
  for(;;){
    const cn=prop();
    if(cn!==-1){
      cf++;cR++;if(cf>=mC)return{st:0,cf,A};if(!lm.length)return{st:-1,cf,A};
      const lr=[0],dl=lm.length,tc=[];let pC=0,p=-1,ix=tl-1,fi=1,ci=cn;
      do{
        if(ci===-2)for(const q of fi?[bA,bB]:[B[p>>1]]){const v=q>>1,lv=L[v];if(!sn[v]&&lv){bmp(v);sn[v]=1;tc.push(v);if(lv>=dl)pC++;else lr.push(q);}}
        else{const c=C[ci];for(let j=fi?0:1;j<c.length;j++){const q=c[j],v=q>>1,lv=L[v];if(!sn[v]&&lv){bmp(v);sn[v]=1;tc.push(v);if(lv>=dl)pC++;else lr.push(q);}}}
        fi=0;while(!sn[T[ix]>>1])ix--;p=T[ix--];const pv=p>>1;sn[pv]=0;ci=R[pv];pC--;
      }while(pC>0);
      lr[0]=p^1;for(const v of tc)sn[v]=0;
      let bL=0,mI=1;for(let i=1;i<lr.length;i++){const lv=L[lr[i]>>1];if(lv>bL){bL=lv;mI=i;}}
      if(lr.length>1){const t=lr[1];lr[1]=lr[mI];lr[mI]=t;}
      bt(bL);
      if(lr.length===1)enq(lr[0],-1);
      else if(lr.length===2){const a=lr[0],b=lr[1];bn[a^1].push(b);bn[b^1].push(a);enq(a,-2,b);}
      else enq(lr[0],add(I3.from(lr)));
      vB/=0.95;
    }else{
      if(cR>=nR){bt(0);cR=0;nR=64*lb(++rI);continue;}
      let v=-1;while(hs){const x=pop();if(!A[x]){v=x;break;}}
      if(v===-1)return{st:1,cf,A};
      lm.push(tl);enq((v<<1)|(P[v]?0:1),-1);
    }
  }
};
const solve=(p,bgt)=>{
  const{w:W,h:H,b:ls}=p,N=W*H,mL=mx(W,H),mK=mx(...ls.map(x=>x[1].length),1);
  const w0=new F6(mL),w1=new F6(mL),z1=new I3(mL+1),p1=new F6(mL+1),i1=new F6(mL+1),e=new I3(mK),l=new I3(mK),fw=new F6((mK+1)*(mL+1)),bw=new F6((mK+1)*(mL+2)),df=new F6(mL+1),fm=new I3(mL+1),lb=new I8(mL),lo=new I8(mL),ip=new F6(mL),op=new F6(mL),dr=new Uint8Array(H+W);
  const dp=(ln,L,cl,pn,ot)=>{
    const k=cl.length;if(!k){for(let i=0;i<L;i++){if(ln[i]===F)return 0;ot[i]=pn?0:E;}return 1;}
    const ep=1e-4,hi=1-ep;z1[0]=0;p1[0]=1;i1[0]=1;
    for(let i=0;i<L;i++){
      const v=ln[i];let a0,a1;
      if(v===F){a1=pn?2:1;a0=0;}else if(v===E){a1=0;a0=pn?2:1;}else if(!pn){a1=1;a0=1;}else{const q=pn[i]<ep?ep:pn[i]>hi?hi:pn[i];a1=2*q;a0=2*(1-q);}
      w0[i]=a0;w1[i]=a1;if(!a1){z1[i+1]=z1[i]+1;p1[i+1]=p1[i];i1[i+1]=i1[i];}else{z1[i+1]=z1[i];const r=p1[i]*a1;p1[i+1]=r;i1[i+1]=1/r;}
    }
    let ps=0;for(let j=0;j<k;j++){const q=cl[j];while(ps+q<=L&&z1[ps+q]-z1[ps])ps++;e[j]=ps;ps+=q+1;}
    ps=L;for(let j=k-1;j>=0;j--){const q=cl[j];ps-=q;while(ps>=0&&z1[ps+q]-z1[ps])ps--;l[j]=ps;ps--;}
    for(let j=0;j<k;j++)if(e[j]>l[j])return 0;
    const W1=L+1;fw.fill(0,0,(k+1)*W1);fw[0]=1;
    for(let i=1;i<=L;i++){const f=fw[i-1]*w0[i-1];if(!f)break;fw[i]=f;}
    for(let j=1;j<=k;j++){
      const q=cl[j-1],rO=j*W1,pO=rO-W1,ej=e[j-1],lj=l[j-1];
      for(let i=ej+q;i<=L;i++){let v=fw[rO+i-1]*w0[i-1];const s=i-q;if(s<=lj&&z1[i]===z1[s]){const fs=j===1?fw[s]:s?fw[pO+s-1]*w0[s-1]:0;if(fs>0)v+=fs*(p1[i]*i1[s]);}fw[rO+i]=v;}
    }
    const Z=fw[k*W1+L];if(!(Z>0)||!Number.isFinite(Z))return 0;
    const W2=L+2,bO=k*W2;bw.fill(0,0,(k+1)*W2);bw[bO+L]=1;
    for(let i=L-1;i>=0;i--){const b=bw[bO+i+1]*w0[i];if(!b)break;bw[bO+i]=b;}
    for(let j=k-1;j>=0;j--){
      const q=cl[j],rO=j*W2,nO=rO+W2,ej=e[j],lj=l[j];
      for(let i=lj;i>=0;i--){let v=bw[rO+i+1]*w0[i];if(i>=ej){const nd=i+q;if(z1[nd]===z1[i]){const bs=j===k-1?bw[bO+nd]:nd<L?bw[nO+nd+1]*w0[nd]:0;if(bs>0)v+=bs*(p1[nd]*i1[i]);}}bw[rO+i]=v;}
    }
    const iZ=1/Z;df.fill(0,0,L+1);fm.fill(0,0,L+1);
    for(let j=0;j<k;j++){
      const q=cl[j],s0=e[j],s1=l[j],rO=j*W1,nO=(j+1)*W2;
      for(let s=s0;s<=s1;s++){const nd=s+q;if(z1[nd]!==z1[s])continue;const lf=j===0?fw[s]:s?fw[rO+s-1]*w0[s-1]:0;if(!lf)continue;const rt=j===k-1?bw[bO+nd]:nd<L?bw[nO+nd+1]*w0[nd]:0;if(!rt)continue;fm[s]++;fm[nd]--;if(pn){const w=lf*rt*(p1[nd]*i1[s])*iZ;df[s]+=w;df[nd]-=w;}}
    }
    let ac=0,rn=0;
    for(let c=0;c<L;c++){
      rn+=fm[c];ac+=df[c];let sE=0;if(ln[c]!==F)for(let j=0;j<=k;j++)sE+=fw[j*W1+c]*bw[j*W2+c+1];
      const cF=rn>0,cE=sE>0;if(!cF&&!cE)return 0;
      if(!pn)ot[c]=cF&&cE?0:cF?F:E;else if(ln[c]===F||!cE)ot[c]=1;else if(ln[c]===E||!cF)ot[c]=0;
      else{const eF=(ac>0?ac:0)/w1[c],eE=sE*iZ,t=eF+eE;ot[c]=t>0?eF/t:0.5;}
    }
    return 1;
  };
  const lS=g=>{
    dr.fill(1);let mr=1;
    while(mr){mr=0;for(let i=0;i<H+W;i++){if(!dr[i])continue;dr[i]=0;const[L,cl,o,s]=ls[i];let uk=0;for(let c=0;c<L;c++){const v=g[o+c*s];lb[c]=v;if(!v)uk++;}if(!uk)continue;if(!dp(lb,L,cl,0,lo))return-1;for(let c=0;c<L;c++)if(lo[c]!==lb[c]){g[o+c*s]=lo[c];dr[i<H?H+c:c]=1;mr=1;}}}
    for(let i=0;i<N;i++)if(!g[i])return 0;
    return vr(ls,g)?1:-1;
  };
  const bp=(g,it,r2,c2,d)=>{
    for(let t=0;t<it;t++)for(let i=0;i<H+W;i++){const[L,cl,o,s]=ls[i],mI=i<H?c2:r2,mO=i<H?r2:c2;let uk=0;for(let c=0;c<L;c++){const x=o+c*s,v=g[x];lb[c]=v;if(!v)uk++;ip[c]=mI[x];}if(!uk)continue;if(!dp(lb,L,cl,ip,op))return 0;for(let c=0;c<L;c++){const x=o+c*s;mO[x]=d*op[c]+(1-d)*mO[x];}}
    const bl=new F6(N);for(let i=0;i<N;i++)if(g[i]===F)bl[i]=1;else if(g[i]===E)bl[i]=0;else{const a=r2[i]*c2[i],b=(1-r2[i])*(1-c2[i]);bl[i]=a+b>0?a/(a+b):0.5;}
    return bl;
  };
  const sat=(g,bl,mC)=>{
    if(mC<=0)return{st:0,cf:0,g:0};
    let nV=N+1;const cls=[],vP=[],vA=[];
    for(let i=0;i<N;i++){if(g[i]===F)cls.push([i+1]);else if(g[i]===E)cls.push([-(i+1)]);const b=bl?bl[i]:0.5;vP.push(b>=0.5?1:0);vA.push(12*ab(b-0.5));}
    for(const[L,cl,o,s]of ls){
      const k=cl.length,cV=c=>o+c*s+1,cB=c=>bl?bl[o+c*s]:0.5;
      if(!k){for(let c=0;c<L;c++)cls.push([-cV(c)]);continue;}
      const eL=new I3(k),lL=new I3(k),P0=new I3(k);let ps=0;for(let j=0;j<k;j++){eL[j]=ps;ps+=cl[j]+1;}ps=L;for(let j=k-1;j>=0;j--){ps-=cl[j];lL[j]=ps;ps--;}
      for(let j=0;j<k;j++){P0[j]=nV;const es=(eL[j]+lL[j])>>1;for(let t=eL[j];t<lL[j];t++){const v=nV++;vA[v-1]=0.01;vP[v-1]=t>=es?1:0;}}
      const gP=(j,t)=>t<eL[j]?0:t>=lL[j]?1:P0[j]+t-eL[j];
      for(let j=0;j<k;j++)for(let t=eL[j];t<lL[j]-1;t++){const v=P0[j]+t-eL[j];cls.push([-v,v+1]);}
      for(let j=0;j<k-1;j++){const d=cl[j]+1;for(let t=eL[j];t<=lL[j];t++){const pn=gP(j+1,t+d),pc=gP(j,t);if(!pn||pc===1)continue;cls.push(pn===1?[pc]:!pc?[-pn]:[-pn,pc]);}}
      const cv=A2(L);
      for(let j=0;j<k;j++){const bL=cl[j];for(let c=eL[j];c<=lL[j]+bL-1;c++){const ph=gP(j,c),pl=gP(j,c-bL);if(!ph||pl===1)continue;if(ph===1&&!pl){cls.push([cV(c)]);cv[c].push(-1);}else if(ph===1){cls.push([pl,cV(c)]);cv[c].push(-pl);}else if(!pl){cls.push([-ph,cV(c)]);cv[c].push(ph);}else{const bV=nV++;vA[bV-1]=0.005;vP[bV-1]=cB(c)>=0.5?1:0;cls.push([-bV,ph],[-bV,-pl],[-ph,pl,bV],[-bV,cV(c)]);cv[c].push(bV);}}}
      for(let c=0;c<L;c++)if(!cv[c].includes(-1))cls.push(cv[c].length?[-cV(c),...cv[c]]:[-cV(c)]);
    }
    const r=cdcl(nV-1,cls,vP,vA,mC);
    if(r.st===1){const ot=new I8(N);for(let i=0;i<N;i++)ot[i]=r.A[i]>0?F:E;return{st:1,cf:r.cf,g:ot};}
    return{st:r.st,cf:r.cf,g:0};
  };
  const g0=new I8(N);if(lS(g0)===1)return{g:g0,uC:0};
  const br={left:bgt};
  const dec=(d,mS,iI,sI,pT,mBC,mBF,fBC,fBF,sC)=>{
    const r2=new F6(N).fill(0.5),c2=new F6(N).fill(0.5),cps=[];let cr=g0.slice();
    for(let s=0;s<mS;s++){
      const bl=bp(cr,s?sI:iI,r2,c2,d);if(!bl)break;
      const cd=new I8(N);for(let i=0;i<N;i++)cd[i]=bl[i]>=0.5?F:E;if(vr(ls,cd))return{ok:1,g:cd,cps};
      cps.push({g:cr.slice(),b:bl});const uks=[];for(let i=0;i<N;i++)if(!cr[i])uks.push([i,bl[i],ab(bl[i]-0.5)]);
      if(!uks.length)break;uks.sort((a,b)=>b[2]-a[2]);
      if(uks.length<=sC){const sr=sat(cr,bl,mn(2e3,br.left));br.left-=sr.cf;if(sr.st===1)return{ok:1,g:sr.g,cps};break;}
      let bS=0;const mB=mx(1,mn(mBC,fl(uks.length*mBF)));while(bS<mB&&uks[bS][2]>=pT)bS++;if(!bS)bS=mx(1,mn(fBC,fl(uks.length*fBF)));
      let ok=0;while(bS>=1){const nx=cr.slice();for(let k=0;k<bS;k++)nx[uks[k][0]]=uks[k][1]>=0.5?F:E;const st=lS(nx);if(st===1)return{ok:1,g:nx,cps};if(!st){cr=nx;ok=1;break;}bS=fl(bS/2);}
      if(!ok)break;
    }
    return{ok:0,cps};
  };
  const cpS=(cps,fr,mC)=>{
    if(!cps.length||br.left<=0)return 0;
    for(const ix of[...new Set(fr.map(f=>f===1?cps.length-1:fl(cps.length*f)))].sort((a,b)=>b-a)){
      if(br.left<=0)break;const cp=cps[ix],sr=sat(cp.g,cp.b,mn(mC,br.left));br.left-=sr.cf;if(sr.st===1)return sr.g;
    }
    return 0;
  };
  let rb=0;
  for(const[a,fr,mC]of[[[0.5,26,22,7,0.492,65,0.11,10,0.03,350],[1,0.6,0.3],500],[[0.28,45,26,7,0.495,40,0.09,8,0.025,350],[1,0.5],500],[[0.35,140,28,5,0.498,12,0.035,3,0.01,400],[1,0.7],450]]){
    const r=dec(...a);if(r.ok)return{g:r.g,uC:bgt-br.left};const c=cpS(r.cps,fr,mC);if(c)return{g:c,uC:bgt-br.left};
    if(!rb&&r.cps.length)rb=r.cps[0].b;
  }
  if(rb&&br.left>0){const sr=sat(g0,rb,mn(1e3,br.left));br.left-=sr.cf;if(sr.st===1)return{g:sr.g,uC:bgt-br.left};}
  return{g:g0,uC:bgt-br.left};
};
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',ids=rd(I).sort();
let lf=12e3;
for(let i=0;i<ids.length;i++){
  const id=ids[i],p=rp(rf(jn(I,id,'puzzle.txt'),'utf8')),al=mn(2600,fl(lf/(ids.length-i)));
  const r=solve(p,al);lf-=r.uC;md(jn(O,id),{recursive:!0});
  let s='';for(let y=0;y<p.h;y++){for(let x=0;x<p.w;x++)s+=r.g[y*p.w+x]===F?'#':'.';s+='\n';}
  wf(jn(O,id,'solution.txt'),s);
}
