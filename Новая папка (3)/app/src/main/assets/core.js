// Ядро: решатель, оценка сложности по приёмам, генератор
const UNITS=[],PEERS=[];
for(let i=0;i<9;i++){UNITS[i]=[];UNITS[9+i]=[];UNITS[18+i]=[];
  for(let j=0;j<9;j++){UNITS[i][j]=i*9+j;UNITS[9+i][j]=j*9+i;UNITS[18+i][j]=((i/3|0)*3+(j/3|0))*9+i%3*3+j%3;}}
const rowOf=c=>c/9|0,colOf=c=>c%9,boxOf=c=>(c/27|0)*3+(c%9/3|0);
const sees=(a,b)=>rowOf(a)==rowOf(b)||colOf(a)==colOf(b)||boxOf(a)==boxOf(b);
for(let c=0;c<81;c++)PEERS[c]=[...Array(81).keys()].filter(o=>o!=c&&sees(c,o));
const count=m=>{let n=0;for(;m;m&=m-1)n++;return n};
const digit=m=>32-Math.clz32(m);
const cands=(v,c)=>{let m=511;for(const p of PEERS[c])if(v[p])m&=~(1<<v[p]-1);return m};

function countSolutions(v,limit=2){
  let best=-1,mask=0,min=10,found=0;
  for(let c=0;c<81;c++){if(v[c])continue;const m=cands(v,c),n=count(m);if(n<min){best=c;mask=m;min=n;if(n<2)break}}
  if(best<0)return 1;
  for(let d=0;d<9&&found<limit;d++)if(mask>>d&1){v[best]=d+1;found+=countSolutions(v,limit-found);v[best]=0}
  return found;
}

function combos(a,k,s=0){if(!k)return[[]];const r=[];for(let i=s;i<=a.length-k;i++)for(const t of combos(a,k-1,i+1))r.push([a[i],...t]);return r}

// Решает логикой до уровня max (0..2). Возвращает {solved, level}
function solveLogic(puzzle,max){
  const v=puzzle.slice(),C=v.map((x,c)=>x?0:cands(v,c));
  let hit=false;
  const places=(u,bit)=>u.filter(c=>C[c]&bit);
  const remove=(c,m)=>{if(C[c]&m){C[c]&=~m;hit=true}};
  const put=(c,d)=>{v[c]=d;C[c]=0;for(const p of PEERS[c])C[p]&=~(1<<d-1);return true};
  const naked1=()=>{for(let c=0;c<81;c++)if(count(C[c])==1)return put(c,digit(C[c]));return false};
  const hidden1=()=>{for(const u of UNITS)for(let d=0;d<9;d++){const p=places(u,1<<d);if(p.length==1)return put(p[0],d+1)}return false};
  const inter=()=>{for(let b=18;b<27;b++)for(let l=0;l<18;l++)for(let d=0;d<9;d++)for(const[f,t]of[[b,l],[l,b]]){
    const p=places(UNITS[f],1<<d);if(p.length<2||!p.every(c=>UNITS[t].includes(c)))continue;
    for(const c of UNITS[t])if(!p.includes(c))remove(c,1<<d);if(hit)return true}return false};
  const naked=k=>{for(const u of UNITS)for(const s of combos(u.filter(c=>C[c]&&count(C[c])<=k&&count(C[c])>1),k)){
    const m=s.reduce((a,c)=>a|C[c],0);if(count(m)!=k)continue;
    for(const c of u)if(!s.includes(c))remove(c,m);if(hit)return true}return false};
  const hidden2=()=>{for(const u of UNITS)for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){
    const p=places(u,1<<a),q=places(u,1<<b);if(p.length!=2||q.length!=2||p[0]!=q[0]||p[1]!=q[1])continue;
    for(const c of p)remove(c,511&~(1<<a|1<<b));if(hit)return true}return false};
  const fish=n=>{for(const base of[0,9])for(let d=0;d<9;d++){const bit=1<<d;
    const lines=[...Array(9).keys()].filter(i=>{const k=places(UNITS[base+i],bit).length;return k>1&&k<=n});
    for(const set of combos(lines,n)){const pat=set.flatMap(i=>places(UNITS[base+i],bit));
      let cover=0;for(const c of pat)cover|=1<<(base?rowOf(c):colOf(c));
      if(count(cover)!=n)continue;
      for(let j=0;j<9;j++)if(cover>>j&1)for(const c of UNITS[9-base+j])if(!pat.includes(c))remove(c,bit);
      if(hit)return true}}return false};
  const xywing=()=>{for(let p=0;p<81;p++){const m=C[p];if(count(m)!=2)continue;
    for(const a of PEERS[p]){if(count(C[a])!=2||count(C[a]&m)!=1)continue;const z=C[a]&~m,need=m&~C[a]|z;
      for(const b of PEERS[p]){if(b==a||C[b]!=need)continue;
        for(let c=0;c<81;c++)if(c!=a&&c!=b&&c!=p&&sees(c,a)&&sees(c,b))remove(c,z);
        if(hit)return true}}}return false};
  const tiers=[[naked1,hidden1],[inter,()=>naked(2),hidden2],[()=>naked(3),()=>fish(2),xywing,()=>fish(3)]];
  let level=0;
  next:for(;;){hit=false;
    for(let t=0;t<=max;t++)for(const f of tiers[t])if(f()){level=Math.max(level,t);continue next}
    return{solved:!v.includes(0),level}}
}

function shuffle(a){for(let i=a.length-1;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a}
function fill(v,c=0){if(c==81)return true;for(const d of shuffle([1,2,3,4,5,6,7,8,9]))if(cands(v,c)>>d-1&1){v[c]=d;if(fill(v,c+1))return true;v[c]=0}return false}
const CLUES=[[40,46],[32,36],[24,30]];

// одна попытка; null, если задача не подошла под уровень
function attempt(level){
  const solution=Array(81).fill(0);fill(solution);
  const v=solution.slice(),[lo,hi]=CLUES[level];
  const stop=level==2?lo:lo+(Math.random()*(hi-lo+1)|0);
  let clues=81;
  for(const c of shuffle([...Array(81).keys()])){
    if(clues<=stop)break;const old=v[c];v[c]=0;
    if(solveLogic(v,level).solved)clues--;else v[c]=old;
  }
  const r=solveLogic(v,level);
  return r.solved&&r.level==level&&clues>=lo&&clues<=hi&&countSolutions(v.slice())==1?{givens:v,solution}:null;
}
if(typeof module!='undefined')module.exports={attempt,solveLogic,countSolutions};
