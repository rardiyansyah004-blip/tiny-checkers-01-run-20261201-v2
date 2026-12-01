import json,os,urllib.request as u
U=os.getenv('MAKEFUN_ENV_URL')
R=[int(f'{i:08b}'[::-1],2)for i in range(256)]
A=[0,0,2,4,7,11,16,0]
S=[-1]*128;J=[-1]*128;MP=[0]*32;KP=[0]*32
D=[1,1,-1,-1];E=[-1,1,-1,1]
for i in range(32):
 r=i>>2;f=(i&3)*2+(r&1);v=A[r]
 if 2<=r<=5 and 2<=f<=5:v+=3
 if f in(0,7):v-=1
 if r==0:v+=8 if f in(2,6)else 4 if f==4 else 0
 MP[i]=v;KP[i]=3*(min(f,7-f)+min(r,7-r))-6
 for d in range(4):
  x=r+D[d];y=f+E[d];z=x+D[d];w=y+E[d]
  if 0<=x<8 and 0<=y<8:S[i*4+d]=x*4+(y>>1)
  if 0<=z<8 and 0<=w<8:J[i*4+d]=z*4+(w>>1)
B=W=K=Q=N=FLIP=0;C=12000;AB=0;T={};KL=[0]*129;H=[0]*1024;MV=[];CP=[]
def mir(m):return R[m&255]<<24|R[m>>8&255]<<16|R[m>>16&255]<<8|R[m>>24&255]
def post(p,b):
 r=u.Request(U+p,data=json.dumps(b).encode())
 return json.load(u.urlopen(r))
def parse(p):
 global B,W,K,Q,FLIP
 s,d,q=p.split();B=W=K=0
 for i,c in enumerate(s):
  if c!='.':
   t=1<<i
   if c in'bB':B|=t
   else:W|=t
   if c.isupper():K|=t
 FLIP=d=='w'
 if FLIP:B,W,K=mir(W),mir(B),mir(K)
 Q=int(q)
def pm(s):
 v=[];t=0
 for i in range(0,len(s),2):
  q=(int(s[i+1])-1)*4+((ord(s[i])-97)>>1);v.append(31-q if FLIP else q)
 for a,b in zip(v,v[1:]):
  if abs((b>>2)-(a>>2))==2:
   x=((a>>2)+(b>>2))//2;y=((a&3)*2+((a>>2)&1)+(b&3)*2+((b>>2)&1))//2;t|=1<<(x*4+(y>>1))
 return v[0]|v[-1]<<5|(1024 if not K>>v[0]&1 and v[-1]>>2==7 else 0),t
def jmp(s,kg,t,o,f):
 a=0
 for d in range(4 if kg else 2):
  l=J[s*4+d];y=S[s*4+d]
  if l<0 or o>>l&1 or not W>>y&1 or t>>y&1:continue
  a=1;n=t|1<<y
  if not kg and l>>2==7:MV.append(f|l<<5|1024);CP.append(n)
  else:jmp(l,kg,n,o^1<<y,f)
 if not a and t:MV.append(f|s<<5);CP.append(t)
def gen():
 global MV,CP
 MV=[];CP=[];o=B|W;b=B
 while b:
  t=b&-b;s=t.bit_length()-1;b^=t;jmp(s,K&t,0,o^t,s)
 if MV:return 1
 b=B
 while b:
  t=b&-b;s=t.bit_length()-1;b^=t;kg=K&t
  for d in range(4 if kg else 2):
   l=S[s*4+d]
   if l>=0 and not o>>l&1:MV.append(s|l<<5|(1024 if not kg and l>>2==7 else 0));CP.append(0)
 return 0
def make(m,c):
 global B,W,K,Q
 f=1<<(m&31);t=1<<(m>>5&31);n=(B&~f)|t;o=W&~c;k=(K&~f&~c)|(t if K&f or m>>10&1 else 0);B,W,K=mir(o),mir(n),mir(k);Q=0 if c else Q+1
def ev():
 m=p=0
 for X,g in((B,1),(W,-1)):
  b=X
  while b:
   t=b&-b;s=t.bit_length()-1;b^=t;z=31-s if g<0 else s
   if K&t:m+=130*g;p+=KP[z]*g
   else:m+=100*g;p+=MP[z]*g
 return m+p+int(m*(24-(B|W).bit_count())/96)-Q*Q//4*(m>0)
def neg(d,a,b,p):
 global B,W,K,Q,N,AB
 N+=1
 if N>=C:AB=1;return 0
 if Q>=40:return 0
 c=gen()
 if not MV:return p-100000
 if p>=128:return 0
 if d<=0 and not c:return ev()
 k=(B,W,K,Q);e=T.get(k);tm=-1
 if e:
  if e[0]>=d and(e[2]==1 or e[2]==2 and e[1]>=b or e[2]==3 and e[1]<=a):return e[1]
  tm=e[3]
 o=[]
 for m,v in zip(MV,CP):o.append((((v.bit_count()*100+(v&K).bit_count()*30)*1e6+(m>>10&1)*1e5+(m==KL[p])*1e4+(m==tm)*1e9+H[m&1023]),m,v))
 o.sort(reverse=True)
 a0=a;be=-100001;bm=o[0][1];bc=o[0][2]
 for _,m,v in o:
  u=(B,W,K,Q);make(m,v);w=-neg(d-1,-b,-a,p+1);B,W,K,Q=u
  if AB:return 0
  if w>be:be=w;bm=m;bc=v
  if w>a:a=w
  if a>=b:
   if not v and not m>>10&1:KL[p]=m;H[m&1023]+=d*d+1
   break
 T[k]=(d,be,3 if be<=a0 else 2 if be>=b else 1,bm)
 return be
def choose(legal):
 global B,W,K,Q,N,AB,C,T,KL,H
 ms=[]
 for s in legal:
  m,v=pm(s);ms.append((m,v,s))
 if len(ms)==1:return ms[0][2]
 T={};KL=[0]*129;H=[0]*1024;order=ms[:];best=ms[0];d=1
 while True:
  C=10**9 if d==1 else 12000;N=0;AB=0;al=-100001;sc=[]
  for m,v,s in order:
   u=(B,W,K,Q);make(m,v);w=-neg(d-1,-100001,-al,1);B,W,K,Q=u
   if AB:break
   sc.append((w,m,v,s))
   if w>al:al=w
  if AB:break
  sc.sort(reverse=True);order=[(m,v,s)for w,m,v,s in sc];best=order[0]
  if sc[0][0]>=100000-128:break
  d+=1
 return best[2]
g=post('/game',{})
while g['status']!='done':
 while g['status']=='your_move':
  parse(g['position']);g=post('/move',{'game':g['game'],'move':choose(g['legal_moves'])})
 g=post('/game',{})
