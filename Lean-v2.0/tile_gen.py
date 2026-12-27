from fractions import Fraction as F
from math import isqrt, floor, ceil
from collections import Counter
from pathlib import Path
K=10**12
def low(z):return F(floor(z*K),K)
def high(z):return F(ceil(z*K),K)
def sqrt(z):return F(isqrt((z*K*K).__floor__()),K)
def plus(z):return sqrt(z)+F(1,K)
def fmt(*z):
    assert all((f*K).denominator==1 for f in z)
    return '⟨'+','.join(str(int(f*K)) for f in z)+'⟩'
def leaf(b,B,c,C):
    a,A=sqrt(1-B*B),plus(1-b*b)
    s,S=sqrt(1-C*C),plus(1-c*c)
    k,k1=max(0,low(1-2*B*B)),high(1-2*b*b)
    aux=fmt(a,A,s,S,k,k1)
    if T:
        if c*c>k1 or C*1001444+A*76000<b*998556:return 'out',aux
    else:
        if K*B<631820499746 and B*998556<a*76000+c*1001444:return 'out',aux
        if 8*C<=1 and 10*k1<=1:return 'near',aux
    R=[]
    if k<=C:R.append((a*s-B*C,A*S-b*c))
    if k1>=c:R.append((b/(k1*C+2*A*B*S),B/(k*c+2*a*b*s)))
    u,U=low(min(p for p,q in R)),high(max(q for p,q in R))
    if u<=0 or U>=1:return
    v,V=sqrt(1-U*U),plus(1-u*u)
    st=aux+' '+fmt(u,U,v,V)+' '
    if not T:
        if 2*a*b*s-k1*C<=B:return
        f=low(b/(2*A*B*S-k*c))
        f1=high(B/(2*a*b*s-k1*C))
        if f1>=1:return
        w,W=sqrt(1-f1*f1),plus(1-f*f)
        m=high((V-w)/(f*v+u*w))
        h=high((f1+U)/(v+w))
        if (B*h*s)**2+(k1+C*B*m)**2 <= (a*s)**2:
            return 'eqr',st+fmt(f,f1,w,W,h,m)
    else:
        if k*v<=2*A*B*U:return
        g=sqrt((k*v-2*A*B*U)/(B*B*V))
        G=plus((k1*V-2*a*b*u)/(b*b*v))
        l,L=low(b*g/(B*V+A*U)),high(B*G/(b*v+a*u))
        if A*A*(1+(V*L)**2) <= (s+(c+b*u)*l)**2 and A*C*V+k1*(1+G*G) <= 2*a*s*g+a*c*v*g*g+c*u*b*(1+g*g):
            return 'top',st+fmt(g,G,l,L)
def rec(b,B,c,C,n=0):
    box=fmt(b,B,c,C)
    test=leaf(b,B,c,C)
    if test:
        name,val=test
        cnt[name]+=1
        return (1,box,'(.'+name+' '+val+')')
    assert n<40,(b,B,c,C)
    if (B-b)*2>C-c:
        m=low((b+B)/2)
        i,j=rec(b,m,c,C,n+1),rec(m,B,c,C,n+1)
        name='splitB'
    else:
        m=low((c+C)/2)
        i,j=rec(b,B,c,m,n+1),rec(b,B,m,C,n+1)
        name='splitC'
    return (i[0]+j[0],box,name,int(m*K),i,j)
def reprtree(t):
    if len(t)==3:return t[2]
    return f'(.{t[2]} {t[3]} {reprtree(t[4])} {reprtree(t[5])})'
def emit(t):
    if t[0]>48:
        return f'({t[2]} {t[3]} {emit(t[4])} {emit(t[5])})'
    n='Tile'+str(len(parts))
    parts.append(n)
    dat=f'''import Tiles
namespace G.Grid
set_option maxHeartbeats 30000000
def {n} : Tree := {reprtree(t)}
theorem pass{n} : run {tag} {t[1]} {n} = true := by decide +kernel
end G.Grid
'''
    Path(n+'.lean').write_text(dat,encoding='utf8')
    return '(run_ok _ pass'+n+')'
parts=[]
out=''
for T in [False,True]:
    cnt=Counter()
    tag=str(T).lower()
    t=rec(F(333333,10**6),F(469291 if T else 707107,10**6),F(0),F(882 if T else 578,1000))
    proof=emit(t)
    name='allT' if T else 'allE'
    out+=f'theorem {name} : Done {tag} {t[1]} :=\n  {proof}\n#print axioms {name}\n'
    print(tag,cnt,len(parts))
Path('Direct.lean').write_text(''.join('import '+n+'\n' for n in parts)+'namespace G.Grid\n'+out+'end G.Grid\n',encoding='utf8')
