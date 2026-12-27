"""Generate integer comparison code and its Lean real semantics. Python is outside the trust base."""
import ast,itertools,math,re
from pathlib import Path
from fractions import Fraction as Fr
scale=10**12
fields={'r':'bBcC','d':'aAsSkK','p':'uUvV','e':'fFwWhm','t':'gGlL'}
names={'r':'Cell','d':'Aux','p':'Back','e':'East','t':'Top'}
key={a:(i,a.lower()+('l' if a.islower() else 'h')) for i,fs in fields.items() for a in fs}
tests={
'baseD':('rd','0<=b;0<=c;0<a;0<s;0<A;0<S;0<=k;a^2+B^2<=1;1<=A^2+b^2;s^2+C^2<=1;1<=S^2+c^2;1<=K+2*b^2'),
'kpos':('rd','k+2*B^2<=1'),
'kzero':('d','k<=0'),
'outE':('rd','1000000000000*B<631820499746;B*998556<a*76000+c*1001444'),
'outT':('rd','C*1001444+A*76000<b*998556'),
'tooT':('rd','K<c^2'),
'nearE':('rd','8*C<=1;10*K<=1'),
'backD':('p','0<u;0<v;0<U;0<V;v^2+U^2<=1;1<=V^2+u^2'),
'oneD':('rdp','u+B*C<=a*s;A*S<=U+b*c'),
'skipOne':('rd','C<k'),
'twoD':('rdp','u*(K*C+2*A*B*S)<=b;B<=U*(k*c+2*a*b*s)'),
'skipTwo':('rd','K<c'),
'checkE':('rdpe','0<f;0<w;0<F;0<W;0<=h;0<=m;f*(2*A*B*S-k*c)<=b;B<=F*(2*a*b*s-K*C);w^2+F^2<=1;1<=W^2+f^2;F+U<=h*(v+w);V<=w+m*(f*v+u*w);(B*h*s)^2+(K+C*B*m)^2<=(a*s)^2'),
'checkT':('rdpt','0<g;0<G;0<=l;0<=L;B^2*V*g^2+2*A*B*U<=k*v;K*V<=b^2*v*G^2+2*a*b*u;l*(B*V+A*U)<=b*g;B*G<=L*(b*v+a*u);A^2*(1+(V*L)^2)<=(s+(c+b*u)*l)^2;A*C*V+K*(1+G^2)<=2*a*s*g+a*c*v*g^2+c*u*b*(1+g^2)')}
def parse(z):return ast.parse(z.replace('^','**'),mode='eval').body
def form(x,real):
    if isinstance(x,ast.Name):
        i,f=key[x.id];a=i+'.'+f
        return ('(val '+a+')',0) if real else (a,1)
    if isinstance(x,ast.Constant):return str(x.value),0
    u,p=form(x.left,real)
    v,q=form(x.right,real)
    if isinstance(x.op,ast.Pow):return '('+u+'^'+v+')',p*int(v)
    if isinstance(x.op,ast.Mult):return '('+u+'*'+v+')',p+q
    u,v,p=matchdeg(u,p,v,q)
    return '('+u+('+' if isinstance(x.op,ast.Add) else '-')+v+')',p
def matchdeg(u,p,v,q):
    def mul(a,n):
        if n==0 or a=='0':return a
        return '('+a+'*K^'+str(n)+')'
    return mul(u,max(0,q-p)),mul(v,max(0,p-q)),max(p,q)
def compare(z,real):
    x=parse(z)
    l,r,_=matchdeg(*form(x.left,real),*form(x.comparators[0],real))
    return l+(' ≤ ' if isinstance(x.ops[0],ast.LtE) else ' < ')+r
def cast(z):return re.sub(r'[rdpet]\.\w+|K',lambda m:'('+m[0]+':ℝ)',compare(z,False))
def emit():
    src='import Integer\nnamespace G.Grid\n'
    for i,fs in fields.items():
        src+='structure '+names[i]+' where\n'+''.join('  '+key[a][1]+' : ℤ\n' for a in fs)
    src+='set_option maxHeartbeats 2400000\n'
    for name,(args,st) in tests.items():
        fs=st.split(';')
        params=' '.join(f'({i} : {names[i]})' for i in args)
        src+=f'def {name} {params} : Bool := decide (\n  '+' ∧\n  '.join(compare(z,False) for z in fs)+')\n'
        src+=f'theorem {name}_ok {params} (ok : {name} {" ".join(args)}) :\n  '+' ∧\n  '.join(compare(z,True) for z in fs)+' := by\n'
        src+='  have hk := kp\n'
        vs=[f'h{j}' for j in range(len(fs))]
        if len(fs)>1:
            src+='  obtain ⟨'+','.join(vs)+'⟩ := of_decide_eq_true ok\n  refine ⟨'+','.join('?_ ' for _ in vs)+'⟩\n'
        else:src+='  have h0 := of_decide_eq_true ok\n'
        for v,z in zip(vs,fs):
            src+=f'  · have z : {cast(z)} := by exact_mod_cast {v}\n'
            src+='    unfold val\n    field_simp\n    linarith only [z]\n'
    Path('Grid.lean').write_text(src+'end G.Grid\n',encoding='utf8')
emit()
