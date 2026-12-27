from pathlib import Path
D=[list(map(int,r.split())) for r in Path('lower.txt').read_text().splitlines()]
W=[list(map(int,r.split())) for r in Path('weights.tsv').read_text().splitlines()[1:]]
def tree(xs,op=' ∧ '):
 if len(xs)==1:return xs[0]
 k=len(xs)//2
 return '('+tree(xs[:k],op)+op+tree(xs[k:],op)+')'
s="""import IntDisk
import Sat
namespace G.Lower
noncomputable section
set_option maxHeartbeats 8000000
def D : ℕ → ID
"""+''.join(f'  | {i} => ⟨{x},{y},{r}⟩\n' for i,(x,y,r) in enumerate(D))+"""  | _ => ⟨0,0,1⟩

open Classical in
def F := (Finset.range 19).image (fun i => (D i).toD)

theorem cross : Cross F F := by
  classical
  have all : ∀ i : Fin 19, ∀ j : Fin 19, ok (D i) (D j) := by decide +kernel
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  exact meet _ _ (all ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩)

open Classical in
def hits (p : Plane) (i : ℕ) := decide (p ∈ (D i).toD.body)
theorem hits_iff (p : Plane) (i : ℕ) : hits p i ↔ p ∈ (D i).toD.body := by simp [hits]
theorem legal (p : Plane) : Valid (hits p) := by
  unfold Valid
theorem noThree : ¬ Pierce 3 F := by
  classical
  rintro ⟨s,hs,h⟩
  obtain ⟨x,y,z,hp⟩ := pad hs
  apply impossible _ _ _ (legal x) (legal y) (legal z)
  intro i hi
  simp only [hits_iff]
  obtain ⟨p,hp',hm⟩ := h _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  rcases hp p hp' with rfl | rfl | rfl <;> tauto

theorem sharp : ¬ Claim 3 := fun h => (h _ _ cross).elim noThree noThree
#print axioms sharp
end
end G.Lower
"""
def conj(xs):
 if len(xs)==1:return xs[0]
 k=len(xs)//2
 return '⟨'+conj(xs[:k])+',\n    '+conj(xs[k:])+'⟩'
base=s
from itertools import combinations
out=range(1,10)
inn=[0]+list(range(10,19))
def forbid(w):
 i,j,k,x,y,z,_=w
 return f'forbid (D {i-1}) (D {j-1}) (D {k-1}) {x} {y} {z} (by decide +kernel) p'
def clause(w):
 i,j,k,*_=w
 return f'(P {i-1} → P {j-1} → P {k-1} → False)'
s="""import Core
namespace G.Lower
set_option maxHeartbeats 6000000
def Few (P : ℕ → Bool) : Prop :=
  """+tree([f'(P {i} → P {j} → False)' for i,j in combinations(out,2)])+"""
def Outer (P : ℕ → Bool) : Prop :=
  """+tree([clause(w) for w in W[369:]])+"""
def Inside (P : ℕ → Bool) : Prop :=
  """+tree([f'P {i} = true' for i in inn],' ∨ ')+"""
def Valid (P : ℕ → Bool) : Prop :=
  Outer P ∧ (Inside P → Few P) ∧ """+tree([clause(w) for w in W[360:369]])+"""
def Cover (P Q R : ℕ → Bool) : Prop :=
  """+tree([f'(P {i} ∨ Q {i} ∨ R {i})' for i in range(19)])+"""
theorem two (P Q : ℕ → Bool) (a : Outer P) (b : Outer Q)
    (h : """+tree([f'(P {i} ∨ Q {i})' for i in out])+""") : False := by
  unfold Outer at *
  grind only
theorem few (P Q R : ℕ → Bool) (a : Few P) (b : Few Q) (c : Outer R)
    (h : Cover P Q R) : False := by
  unfold Few at *
  unfold Outer at *
  unfold Cover at *
  grind only

theorem one (P Q R : ℕ → Bool) (a : Valid P) (b : Valid Q) (c : Valid R)
    (h : Cover P Q R) (p : Inside P) : False := by
  by_cases q : Inside Q
  · exact few _ _ _ (a.2.1 p) (b.2.1 q) c.1 h
  by_cases r : Inside R
  · apply few _ _ _ (a.2.1 p) (c.2.1 r) b.1
    unfold Cover at *
    grind only
  apply two _ _ b.1 c.1
  have u := a.2.2
  clear a b c
  unfold Inside at *
  unfold Cover at *
  grind only

theorem impossible (P Q R : ℕ → Bool) (a : Valid P) (b : Valid Q) (c : Valid R)
    (h : ∀ i : ℕ, i < 19 → P i ∨ Q i ∨ R i) : False := by
  have H : Cover P Q R := """+conj([f'h {i} (by decide)' for i in range(19)])+"""
  rcases h 0 (by decide) with p | q | r
  · exact one _ _ _ a b c H (by unfold Inside; grind only)
  · exact one _ _ _ b a c (by unfold Cover at *; grind only) (by unfold Inside; grind only)
  · exact one _ _ _ c a b (by unfold Cover at *; grind only) (by unfold Inside; grind only)
#print axioms impossible
end G.Lower
"""
Path("Sat.lean").write_text(s,encoding="utf8")
s=base
s=s[:s.index('  unfold Valid')] + """  unfold Valid Outer Inside Few
  simp only [hits_iff]
  refine ⟨?_,?_,?_⟩
  · exact """+conj([forbid(w) for w in W[369:]])+"""
  · intro h
    """+'\n    '.join(['rcases h with '+tree(['h'+str(i) for i in inn],' | ')]+['· exact '+conj([forbid(w)+' h'+str(i) for w in W[36*t:36*t+36]]) for t,i in enumerate(inn)])+"""
  · exact """+conj([forbid(w) for w in W[360:369]])+'\n'+s[s.index('theorem noThree'):]
Path("Lower.lean").write_text(s,encoding="utf8")

