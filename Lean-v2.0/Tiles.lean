import FormulaCheck
import Layouts
namespace G.Grid
inductive Tree where
  | out (d : Aux)
  | near (d : Aux)
  | eqr (d : Aux) (p : Back) (e : East)
  | top (d : Aux) (p : Back) (o : Top)
  | splitB (m : ℤ) (l r : Tree)
  | splitC (m : ℤ) (l r : Tree)

def common (r : Cell) (d : Aux) := baseD r d && (kpos r d || kzero d)
def run (T : Bool) (r : Cell) : Tree → Bool
  | .out d => common r d && (if T then outT r d || tooT r d else outE r d)
  | .near d => common r d && !T && nearE r d
  | .eqr d p e => common r d && !T && control r d p && checkE r d p e
  | .top d p o => common r d && T && control r d p && checkT r d p o
  | .splitB m l g => run T {r with bh:=m} l && run T {r with bl:=m} g
  | .splitC m l g => run T {r with ch:=m} l && run T {r with cl:=m} g

noncomputable section
def Region (T : Bool) (A B C : ℝ) : Prop :=
  if T then B*dc-A*ds ≤ C ∧ C^2 ≤ k B
  else C < B ∧ (val 631820499746 ≤ B ∨ C ≤ B*dc-A*ds)
def Done (T : Bool) (r : Cell) :=
  ∀ A B C S, Base A B C S → InCell r B C → Region T A B C → Direct (B/A) C S
variable {r : Cell} {T : Bool}
theorem splitB (m : ℤ) (l : Done T {r with bh:=m}) (g : Done T {r with bl:=m}) : Done T r := by
  rintro A B C S h ⟨i,j,k',n⟩
  rcases le_total B (val m) with w|w
  · exact l A B C S h ⟨i,w,k',n⟩
  exact g A B C S h ⟨w,j,k',n⟩
theorem splitC (m : ℤ) (l : Done T {r with ch:=m}) (g : Done T {r with cl:=m}) : Done T r := by
  rintro A B C S h ⟨i,j,k',n⟩
  rcases le_total C (val m) with w|w
  · exact l A B C S h ⟨i,j,k',w⟩
  exact g A B C S h ⟨i,j,w,n⟩

set_option maxHeartbeats 1200000
theorem run_ok (tree : Tree) (ok : run T r tree) : Done T r := by
  induction tree generalizing r with
  | splitB m _ _ l g =>
    simp only [run,Bool.and_eq_true] at ok
    exact splitB m (l ok.1) (g ok.2)
  | splitC m _ _ l g =>
    simp only [run,Bool.and_eq_true] at ok
    exact splitC m (l ok.1) (g ok.2)
  | out d =>
    simp only [run,common,Bool.and_eq_true] at ok
    intro A B C S h i g
    have f := ranges h i ok.1.1 ok.1.2
    exfalso
    cases T
    · obtain ⟨l,r'⟩ := outE_ok _ _ ok.2
      change C < B ∧ _ at g
      rcases g.2 with w|w
      · have e : val 631820499746 = 631820499746/1000000000000 := by norm_num [val,K]
        linarith only [l,e,i.B',w]
      unfold dc ds at w; linarith only [f.a,i.B',i.c,w,r']
    change B*dc-A*ds ≤ C ∧ C^2 ≤ k B at g
    simp only [ite_true,Bool.or_eq_true] at ok
    rcases ok.2 with w|w
    · unfold dc ds at g; linarith only [outT_ok _ _ w,f.A',i.b,i.C',g.1]
    nlinarith only [tooT_ok _ _ w,g.2,i.c,f.c0,f.kh]
  | near d =>
    simp only [run,common,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨o,g⟩,rfl⟩,a⟩ := ok
    intro A B C S h i l
    have f := ranges h i o g
    have cb : C < B := (show C < B ∧ _ from l).1
    obtain ⟨u,v,p⟩ := h.rear
    obtain ⟨c,w,q⟩ := h.front cb
    obtain ⟨a',b'⟩ := nearE_ok _ _ a
    exact E_layout h cb p q (equality_E h p q (by linarith [i.C']) (by linarith [f.kh]))
  | eqr d p e =>
    simp only [run,common,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨o,g⟩,rfl⟩,a⟩,b⟩ := ok
    intro A B C S h i l
    have f := ranges h i o g
    have cb : C < B := (show C < B ∧ _ from l).1
    obtain ⟨u,v,t⟩ := h.rear
    obtain ⟨c,w,q⟩ := h.front cb
    exact E_layout h cb t q (eSound h f t (rearBound h f t a) q b)
  | top d p o =>
    simp only [run,common,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨j,g⟩,_⟩,a⟩,b⟩ := ok
    intro A B C S h i _
    have f := ranges h i j g
    obtain ⟨u,v,t⟩ := h.rear
    exact T_layout h t (tSound h f t (rearBound h f t a) b)
#print axioms run_ok
end
end G.Grid
