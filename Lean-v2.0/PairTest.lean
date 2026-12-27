import Integer
import Domain
namespace G
structure Box where
  b : ℤ
  a : ℤ
  l : ℤ
  u : ℤ
  r : ℤ
  v : ℤ
  e : ℤ
def Box.ok (d : Box) : Bool := decide (0 ≤ d.b ∧ 0 ≤ d.a ∧ K^2 ≤ d.b^2+d.a^2 ∧
  d.l*1001444 ≤ d.b*998556-d.a*76000 ∧ 0 ≤ d.r ∧ K^2 ≤ 3*d.r^2 ∧
  K^2-2*d.b^2 ≤ d.r^2 ∧ d.l^2+d.u^2 ≤ K^2 ∧ d.r^2+d.v^2 ≤ K^2 ∧
  (d.e=1 ∨ d.e= -1))
def Box.test (d : Box) (p : Q) : Bool :=
  decide (0 < p.d ∧ 0 ≤ d.e*p.z ∧
    d.l*p.x-d.u*d.e*p.z+d.a*p.t < p.d*d.b ∧
    d.r*p.x-d.v*d.e*p.z+d.a*p.t < p.d*d.b)
def Box.limit (d : Box) (lo : ℤ) (x y u v : Q) : Bool :=
  decide (d.b ≤ lo) || (short d.b x && short d.b y) || (short d.b u && short d.b v)

noncomputable section
variable {A B C S : ℝ} {d : Box} {lo : ℤ} {x y u v : Q} {X R : Space}
set_option maxHeartbeats 1000000
theorem val_mono {i j : ℤ} (e : i ≤ j) : val i ≤ val j :=
  div_le_div_of_nonneg_right (by exact_mod_cast e) kp.le
theorem bound_ok (h : Band A B C S) (low : val lo ≤ B)
    (sx : X ∈ segment ℝ x.pt y.pt) (sr : R ∈ segment ℝ u.pt v.pt)
    (nx : 1 < B^2*‖X‖^2) (nr : 1 < B^2*‖R‖^2)
    (w : d.limit lo x y u v) : val d.b ≤ B := by
  simp only [Box.limit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at w
  rcases w with (f|⟨l,r⟩)|⟨l,r⟩
  · exact (val_mono f).trans low
  · exact (short_ok sx l r h.b.le nx).le
  exact (short_ok sr l r h.b.le nr).le

theorem Box.bounds (h : Band A B C S) (k : d.ok) (low : val d.b ≤ B) :
    A ≤ val d.a ∧ val d.l ≤ C ∧ C ≤ val d.r ∧
    val d.l ^ 2+val d.u ^ 2 ≤ 1 ∧ val d.r ^ 2+val d.v ^ 2 ≤ 1 ∧
    ((d.e:ℝ)=1 ∨ (d.e:ℝ)= -1) := by
  obtain ⟨b,a,m,l,r,c,f,u,v,e⟩ := of_decide_eq_true k
  have := kp
  have t := pow_le_pow_left₀ (vpos b) low 2
  have j : 1 ≤ val d.b ^ 2+val d.a ^ 2 := by
    unfold val; field_simp; exact_mod_cast m
  have aa : A ≤ val d.a := by nlinarith [h.ab,vpos a]
  refine ⟨aa,le_trans ?_ h.close,?_,?_,?_,by exact_mod_cast e⟩
  · have g : val d.l ≤ val d.b*dc-val d.a*ds := by
      have i : (d.l:ℝ)*1001444 ≤ (d.b:ℝ)*998556-d.a*76000 := by exact_mod_cast l
      unfold val dc ds; field_simp; linarith only [i]
    unfold dc ds at *; linarith
  · apply (sq_le_sq₀ h.c (vpos r)).mp
    apply h.bound.trans
    apply max_le
    · unfold val; field_simp; exact_mod_cast c
    apply le_trans (show 1-2*B^2 ≤ 1-2*val d.b^2 by linarith)
    unfold val; field_simp; exact_mod_cast f
  · unfold val; field_simp; exact_mod_cast u
  unfold val; field_simp; exact_mod_cast v

theorem Box.pass (h : Band A B C S) (ok : d.ok) (low : val d.b ≤ B) (w : d.test x) :
    C*x.pt 0-S*((d.e:ℝ)*x.pt 2)+val d.a*x.ht < val d.b := by
  obtain ⟨_,l,r,u,v,_⟩ := Box.bounds h ok low
  obtain ⟨a,b,c,f⟩ := of_decide_eq_true w
  have := kp
  have := dpos a
  apply chordTest l r h.s u v h.cs
  · simp [Q.pt,vec]; rw [← mul_div_assoc]
    exact div_nonneg (by exact_mod_cast b) (dpos a).le
  · simp [Q.pt,vec,Q.ht,val]
    field_simp
    exact_mod_cast c
  simp [Q.pt,vec,Q.ht,val]
  field_simp
  exact_mod_cast f

theorem pair_ok (h : Band A B C S) (ok : d.ok) (low : val d.b ≤ B)
    (sx : X ∈ segment ℝ x.pt y.pt)
    (c : chordOK x y) (l : d.test x) (r : d.test y) : PairFail A B C S X := by
  obtain ⟨a,_,_,_,_,e⟩ := Box.bounds h ok low
  exact pairCut sx (chord_ok c) h.a.le a low h.s e (Box.pass h ok low l) (Box.pass h ok low r)
end
end G
