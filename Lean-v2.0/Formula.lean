import Domain
import Chords
namespace G
noncomputable section
def k (B : ℝ) := 1-2*B^2
def D (A B C S : ℝ) := k B*C+2*A*B*S
def F (A B C S : ℝ) := 2*A*B*S-k B*C
structure Rear (A B C S u v : ℝ) : Prop where
  up : 0 < u
  vp : 0 < v
  uv : u^2+v^2=1
  branch : (k B ≤ C ∧ u=A*S-B*C ∧ v=A*C+B*S) ∨
    (C ≤ k B ∧ u*D A B C S=B)

structure Front (A B C S c w : ℝ) : Prop where
  cp : 0 < c
  wp : 0 < w
  cw : c^2+w^2=1
  val : c*F A B C S=B

def slopeE (u v c w : ℝ) := (c+u)/(v+w)
def M (u v c w : ℝ) := (v-w)/(c*v+u*w)
def Etest (A B C S u v c w : ℝ) :=
  (B*slopeE u v c w)^2+((k B+C*B*M u v c w)/S)^2 ≤ A^2
def Ttest (A B C S u v : ℝ) :=
  ∃ g L : ℝ, 0 < g ∧ 0 ≤ L ∧
    B^2*v*g^2+2*A*B*u=k B*v ∧ L*(B*v+A*u)=B*g ∧
    A^2*(1+(v*L)^2) ≤ (S+(C+B*u)*L)^2 ∧
    A*C*v+k B*(1+g^2) ≤ 2*A*S*g+A*C*v*g^2+C*u*B*(1+g^2)

variable {A B C S u v c w : ℝ}
set_option maxHeartbeats 1200000
theorem Base.k0 (h : Base A B C S) : 0 ≤ k B := by unfold k; nlinarith [h.ab,h.ba,h.b]
theorem Base.kunit (h : Base A B C S) : (k B)^2+(2*A*B)^2=1 := by
  unfold k; linear_combination 4*B^2*h.ab
theorem Base.dunit (h : Base A B C S) : D A B C S ^ 2+(k B*S-2*A*B*C)^2=1 := by
  unfold D
  linear_combination (C^2+S^2)*h.kunit+h.cs
theorem Base.funit (h : Base A B C S) : F A B C S ^ 2+(k B*S+2*A*B*C)^2=1 := by
  unfold F
  linear_combination (C^2+S^2)*h.kunit+h.cs
theorem Base.dp (h : Base A B C S) : 0 < D A B C S := by
  have := h.a; have := h.b; have := h.c; have := h.k0; have := h.s0
  unfold D; positivity

theorem Base.rear (h : Base A B C S) : ∃ u v, Rear A B C S u v := by
  have pa := h.a
  have pb := h.b
  have pc := h.c
  have ps := h.s0
  rcases le_total (k B) C with a|a
  · refine ⟨A*S-B*C,A*C+B*S,sub_pos.mpr ?_,by positivity,?_,.inl ⟨a,rfl,rfl⟩⟩
    · exact by rw [mul_comm B]; exact mul_lt_mul h.cl h.sp.le pb pa.le
    linear_combination (C^2+S^2)*h.ab+h.cs
  have z : B < D A B C S := by
    have y : 2*A*B ≤ S := by nlinarith [h.kunit,h.cs]
    have u' : k B*S-2*A*B*C ≤ k B := by
      nlinarith [show 0 ≤ 2*A*B*C by positivity,h.k0,show S ≤ 1 by nlinarith [h.cs]]
    have t : 0 ≤ k B*S-2*A*B*C := by nlinarith
    have i : B^2 < (2*A*B)^2 := by
      have : B < 2*A*B := by nlinarith [show 1/2 < A by nlinarith [h.ba,h.ab]]
      nlinarith
    nlinarith [h.dp,h.dunit,h.kunit,pow_le_pow_left₀ t u' 2]
  let u := B/D A B C S
  have pd := h.dp
  have up : 0 < u := by unfold u; positivity
  have ul : u < 1 := (div_lt_iff₀ pd).mpr (by linarith)
  have l : 0 < 1-u^2 := by nlinarith
  exact ⟨u,_,up,Real.sqrt_pos.mpr l,by rw [Real.sq_sqrt l.le]; ring,
    .inr ⟨a,div_mul_cancel₀ _ pd.ne'⟩⟩

theorem Base.front (h : Base A B C S) (e : C < B) : ∃ c w, Front A B C S c w := by
  have ba := h.ba
  have pb := h.b
  have pa := h.a
  have ps : A < S := by nlinarith [h.cs,h.ab,h.s,h.c]
  have f : B < F A B C S := by
    unfold F
    linarith only [mul_lt_mul_of_pos_left ps (show 0 < 2*A*B by positivity),
      mul_le_mul_of_nonneg_left e.le h.k0,show 2*A*B*A-k B*B=B by
        unfold k; linear_combination 2*B*h.ab]
  let c := B/F A B C S
  have pf := pb.trans f
  have cp : 0 < c := by unfold c; positivity
  have cl : c < 1 := (div_lt_iff₀ pf).mpr (by linarith)
  have l : 0 < 1-c^2 := by nlinarith
  exact ⟨c,_,cp,Real.sqrt_pos.mpr l,by rw [Real.sq_sqrt l.le]; ring,div_mul_cancel₀ _ pf.ne'⟩

theorem orderUW (h : Base A B C S) (p : Rear A B C S u v) (q : Front A B C S c w) :
    u ≤ c ∧ w ≤ v := by
  have cu : u ≤ c := by
    rcases p.branch with ⟨le,rfl',_⟩|⟨_,d⟩
    · have g : S ≤ 2*A*B := by nlinarith [h.cs,h.kunit,h.a,h.b,h.k0,show 0 < 2*A*B from by have := h.a; have := h.b; positivity]
      have l : u ≤ B := by
        linarith only [rfl',mul_le_mul_of_nonneg_left g h.a.le,mul_le_mul_of_nonneg_left le h.b.le,
          show A*(2*A*B)-B*k B=B by unfold k; linear_combination 2*B*h.ab]
      have g' : F A B C S ≤ 1 := by nlinarith [h.funit,sq_nonneg (k B*S+2*A*B*C)]
      exact l.trans (by nlinarith [q.val,q.cp])
    apply le_of_mul_le_mul_right _ h.dp
    have : F A B C S ≤ D A B C S := by unfold F D; nlinarith [h.k0,h.c]
    linarith [q.val,mul_le_mul_of_nonneg_left this q.cp.le]
  exact ⟨cu,by nlinarith [p.uv,q.cw,p.up,p.vp]⟩
theorem kink (p : Rear A B C S u v) (q : Front A B C S c w) :
    M u v c w = v*slopeE u v c w-u ∧ M u v c w=c-w*slopeE u v c w := by
  have := p.up; have := p.vp; have := q.cp; have := q.wp
  unfold M slopeE
  constructor <;> field_simp <;> linear_combination w^2*p.uv-v^2*q.cw
end
end G
