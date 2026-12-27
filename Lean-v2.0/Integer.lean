import Chords
namespace G
structure Q where
  x : ℤ
  y : ℤ
  z : ℤ
  d : ℤ
  t : ℤ
def K : ℤ := 1000000000000
def dot (p q : Q) := p.x*q.x+p.y*q.y+p.z*q.z
def chordOK (p q : Q) : Bool :=
  decide (0 < p.d ∧ 0 < q.d ∧ 0 ≤ p.t ∧ 0 ≤ q.t ∧
    dot p p ≤ p.d^2+p.t^2 ∧ dot q q ≤ q.d^2+q.t^2 ∧ dot p q ≤ p.d*q.d+p.t*q.t)
def thirdOK (p q : Q) := decide (dot p q+p.t*q.t < p.d*q.d)
def short (b : ℤ) (p : Q) := decide (0 < p.d ∧ b^2*dot p p ≤ K^2*p.d^2)
def onLine (p q w : Q) (a b : ℤ) : Bool :=
  let eq := fun (f : Q → ℤ) => (b-a)*f p*q.d*w.d+a*f q*p.d*w.d=b*f w*p.d*q.d
  decide (0 < p.d ∧ 0 < q.d ∧ 0 < w.d ∧ 0 ≤ a ∧ a ≤ b ∧ 0 < b ∧
    eq Q.x ∧ eq Q.y ∧ eq Q.z)

noncomputable section
def val (a : ℤ) : ℝ := a/(K:ℝ)
theorem kp : (0:ℝ) < K := by norm_num [K]
theorem vpos {n : ℤ} (h : 0 ≤ n) : 0 ≤ val n :=
  div_nonneg (by exact_mod_cast h) kp.le
def Q.pt (p : Q) := vec (p.x/p.d) (p.y/p.d) (p.z/p.d)
def Q.ht (p : Q) : ℝ := p.t/p.d
theorem dpos {p : Q} (h : 0 < p.d) : (0:ℝ) < p.d := by exact_mod_cast h
theorem qdot {p q : Q} (hp : 0 < p.d) (hq : 0 < q.d) :
    inner ℝ p.pt q.pt = (dot p q:ℝ)/(p.d*q.d) := by
  have := dpos hp
  have := dpos hq
  simp [Q.pt,inner3,vec,dot]
  field_simp
theorem qnorm {p : Q} (hp : 0 < p.d) : ‖p.pt‖^2 = (dot p p:ℝ)/((p.d:ℝ)^2) := by
  rw [← real_inner_self_eq_norm_sq,qdot hp hp,sq]
variable {p q w : Q} {a b : ℤ}
set_option maxHeartbeats 800000
theorem chord_ok (h : chordOK p q) : CapChord p.pt q.pt p.ht q.ht := by
  obtain ⟨u,v,i,j,k,l,m⟩ := of_decide_eq_true h
  have P := dpos u
  have Q' := dpos v
  unfold CapChord Q.ht
  rw [qnorm u,qnorm v,qdot u v]
  refine ⟨div_nonneg (by exact_mod_cast i) P.le,div_nonneg (by exact_mod_cast j) Q'.le,?_,?_,?_⟩
  · field_simp; exact_mod_cast k
  · field_simp; exact_mod_cast l
  field_simp
  exact_mod_cast m

theorem third_ok (u : 0 < p.d) (v : 0 < q.d) (h : thirdOK p q) :
    inner ℝ p.pt q.pt+p.ht*q.ht < 1 := by
  have P := dpos u
  have Q' := dpos v
  rw [qdot u v]
  unfold Q.ht
  field_simp
  exact_mod_cast of_decide_eq_true h

theorem short_ok {r : ℝ} {X : Space} (h : X ∈ segment ℝ p.pt q.pt)
    (hp : short b p) (hq : short b q) (hr : 0 ≤ r) (e : 1 < r^2*‖X‖^2) : val b < r := by
  have key (Y : Q) (hy : short b Y) : (val b)^2 * ‖Y.pt‖^2 ≤ 1 := by
    obtain ⟨u,v⟩ := of_decide_eq_true hy
    have := dpos u
    have := kp
    rw [qnorm u,val]
    field_simp
    exact_mod_cast v
  by_contra! gt
  exact e.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr gt 2)
    (sq_nonneg _)).trans (normCut h (key p hp) (key q hq)))

theorem onLine_ok (h : onLine p q w a b) :
    (0:ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ 1 ∧
    (1-(a:ℝ)/b) • p.pt + ((a:ℝ)/b) • q.pt = w.pt := by
  obtain ⟨hp,hq,hw,ha,hb,hb',x,y,z⟩ := of_decide_eq_true h
  have pp := dpos hp
  have pq := dpos hq
  have pw := dpos hw
  have pb : (0:ℝ) < b := by exact_mod_cast hb'
  refine ⟨div_nonneg (by exact_mod_cast ha) pb.le,(div_le_iff₀ pb).mpr (by simpa using
    (show (a:ℝ) ≤ b by exact_mod_cast hb)),?_⟩
  have key (f : Q → ℤ) (g : (b-a)*f p*q.d*w.d+a*f q*p.d*w.d=b*f w*p.d*q.d) :
      (1-(a:ℝ)/b)*(f p/p.d)+(a:ℝ)/b*(f q/q.d)=(f w:ℝ)/w.d := by
    have e : ((b:ℝ)-a)*f p*q.d*w.d+a*f q*(p.d:ℝ)*w.d=(b:ℝ)*f w*p.d*q.d := by
      exact_mod_cast g
    field_simp
    linarith only [e]
  ext i; fin_cases i <;> simp [Q.pt,vec]
  · exact key Q.x x
  · exact key Q.y y
  exact key Q.z z
end
end G
