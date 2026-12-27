import Equatorial
import Spatial
namespace G
noncomputable section
open Finset
open scoped Classical
variable {A B C S u v c w : ℝ}
set_option maxHeartbeats 1400000
theorem fourSites (h : Base A B C S) (p : Rear A B C S u v) (f g : ℝ)
    (cp : 0 < c) (fp : 0 ≤ f) (gp : 0 ≤ g) (fg : f=0 ∨ g=0) (cw : c^2+f^2+g^2=1)
    (ob : ∀ t x y z, Miss A B C S u v t x y z → c*x+f*y+g*z < t → False) :
    Direct (B/A) C S := by
  refine ⟨{vec c f g,vec c (-f) (-g),vec (-u) v 0,vec (-u) (-v) 0},⟨card_le_four,?_⟩,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp <;>
      rw [norm3] <;> simp [vec,cw,p.uv]
  intro X t d _
  by_contra miss
  simp [Hits,inner3,vec] at miss
  obtain ⟨l,r,a,b⟩ := miss
  have front : c*X 0+f*|X 1|+g*|X 2| < t := by
    rcases fg with e|e
    · subst f; rcases le_total 0 (X 2) with i|i
      · rw [abs_of_nonneg i]; linarith
      rw [abs_of_nonpos i]; linarith
    subst g; rcases le_total 0 (X 1) with i|i
    · rw [abs_of_nonneg i]; linarith
    rw [abs_of_nonpos i]; linarith
  have rear : v*|X 1| < t+u*X 0 := by
    rcases le_total 0 (X 1) with i|i
    · rw [abs_of_nonneg i]; linarith
    rw [abs_of_nonpos i]; linarith
  have vp := p.vp
  have up := p.up
  have pa := h.a
  have pos : 0 < t := by
    rcases le_total 0 (X 0) with i|i
    · exact lt_of_le_of_lt (by positivity) front
    linarith [mul_nonpos_of_nonneg_of_nonpos up.le i,show 0 ≤ v*|X 1| by positivity]
  apply ob (t*A) (X 0*A) (|X 1| * A) (|X 2| * A)
  · refine ⟨by positivity,(le_div_iff₀ pa).mp d.2.1,by positivity,by positivity,?_,?_,?_⟩
    · have e := d.1
      rw [norm3] at e
      rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs]
      linear_combination A^2*e
    · linarith only [mul_le_mul_of_nonneg_right (h.hit d pos) pa.le]
    linarith only [mul_lt_mul_of_pos_right rear pa]
  linarith only [mul_lt_mul_of_pos_right front pa]

theorem E_layout (h : Base A B C S) (e : C < B) (p : Rear A B C S u v) (q : Front A B C S c w)
    (d : Etest A B C S u v c w) : Direct (B/A) C S := by
  apply fourSites h p w 0 q.cp q.wp.le le_rfl (.inr rfl) (by simpa using q.cw)
  intro t x y z m a
  exact east h e p q d m (by linarith)

theorem T_layout (h : Base A B C S) (p : Rear A B C S u v)
    (d : Ttest A B C S u v) : Direct (B/A) C S := by
  obtain ⟨g,L,gp,lp,i,j,t1,t2⟩ := d
  have pa := h.a; have pb := h.b; have vp := p.vp; have up := p.up
  have k0 : k B = A^2-B^2 := by unfold k; linarith [h.ab]
  rw [k0] at i
  let r := A*v-B*u
  have rp : 0 < r := by
    apply pos_of_mul_pos_right _ pa.le
    unfold r
    linarith only [i,show 0 < B^2*v*g^2 by positivity,show 0 < A*B*u by positivity,
      show 0 < B^2*v by positivity]
  have sqr : r^2=B^2+(B*v*g)^2 := by
    unfold r; linear_combination B^2*p.uv-v*i
  have id : (B/r)^2+0^2+(B*v*g/r)^2=1 := by
    rw [zero_pow (by decide : 2 ≠ 0),add_zero,div_pow,div_pow,← add_div,sqr,div_self (by positivity)]
  apply fourSites h p 0 _ (by positivity : 0 < B/r) le_rfl (by positivity) (.inl rfl) id
  intro t x y z m a
  apply spaceLine h p gp lp j t1 t2 m
  field_simp at a
  change B*(x+v*g*z)<r*t
  linarith
#print axioms E_layout
#print axioms T_layout
end
end G
