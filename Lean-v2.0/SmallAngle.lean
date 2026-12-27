import Arc
namespace G
noncomputable section
open Finset
open scoped Classical
variable {m C S s x y h R r : ℝ}

theorem equator (p : Params m C S) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : a^2+b^2=1) (hv : c^2+d^2=1)
    (cov : ∀ s x y h R r, SectionData m C S s x y h R r →
      s ≤ a*x+b*y ∨ s ≤ -c*x+d*y) : Direct m C S := by
  refine ⟨{vec a b 0,vec a (-b) 0,vec (-c) d 0,vec (-c) (-d) 0},⟨card_le_four,?_⟩,?_⟩
  · intro v h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp <;>
      rw [norm3] <;> simp [vec,hu,hv]
  intro v t data _
  have hit : t ≤ a*v 0+b*|v 1| ∨ t ≤ -c*v 0+d*|v 1| := by
    rcases le_or_gt t 0 with ht | ht
    · cases le_total 0 (v 0) with
      | inl z => exact .inl (ht.trans (by positivity))
      | inr z => exact .inr (ht.trans (add_nonneg (mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.mpr hc) z) (by positivity)))
    apply cov t (v 0) |v 1| |v 2| (Real.sqrt (v 0^2+v 1^2)) (rad t)
    refine ⟨p,ht,data.2.1,abs_nonneg _,abs_nonneg _,Real.sqrt_nonneg _,rad_pos _,?_,?_,rad_sq _,data.2.2 ht⟩
    · rw [Real.sq_sqrt (by positivity),sq_abs]
    rw [Real.sq_sqrt (by positivity),sq_abs,← norm3,rad_sq,data.1]
  simp only [Hits,exists_mem_insert]
  simp [inner3,vec]
  rcases le_total 0 (v 1) with z | z
  · rw [abs_of_nonneg z] at hit
    rcases hit with t | t
    · exact .inl (by linarith)
    exact .inr (.inr (.inl (by linarith)))
  rw [abs_of_nonpos z] at hit
  rcases hit with t | t
  · exact .inr (.inl (by linarith))
  exact .inr (.inr (.inr (by linarith)))

theorem halfPair {a b : ℝ} (u : 0 ≤ b) (h : a^2+b^2=1) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p^2+q^2=1 ∧ p^2-q^2=a ∧ 2*p*q=b := by
  let p := Real.sqrt ((1+a)/2)
  let q := Real.sqrt ((1-a)/2)
  have pp : p^2=(1+a)/2 := Real.sq_sqrt (by nlinarith [sq_nonneg b])
  have qq : q^2=(1-a)/2 := Real.sq_sqrt (by nlinarith [sq_nonneg b])
  have p0 : 0 ≤ p := Real.sqrt_nonneg _
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨p,q,p0,q0,by linarith,by linarith,?_⟩
  apply (sq_eq_sq₀ (by positivity) u).mp
  rw [mul_pow,mul_pow,pp,qq]
  linarith

theorem twice {p q A B : ℝ} (h : p^2+q^2=1) (i : p^2-q^2=A) (j : 2*p*q=B)
    (x y : ℝ) : 2*(p*x+q*y)^2 = x^2+y^2+A*(x^2-y^2)+2*B*x*y := by
  linear_combination (x^2+y^2)*h+(x^2-y^2)*i+2*x*y*j

def SmallAngle := ∀ m C S, Params m C S → 1 ≤ m → Direct m C S
set_option maxHeartbeats 800000 in
theorem smallProof : SmallAngle := by
  intro m C S p hm
  obtain ⟨hc,hs,_⟩ := smallBound p hm
  obtain ⟨a,b,ha,hb,hu,hi,hj⟩ := halfPair p.s p.unit
  have rt := rad_pos 1
  have eq : rad 1 ^ 2 = 2 := by norm_num [rad_sq]
  have sc : 0 ≤ S-C := by linarith
  apply equator p ha hb (show 0 ≤ (S-C)/rad 1 by positivity)
    (show 0 ≤ (S+C)/rad 1 from div_nonneg (add_nonneg p.s p.c) rt.le) hu
  · rw [div_pow,div_pow,eq]
    linarith [p.unit]
  intro s x y h R r d
  have hy := d.y0
  have ry := d.xy
  have right : rad 1*s ≤ (C-S)*x+(S+C)*y → s ≤ -((S-C)/rad 1)*x+(S+C)/rad 1*y := by
    intro g
    field_simp
    linarith
  rcases le_total x 0 with hx | hx
  · exact .inr (right (backArc d hm hx))
  have t := smallFront d hm hx
  rcases le_total x (82/100*C*y) with cut | cut
  · right
    apply right
    obtain ⟨lo,up⟩ := midArc hc hs p.c hx hy d.R0 ry p.unit cut
    apply (sq_le_sq₀ (mul_nonneg rt.le d.pos.le) lo).mp
    rw [mul_pow,eq]
    exact t.trans up
  left
  have z := frontArc hc hs p.c hx hy d.R0 ry cut
  apply (sq_le_sq₀ d.pos.le (by positivity)).mp
  linarith [twice hu hi hj x y]
#print axioms smallProof
end
end G

