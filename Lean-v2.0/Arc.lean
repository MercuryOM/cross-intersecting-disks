import Widths
namespace G
noncomputable section
variable {m C S s x y h R r : ℝ}
set_option maxHeartbeats 1200000

theorem frontArc (hc : C ≤ 58/100) (hs : 81/100 ≤ S) (cp : 0 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : 0 ≤ R) (he : R^2=x^2+y^2)
    (cut : 82/100*C*y ≤ x) : C*x*R ≤ C*(x^2-y^2)+2*S*x*y := by
  have sx : 0 ≤ S-C := by linarith
  have sp : 0 ≤ S := by linarith
  have k : 1 ≤ 2*S*(82/100)^2*C+2*(S-C)*(82/100) := by
    linarith [mul_le_mul_of_nonneg_right hs cp]
  have aux : C*y^2 ≤ 2*S*x^2 + 2*(S-C)*x*y := by
    have u := mul_le_mul_of_nonneg_right k (show 0 ≤ C*y^2 by positivity)
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cut 2) sp
    have w := mul_le_mul_of_nonneg_right cut (mul_nonneg sx hy)
    linarith only [u,v,w]
  have xy : x ≤ R := by nlinarith [sq_nonneg y]
  have yr : y ≤ R := by nlinarith [sq_nonneg x]
  rcases (add_nonneg hx hy).eq_or_lt with g | g
  · rw [show x=0 by linarith,show y=0 by linarith]; norm_num
  have t : (R-x)*(x+y) ≤ y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr yr)]
  apply le_of_mul_le_mul_right _ g
  linarith only [mul_le_mul_of_nonneg_right t (mul_nonneg cp hx),mul_le_mul_of_nonneg_right aux hy]

theorem midArc (hc : C ≤ 58/100) (hs : 81/100 ≤ S) (cp : 0 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : 0 ≤ R) (he : R^2=x^2+y^2) (cc : C^2+S^2=1)
    (cut : x ≤ 82/100*C*y) :
    0 ≤ (C-S)*x+(S+C)*y ∧ R^2+C*x*R ≤ ((C-S)*x+(S+C)*y)^2 := by
  have sp : 0 ≤ S := by linarith
  have xy : x ≤ y := by nlinarith
  constructor
  · nlinarith
  have rr : R ≤ 111/100*y := by
    have t : x ≤ 48/100*y := by nlinarith
    nlinarith
  have sx : 0 ≤ S^2-C^2 := by nlinarith
  have sl : 1-56/100*C^2 ≤ S := by nlinarith
  have kl : 0 ≤ 1-(82/100*C)^2 := by nlinarith
  have k : 111/100*(82/100)*C ≤ 2*S*(1-(82/100*C)^2)-2*(82/100)*(S^2-C^2) := by
    nlinarith only [cc,mul_le_mul_of_nonneg_right sl kl,sq_nonneg (C-56/100),sq_nonneg (C^2)]
  have u := mul_le_mul_of_nonneg_right k (show 0 ≤ C*y^2 by positivity)
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx cut 2) (mul_nonneg cp sp)
  have w := mul_le_mul_of_nonneg_right cut (mul_nonneg sx hy)
  have z := mul_le_mul_of_nonneg_left (mul_le_mul cut rr hR (by positivity)) cp
  linarith only [u,v,w,z,he,congrArg (fun z => z*(x^2+y^2)) cc]

theorem backArc (d : SectionData m C S s x y h R r) (hm : 1 ≤ m) (hx : x ≤ 0) :
    rad 1*s ≤ (C-S)*x+(S+C)*y := by
  obtain ⟨hc,hs,hc2⟩ := smallBound d.p hm
  have cp := d.p.c
  have sp : 0 ≤ S := by linarith
  have hy := d.y0
  have g := lowWidth d hm
  have k : 1 ≤ rad 1*S := by
    have : 14/10 ≤ rad 1 := by nlinarith [rad_pos 1,rad_sq 1]
    nlinarith
  have u : 0 ≤ s - rad 1*C*x := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (rad_pos 1).le cp) hx,d.pos]
  have l : s - rad 1*C*x + h ≤ 1 := by linarith [mul_le_mul_of_nonneg_right k d.h0]
  have a : (s-rad 1*C*x)^2+h^2 ≤ 1 := by
    nlinarith only [pow_le_pow_left₀ (add_nonneg u d.h0) l 2,mul_nonneg u d.h0]
  have b : (rad 1*s-C*x)^2 ≤ S^2*x^2+y^2 := by
    linarith only [a,d.xy,d.ht,d.rs,congrArg (fun z => z*x^2) d.p.unit,
      congrArg (fun z => z*(s^2-C^2*x^2)) (rad_sq 1)]
  have c : 1 ≤ S+C := by nlinarith [d.p.unit]
  have m1 : 0 ≤ -S*x := by nlinarith
  have m2 : y ≤ (S+C)*y := by nlinarith
  have q : rad 1*s-C*x ≤ -S*x+(S+C)*y := by
    have w : S^2*x^2+y^2 ≤ (-S*x+(S+C)*y)^2 := by
      nlinarith only [pow_le_pow_left₀ hy m2 2,mul_nonneg m1 (hy.trans m2)]
    nlinarith only [b,w,m1,hy,m2]
  linarith
end
end G
