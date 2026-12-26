import SmallAngle
namespace G
noncomputable section
variable {m C S s x y h R r : ℝ}
set_option maxHeartbeats 1100000
theorem nearSlope (d : SectionData m C S s x y h R r) (hm : ct 4770 ≤ m) :
    S*h ≤ C*x+80/100-60/100*s := by
  have hh : 4/5 ≤ m := le_trans (by norm_num [ct,co,si]) hm
  have t := (slope (by norm_num : (0:ℝ) ≤ 4/5) hh d.pos.le).trans
    (show (m*s-1)/rad m ≤ C*x-S*h by rw [div_le_iff₀ (rad_pos _),mul_comm _ (rad m)]; exact d.hit)
  have rp := rad_pos (4/5)
  have rq := rad_sq (4/5)
  have a : 5/4 ≤ rad (4/5) := by nlinarith
  have b : rad (4/5) ≤ 4/3 := by nlinarith
  have u : 60/100*s-80/100 ≤ (4/5*s-1)/rad (4/5) := by
    rw [le_div_iff₀ rp]
    nlinarith [d.pos]
  linarith

theorem nearWidth (d : SectionData m C S s x y h R r) (hm : ct 4770 ≤ m) (hu : m ≤ 1)
    (hc : C ≤ 175/1000) (hs : 98/100 < S) :
    (x ≤ 0 → 2*s^2 ≤ R^2+C*x*R) ∧ 2*s^2*S^2 ≤ R^2 := by
  have H := d.h0
  have X : x ≤ R := by nlinarith [d.xy,d.R0,sq_nonneg y]
  have cp := d.p.c
  have T := d.ht
  have V := d.rs
  have sp := d.pos
  have su := d.le.trans hu
  have R0 := d.R0
  have r0 := d.r0
  have r1 : 1 ≤ r := by nlinarith
  have ps : 0 < S := by linarith
  have rR : R ≤ r := by nlinarith
  have hW := halfWidth d
  have L := nearSlope d hm
  have cc := d.p.unit
  constructor
  · intro hx
    have cx := mul_nonpos_of_nonneg_of_nonpos cp hx
    have hh : h ≤ S*r := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh H,mul_le_mul_of_nonpos_left rR cx]
  by_contra! fail
  have ss : S^2 ≤ 1 := by nlinarith
  have g : R^2 < 2*s^2 := fail.trans_le (by nlinarith [mul_le_mul_of_nonneg_left ss (sq_nonneg s)])
  have rs : R ≤ 142/100*s := by nlinarith
  have cx : C*x ≤ 25/100*s := by
    linarith [mul_le_mul_of_nonneg_left (X.trans rs) cp,mul_le_mul_of_nonneg_right hc sp.le]
  have hh : h ≤ 82/100-35/100*s := by nlinarith
  have si : 1/2 ≤ s := by
    by_contra! e
    have : h ≤ 82/100 := by linarith
    nlinarith
  have hi : h + C*r ≤ S^3*r := by
    have t : S^3 ≥ (98/100)^3 := pow_le_pow_left₀ (by norm_num) hs.le 3
    linarith [mul_le_mul_of_nonneg_right hc r0.le,mul_le_mul_of_nonneg_right t r0.le]
  have diff : S^2*(1-s^2) < h^2 - (C*r)^2 := by
    linarith only [fail,T,V,congrArg (fun z => z*r^2) cc,congrArg (fun z => S^2*z) V]
  have cr : C*r < h := by
    have z : 0 ≤ S^2*(1-s^2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    nlinarith only [z,diff,H,mul_nonneg cp r0.le]
  have br : R ≤ S*r := by
    apply (sq_le_sq₀ R0 (mul_nonneg ps.le r0.le)).mp
    rw [mul_pow]
    linarith [pow_le_pow_left₀ (mul_nonneg cp r0.le) cr.le 2,congrArg (fun z => z*r^2) cc]
  have bound : S*r*(h-C*r) ≤ 1-s^2 := by
    linarith [mul_le_mul_of_nonneg_left (X.trans br) (mul_nonneg cp r0.le)]
  linarith only [diff,mul_le_mul_of_nonneg_left bound (sq_nonneg S),
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr cr.le)]

theorem nearMid {B k : ℝ} (hk : k = C/3) (cp : 0 ≤ C) (sp : 0 ≤ S)
    (cc : C^2+S^2=1) (bp : 0 < B) (bb : k^2+B^2=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (cut : B*x ≤ k*y) :
    k*(x^2+y^2) ≤ C*(y^2-x^2)-2*S*x*y := by
  have kp : 0 ≤ k := by linarith
  have l : S*B ≤ B^2-2*k^2 := by
    subst k
    nlinarith [sq_nonneg (S-B)]
  have u : S*B*x*y ≤ S*k*y^2 := by linarith [mul_le_mul_of_nonneg_left cut (mul_nonneg sp hy)]
  have v := pow_le_pow_left₀ (mul_nonneg bp.le hx) cut 2
  have t : C = 3*k := by linarith
  rw [t]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos bp)
  linarith only [mul_le_mul_of_nonneg_left v kp,mul_le_mul_of_nonneg_left u bp.le,
    mul_le_mul_of_nonneg_right l (mul_nonneg kp (sq_nonneg y))]

theorem nearProof : NearAxis := by
  intro m C S p hm hu hcap
  have hc : C ≤ 175/1000 := hcap.trans (by norm_num [co])
  have hs : 98/100 < S := by nlinarith [p.c,p.unit,p.s]
  obtain ⟨c,d,c0,d0,hv,hi,hj⟩ := halfPair p.s (show (-C)^2+S^2=1 by simpa using p.unit)
  let k := C/3
  let B := Real.sqrt (1-k^2)
  have hk : k = C/3 := rfl
  have kp : 0 ≤ k := by linarith [p.c]
  have bk : 0 < 1-k^2 := by nlinarith
  have bp : 0 < B := Real.sqrt_pos.mpr bk
  have bb : k^2+B^2=1 := by unfold B; rw [Real.sq_sqrt bk.le]; ring
  obtain ⟨a,b,a0,b0,h1,h2,h3⟩ := halfPair bp.le bb
  apply equator p a0 b0 c0 d0 h1 hv
  intro s x y h R r data
  obtain ⟨neg,all⟩ := nearWidth data hm hu hc hs
  have hy := data.y0
  have eq := data.xy
  have back : 2*(-c*x+d*y)^2 = R^2+C*(y^2-x^2)-2*S*x*y := by
    linarith only [eq,twice hv hi hj (-x) y]
  rcases le_total x 0 with hx | hx
  · right
    apply (sq_le_sq₀ data.pos.le (add_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr c0) hx) (mul_nonneg d0 hy))).mp
    have e : -x ≤ R := by nlinarith [data.R0,sq_nonneg y]
    linarith only [neg hx,back,mul_le_mul_of_nonpos_left e (mul_nonpos_of_nonneg_of_nonpos p.c hx),
      mul_nonneg p.c (sq_nonneg y),mul_nonpos_of_nonpos_of_nonneg hx (mul_nonneg p.s hy)]
  have wide : 2*s^2 ≤ R^2+k*R^2 := by
    have t : 1 ≤ (1+k)*S^2 := by
      have z : 3*C ≤ S^2 := by nlinarith
      linarith [p.unit,mul_le_mul_of_nonneg_right z kp,congrArg (fun q => q*C) hk]
    linarith only [mul_le_mul_of_nonneg_left all (show 0 ≤ 1+k by positivity),
      mul_le_mul_of_nonneg_left t (sq_nonneg s)]
  rcases le_total (k*y) (B*x) with cut | cut
  · left
    apply (sq_le_sq₀ data.pos.le (by positivity)).mp
    rw [eq] at wide
    linarith only [wide,twice h1 h2 h3 x y,mul_le_mul_of_nonneg_right cut hy]
  right
  have hxy : x ≤ y := by
    have kb : k ≤ B := by nlinarith
    nlinarith
  have cd : c ≤ d := by nlinarith [p.c]
  have pos : 0 ≤ -c*x+d*y := by nlinarith
  apply (sq_le_sq₀ data.pos.le pos).mp
  rw [eq] at wide back
  linarith only [wide,back,nearMid hk p.c p.s p.unit bp bb hx hy cut]
#print axioms nearProof
end
end G
