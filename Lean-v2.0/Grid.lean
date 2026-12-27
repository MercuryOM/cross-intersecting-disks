import Integer
namespace G.Grid
structure Cell where
  bl : ℤ
  bh : ℤ
  cl : ℤ
  ch : ℤ
structure Aux where
  al : ℤ
  ah : ℤ
  sl : ℤ
  sh : ℤ
  kl : ℤ
  kh : ℤ
structure Back where
  ul : ℤ
  uh : ℤ
  vl : ℤ
  vh : ℤ
structure East where
  fl : ℤ
  fh : ℤ
  wl : ℤ
  wh : ℤ
  hl : ℤ
  ml : ℤ
structure Top where
  gl : ℤ
  gh : ℤ
  ll : ℤ
  lh : ℤ
set_option maxHeartbeats 2400000
def baseD (r : Cell) (d : Aux) : Bool := decide (
  0 ≤ r.bl ∧
  0 ≤ r.cl ∧
  0 < d.al ∧
  0 < d.sl ∧
  0 < d.ah ∧
  0 < d.sh ∧
  0 ≤ d.kl ∧
  ((d.al^2)+(r.bh^2)) ≤ (1*K^2) ∧
  (1*K^2) ≤ ((d.ah^2)+(r.bl^2)) ∧
  ((d.sl^2)+(r.ch^2)) ≤ (1*K^2) ∧
  (1*K^2) ≤ ((d.sh^2)+(r.cl^2)) ∧
  (1*K^2) ≤ ((d.kh*K^1)+(2*(r.bl^2))))
theorem baseD_ok (r : Cell) (d : Aux) (ok : baseD r d) :
  0 ≤ (val r.bl) ∧
  0 ≤ (val r.cl) ∧
  0 < (val d.al) ∧
  0 < (val d.sl) ∧
  0 < (val d.ah) ∧
  0 < (val d.sh) ∧
  0 ≤ (val d.kl) ∧
  (((val d.al)^2)+((val r.bh)^2)) ≤ 1 ∧
  1 ≤ (((val d.ah)^2)+((val r.bl)^2)) ∧
  (((val d.sl)^2)+((val r.ch)^2)) ≤ 1 ∧
  1 ≤ (((val d.sh)^2)+((val r.cl)^2)) ∧
  1 ≤ ((val d.kh)+(2*((val r.bl)^2))) := by
  have hk := kp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := of_decide_eq_true ok
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have z : 0 ≤ (r.bl:ℝ) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 ≤ (r.cl:ℝ) := by exact_mod_cast h1
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (d.al:ℝ) := by exact_mod_cast h2
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (d.sl:ℝ) := by exact_mod_cast h3
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (d.ah:ℝ) := by exact_mod_cast h4
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (d.sh:ℝ) := by exact_mod_cast h5
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 ≤ (d.kl:ℝ) := by exact_mod_cast h6
    unfold val
    field_simp
    linarith only [z]
  · have z : (((d.al:ℝ)^2)+((r.bh:ℝ)^2)) ≤ (1*(K:ℝ)^2) := by exact_mod_cast h7
    unfold val
    field_simp
    linarith only [z]
  · have z : (1*(K:ℝ)^2) ≤ (((d.ah:ℝ)^2)+((r.bl:ℝ)^2)) := by exact_mod_cast h8
    unfold val
    field_simp
    linarith only [z]
  · have z : (((d.sl:ℝ)^2)+((r.ch:ℝ)^2)) ≤ (1*(K:ℝ)^2) := by exact_mod_cast h9
    unfold val
    field_simp
    linarith only [z]
  · have z : (1*(K:ℝ)^2) ≤ (((d.sh:ℝ)^2)+((r.cl:ℝ)^2)) := by exact_mod_cast h10
    unfold val
    field_simp
    linarith only [z]
  · have z : (1*(K:ℝ)^2) ≤ (((d.kh:ℝ)*(K:ℝ)^1)+(2*((r.bl:ℝ)^2))) := by exact_mod_cast h11
    unfold val
    field_simp
    linarith only [z]
def kpos (r : Cell) (d : Aux) : Bool := decide (
  ((d.kl*K^1)+(2*(r.bh^2))) ≤ (1*K^2))
theorem kpos_ok (r : Cell) (d : Aux) (ok : kpos r d) :
  ((val d.kl)+(2*((val r.bh)^2))) ≤ 1 := by
  have hk := kp
  have h0 := of_decide_eq_true ok
  · have z : (((d.kl:ℝ)*(K:ℝ)^1)+(2*((r.bh:ℝ)^2))) ≤ (1*(K:ℝ)^2) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
def kzero (d : Aux) : Bool := decide (
  d.kl ≤ 0)
theorem kzero_ok (d : Aux) (ok : kzero d) :
  (val d.kl) ≤ 0 := by
  have hk := kp
  have h0 := of_decide_eq_true ok
  · have z : (d.kl:ℝ) ≤ 0 := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
def outE (r : Cell) (d : Aux) : Bool := decide (
  (1000000000000*r.bh) < (631820499746*K^1) ∧
  (r.bh*998556) < ((d.al*76000)+(r.cl*1001444)))
theorem outE_ok (r : Cell) (d : Aux) (ok : outE r d) :
  (1000000000000*(val r.bh)) < 631820499746 ∧
  ((val r.bh)*998556) < (((val d.al)*76000)+((val r.cl)*1001444)) := by
  have hk := kp
  obtain ⟨h0,h1⟩ := of_decide_eq_true ok
  refine ⟨?_ ,?_ ⟩
  · have z : (1000000000000*(r.bh:ℝ)) < (631820499746*(K:ℝ)^1) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
  · have z : ((r.bh:ℝ)*998556) < (((d.al:ℝ)*76000)+((r.cl:ℝ)*1001444)) := by exact_mod_cast h1
    unfold val
    field_simp
    linarith only [z]
def outT (r : Cell) (d : Aux) : Bool := decide (
  ((r.ch*1001444)+(d.ah*76000)) < (r.bl*998556))
theorem outT_ok (r : Cell) (d : Aux) (ok : outT r d) :
  (((val r.ch)*1001444)+((val d.ah)*76000)) < ((val r.bl)*998556) := by
  have hk := kp
  have h0 := of_decide_eq_true ok
  · have z : (((r.ch:ℝ)*1001444)+((d.ah:ℝ)*76000)) < ((r.bl:ℝ)*998556) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
def tooT (r : Cell) (d : Aux) : Bool := decide (
  (d.kh*K^1) < (r.cl^2))
theorem tooT_ok (r : Cell) (d : Aux) (ok : tooT r d) :
  (val d.kh) < ((val r.cl)^2) := by
  have hk := kp
  have h0 := of_decide_eq_true ok
  · have z : ((d.kh:ℝ)*(K:ℝ)^1) < ((r.cl:ℝ)^2) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
def nearE (r : Cell) (d : Aux) : Bool := decide (
  (8*r.ch) ≤ (1*K^1) ∧
  (10*d.kh) ≤ (1*K^1))
theorem nearE_ok (r : Cell) (d : Aux) (ok : nearE r d) :
  (8*(val r.ch)) ≤ 1 ∧
  (10*(val d.kh)) ≤ 1 := by
  have hk := kp
  obtain ⟨h0,h1⟩ := of_decide_eq_true ok
  refine ⟨?_ ,?_ ⟩
  · have z : (8*(r.ch:ℝ)) ≤ (1*(K:ℝ)^1) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
  · have z : (10*(d.kh:ℝ)) ≤ (1*(K:ℝ)^1) := by exact_mod_cast h1
    unfold val
    field_simp
    linarith only [z]
def backD (p : Back) : Bool := decide (
  0 < p.ul ∧
  0 < p.vl ∧
  0 < p.uh ∧
  0 < p.vh ∧
  ((p.vl^2)+(p.uh^2)) ≤ (1*K^2) ∧
  (1*K^2) ≤ ((p.vh^2)+(p.ul^2)))
theorem backD_ok (p : Back) (ok : backD p) :
  0 < (val p.ul) ∧
  0 < (val p.vl) ∧
  0 < (val p.uh) ∧
  0 < (val p.vh) ∧
  (((val p.vl)^2)+((val p.uh)^2)) ≤ 1 ∧
  1 ≤ (((val p.vh)^2)+((val p.ul)^2)) := by
  have hk := kp
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := of_decide_eq_true ok
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have z : 0 < (p.ul:ℝ) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (p.vl:ℝ) := by exact_mod_cast h1
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (p.uh:ℝ) := by exact_mod_cast h2
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (p.vh:ℝ) := by exact_mod_cast h3
    unfold val
    field_simp
    linarith only [z]
  · have z : (((p.vl:ℝ)^2)+((p.uh:ℝ)^2)) ≤ (1*(K:ℝ)^2) := by exact_mod_cast h4
    unfold val
    field_simp
    linarith only [z]
  · have z : (1*(K:ℝ)^2) ≤ (((p.vh:ℝ)^2)+((p.ul:ℝ)^2)) := by exact_mod_cast h5
    unfold val
    field_simp
    linarith only [z]
def oneD (r : Cell) (d : Aux) (p : Back) : Bool := decide (
  ((p.ul*K^1)+(r.bh*r.ch)) ≤ (d.al*d.sl) ∧
  (d.ah*d.sh) ≤ ((p.uh*K^1)+(r.bl*r.cl)))
theorem oneD_ok (r : Cell) (d : Aux) (p : Back) (ok : oneD r d p) :
  ((val p.ul)+((val r.bh)*(val r.ch))) ≤ ((val d.al)*(val d.sl)) ∧
  ((val d.ah)*(val d.sh)) ≤ ((val p.uh)+((val r.bl)*(val r.cl))) := by
  have hk := kp
  obtain ⟨h0,h1⟩ := of_decide_eq_true ok
  refine ⟨?_ ,?_ ⟩
  · have z : (((p.ul:ℝ)*(K:ℝ)^1)+((r.bh:ℝ)*(r.ch:ℝ))) ≤ ((d.al:ℝ)*(d.sl:ℝ)) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
  · have z : ((d.ah:ℝ)*(d.sh:ℝ)) ≤ (((p.uh:ℝ)*(K:ℝ)^1)+((r.bl:ℝ)*(r.cl:ℝ))) := by exact_mod_cast h1
    unfold val
    field_simp
    linarith only [z]
def skipOne (r : Cell) (d : Aux) : Bool := decide (
  r.ch < d.kl)
theorem skipOne_ok (r : Cell) (d : Aux) (ok : skipOne r d) :
  (val r.ch) < (val d.kl) := by
  have hk := kp
  have h0 := of_decide_eq_true ok
  · have z : (r.ch:ℝ) < (d.kl:ℝ) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
def twoD (r : Cell) (d : Aux) (p : Back) : Bool := decide (
  (p.ul*(((d.kh*r.ch)*K^1)+(((2*d.ah)*r.bh)*d.sh))) ≤ (r.bl*K^3) ∧
  (r.bh*K^3) ≤ (p.uh*(((d.kl*r.cl)*K^1)+(((2*d.al)*r.bl)*d.sl))))
theorem twoD_ok (r : Cell) (d : Aux) (p : Back) (ok : twoD r d p) :
  ((val p.ul)*(((val d.kh)*(val r.ch))+(((2*(val d.ah))*(val r.bh))*(val d.sh)))) ≤ (val r.bl) ∧
  (val r.bh) ≤ ((val p.uh)*(((val d.kl)*(val r.cl))+(((2*(val d.al))*(val r.bl))*(val d.sl)))) := by
  have hk := kp
  obtain ⟨h0,h1⟩ := of_decide_eq_true ok
  refine ⟨?_ ,?_ ⟩
  · have z : ((p.ul:ℝ)*((((d.kh:ℝ)*(r.ch:ℝ))*(K:ℝ)^1)+(((2*(d.ah:ℝ))*(r.bh:ℝ))*(d.sh:ℝ)))) ≤ ((r.bl:ℝ)*(K:ℝ)^3) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
  · have z : ((r.bh:ℝ)*(K:ℝ)^3) ≤ ((p.uh:ℝ)*((((d.kl:ℝ)*(r.cl:ℝ))*(K:ℝ)^1)+(((2*(d.al:ℝ))*(r.bl:ℝ))*(d.sl:ℝ)))) := by exact_mod_cast h1
    unfold val
    field_simp
    linarith only [z]
def skipTwo (r : Cell) (d : Aux) : Bool := decide (
  d.kh < r.cl)
theorem skipTwo_ok (r : Cell) (d : Aux) (ok : skipTwo r d) :
  (val d.kh) < (val r.cl) := by
  have hk := kp
  have h0 := of_decide_eq_true ok
  · have z : (d.kh:ℝ) < (r.cl:ℝ) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
def checkE (r : Cell) (d : Aux) (p : Back) (e : East) : Bool := decide (
  0 < e.fl ∧
  0 < e.wl ∧
  0 < e.fh ∧
  0 < e.wh ∧
  0 ≤ e.hl ∧
  0 ≤ e.ml ∧
  (e.fl*((((2*d.ah)*r.bh)*d.sh)-((d.kl*r.cl)*K^1))) ≤ (r.bl*K^3) ∧
  (r.bh*K^3) ≤ (e.fh*((((2*d.al)*r.bl)*d.sl)-((d.kh*r.ch)*K^1))) ∧
  ((e.wl^2)+(e.fh^2)) ≤ (1*K^2) ∧
  (1*K^2) ≤ ((e.wh^2)+(e.fl^2)) ∧
  ((e.fh+p.uh)*K^1) ≤ (e.hl*(p.vl+e.wl)) ∧
  (p.vh*K^2) ≤ ((e.wl*K^2)+(e.ml*((e.fl*p.vl)+(p.ul*e.wl)))) ∧
  ((((r.bh*e.hl)*d.sl)^2)+(((d.kh*K^2)+((r.ch*r.bh)*e.ml))^2)) ≤ (((d.al*d.sl)^2)*K^2))
theorem checkE_ok (r : Cell) (d : Aux) (p : Back) (e : East) (ok : checkE r d p e) :
  0 < (val e.fl) ∧
  0 < (val e.wl) ∧
  0 < (val e.fh) ∧
  0 < (val e.wh) ∧
  0 ≤ (val e.hl) ∧
  0 ≤ (val e.ml) ∧
  ((val e.fl)*((((2*(val d.ah))*(val r.bh))*(val d.sh))-((val d.kl)*(val r.cl)))) ≤ (val r.bl) ∧
  (val r.bh) ≤ ((val e.fh)*((((2*(val d.al))*(val r.bl))*(val d.sl))-((val d.kh)*(val r.ch)))) ∧
  (((val e.wl)^2)+((val e.fh)^2)) ≤ 1 ∧
  1 ≤ (((val e.wh)^2)+((val e.fl)^2)) ∧
  ((val e.fh)+(val p.uh)) ≤ ((val e.hl)*((val p.vl)+(val e.wl))) ∧
  (val p.vh) ≤ ((val e.wl)+((val e.ml)*(((val e.fl)*(val p.vl))+((val p.ul)*(val e.wl))))) ∧
  (((((val r.bh)*(val e.hl))*(val d.sl))^2)+(((val d.kh)+(((val r.ch)*(val r.bh))*(val e.ml)))^2)) ≤ (((val d.al)*(val d.sl))^2) := by
  have hk := kp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := of_decide_eq_true ok
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have z : 0 < (e.fl:ℝ) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (e.wl:ℝ) := by exact_mod_cast h1
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (e.fh:ℝ) := by exact_mod_cast h2
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (e.wh:ℝ) := by exact_mod_cast h3
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 ≤ (e.hl:ℝ) := by exact_mod_cast h4
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 ≤ (e.ml:ℝ) := by exact_mod_cast h5
    unfold val
    field_simp
    linarith only [z]
  · have z : ((e.fl:ℝ)*((((2*(d.ah:ℝ))*(r.bh:ℝ))*(d.sh:ℝ))-(((d.kl:ℝ)*(r.cl:ℝ))*(K:ℝ)^1))) ≤ ((r.bl:ℝ)*(K:ℝ)^3) := by exact_mod_cast h6
    unfold val
    field_simp
    linarith only [z]
  · have z : ((r.bh:ℝ)*(K:ℝ)^3) ≤ ((e.fh:ℝ)*((((2*(d.al:ℝ))*(r.bl:ℝ))*(d.sl:ℝ))-(((d.kh:ℝ)*(r.ch:ℝ))*(K:ℝ)^1))) := by exact_mod_cast h7
    unfold val
    field_simp
    linarith only [z]
  · have z : (((e.wl:ℝ)^2)+((e.fh:ℝ)^2)) ≤ (1*(K:ℝ)^2) := by exact_mod_cast h8
    unfold val
    field_simp
    linarith only [z]
  · have z : (1*(K:ℝ)^2) ≤ (((e.wh:ℝ)^2)+((e.fl:ℝ)^2)) := by exact_mod_cast h9
    unfold val
    field_simp
    linarith only [z]
  · have z : (((e.fh:ℝ)+(p.uh:ℝ))*(K:ℝ)^1) ≤ ((e.hl:ℝ)*((p.vl:ℝ)+(e.wl:ℝ))) := by exact_mod_cast h10
    unfold val
    field_simp
    linarith only [z]
  · have z : ((p.vh:ℝ)*(K:ℝ)^2) ≤ (((e.wl:ℝ)*(K:ℝ)^2)+((e.ml:ℝ)*(((e.fl:ℝ)*(p.vl:ℝ))+((p.ul:ℝ)*(e.wl:ℝ))))) := by exact_mod_cast h11
    unfold val
    field_simp
    linarith only [z]
  · have z : (((((r.bh:ℝ)*(e.hl:ℝ))*(d.sl:ℝ))^2)+((((d.kh:ℝ)*(K:ℝ)^2)+(((r.ch:ℝ)*(r.bh:ℝ))*(e.ml:ℝ)))^2)) ≤ ((((d.al:ℝ)*(d.sl:ℝ))^2)*(K:ℝ)^2) := by exact_mod_cast h12
    unfold val
    field_simp
    linarith only [z]
def checkT (r : Cell) (d : Aux) (p : Back) (t : Top) : Bool := decide (
  0 < t.gl ∧
  0 < t.gh ∧
  0 ≤ t.ll ∧
  0 ≤ t.lh ∧
  ((((r.bh^2)*p.vh)*(t.gl^2))+((((2*d.ah)*r.bh)*p.uh)*K^2)) ≤ ((d.kl*p.vl)*K^3) ∧
  ((d.kh*p.vh)*K^3) ≤ ((((r.bl^2)*p.vl)*(t.gh^2))+((((2*d.al)*r.bl)*p.ul)*K^2)) ∧
  (t.ll*((r.bh*p.vh)+(d.ah*p.uh))) ≤ ((r.bl*t.gl)*K^1) ∧
  ((r.bh*t.gh)*K^1) ≤ (t.lh*((r.bl*p.vl)+(d.al*p.ul))) ∧
  ((d.ah^2)*((1*K^4)+((p.vh*t.lh)^2))) ≤ (((d.sl*K^2)+(((r.cl*K^1)+(r.bl*p.ul))*t.ll))^2) ∧
  ((((d.ah*r.ch)*p.vh)+(d.kh*((1*K^2)+(t.gh^2))))*K^2) ≤ ((((((2*d.al)*d.sl)*t.gl)*K^2)+(((d.al*r.cl)*p.vl)*(t.gl^2)))+(((r.cl*p.ul)*r.bl)*((1*K^2)+(t.gl^2)))))
theorem checkT_ok (r : Cell) (d : Aux) (p : Back) (t : Top) (ok : checkT r d p t) :
  0 < (val t.gl) ∧
  0 < (val t.gh) ∧
  0 ≤ (val t.ll) ∧
  0 ≤ (val t.lh) ∧
  (((((val r.bh)^2)*(val p.vh))*((val t.gl)^2))+(((2*(val d.ah))*(val r.bh))*(val p.uh))) ≤ ((val d.kl)*(val p.vl)) ∧
  ((val d.kh)*(val p.vh)) ≤ (((((val r.bl)^2)*(val p.vl))*((val t.gh)^2))+(((2*(val d.al))*(val r.bl))*(val p.ul))) ∧
  ((val t.ll)*(((val r.bh)*(val p.vh))+((val d.ah)*(val p.uh)))) ≤ ((val r.bl)*(val t.gl)) ∧
  ((val r.bh)*(val t.gh)) ≤ ((val t.lh)*(((val r.bl)*(val p.vl))+((val d.al)*(val p.ul)))) ∧
  (((val d.ah)^2)*(1+(((val p.vh)*(val t.lh))^2))) ≤ (((val d.sl)+(((val r.cl)+((val r.bl)*(val p.ul)))*(val t.ll)))^2) ∧
  ((((val d.ah)*(val r.ch))*(val p.vh))+((val d.kh)*(1+((val t.gh)^2)))) ≤ (((((2*(val d.al))*(val d.sl))*(val t.gl))+((((val d.al)*(val r.cl))*(val p.vl))*((val t.gl)^2)))+((((val r.cl)*(val p.ul))*(val r.bl))*(1+((val t.gl)^2)))) := by
  have hk := kp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := of_decide_eq_true ok
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have z : 0 < (t.gl:ℝ) := by exact_mod_cast h0
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 < (t.gh:ℝ) := by exact_mod_cast h1
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 ≤ (t.ll:ℝ) := by exact_mod_cast h2
    unfold val
    field_simp
    linarith only [z]
  · have z : 0 ≤ (t.lh:ℝ) := by exact_mod_cast h3
    unfold val
    field_simp
    linarith only [z]
  · have z : (((((r.bh:ℝ)^2)*(p.vh:ℝ))*((t.gl:ℝ)^2))+((((2*(d.ah:ℝ))*(r.bh:ℝ))*(p.uh:ℝ))*(K:ℝ)^2)) ≤ (((d.kl:ℝ)*(p.vl:ℝ))*(K:ℝ)^3) := by exact_mod_cast h4
    unfold val
    field_simp
    linarith only [z]
  · have z : (((d.kh:ℝ)*(p.vh:ℝ))*(K:ℝ)^3) ≤ (((((r.bl:ℝ)^2)*(p.vl:ℝ))*((t.gh:ℝ)^2))+((((2*(d.al:ℝ))*(r.bl:ℝ))*(p.ul:ℝ))*(K:ℝ)^2)) := by exact_mod_cast h5
    unfold val
    field_simp
    linarith only [z]
  · have z : ((t.ll:ℝ)*(((r.bh:ℝ)*(p.vh:ℝ))+((d.ah:ℝ)*(p.uh:ℝ)))) ≤ (((r.bl:ℝ)*(t.gl:ℝ))*(K:ℝ)^1) := by exact_mod_cast h6
    unfold val
    field_simp
    linarith only [z]
  · have z : (((r.bh:ℝ)*(t.gh:ℝ))*(K:ℝ)^1) ≤ ((t.lh:ℝ)*(((r.bl:ℝ)*(p.vl:ℝ))+((d.al:ℝ)*(p.ul:ℝ)))) := by exact_mod_cast h7
    unfold val
    field_simp
    linarith only [z]
  · have z : (((d.ah:ℝ)^2)*((1*(K:ℝ)^4)+(((p.vh:ℝ)*(t.lh:ℝ))^2))) ≤ ((((d.sl:ℝ)*(K:ℝ)^2)+((((r.cl:ℝ)*(K:ℝ)^1)+((r.bl:ℝ)*(p.ul:ℝ)))*(t.ll:ℝ)))^2) := by exact_mod_cast h8
    unfold val
    field_simp
    linarith only [z]
  · have z : (((((d.ah:ℝ)*(r.ch:ℝ))*(p.vh:ℝ))+((d.kh:ℝ)*((1*(K:ℝ)^2)+((t.gh:ℝ)^2))))*(K:ℝ)^2) ≤ ((((((2*(d.al:ℝ))*(d.sl:ℝ))*(t.gl:ℝ))*(K:ℝ)^2)+((((d.al:ℝ)*(r.cl:ℝ))*(p.vl:ℝ))*((t.gl:ℝ)^2)))+((((r.cl:ℝ)*(p.ul:ℝ))*(r.bl:ℝ))*((1*(K:ℝ)^2)+((t.gl:ℝ)^2)))) := by exact_mod_cast h9
    unfold val
    field_simp
    linarith only [z]
end G.Grid
