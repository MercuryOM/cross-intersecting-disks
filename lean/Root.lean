import Tables
namespace G
noncomputable section
def SmallAngle := ∀ m C S, Params m C S → 1 ≤ m → Direct m C S
def NearAxis := ∀ m C S, Params m C S → ct 4770 ≤ m → m ≤ 1 → C ≤ co 8391 → Direct m C S

theorem boundD {m C S : ℝ} (p : Params m C S) {r d : ℕ} (h : ct r ≤ m)
    (h0 : 0 ≤ ct r) (hd : 0 ≤ co d) (h1 : 1/3 ≤ co d ^2)
    (h2 : (1-(ct r)^2)/(1+(ct r)^2) ≤ co d ^2) : C ≤ co d := by
  apply (sq_le_sq₀ p.c hd).mp
  apply p.bound.trans
  apply max_le h1
  refine le_trans ?_ h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ h0 h 2]

structure TablesOK : Prop where
  d0 : D0
  d1 : D1
  d2 : D2
  d3 : D3
  d4 : D4
  d5 : D5
  d6 : D6
  d7 : D7
  f0 : F0
  f1 : F1
  f2 : F2
  f3 : F3
  f4 : F4
  f5 : F5

theorem four (small : SmallAngle) (near : NearAxis) (t : TablesOK) : Claim 4 := by
  apply reduction
  apply solveHard
  intro m C S p
  have base : co 10000 ≤ C := by norm_num [co]; exact p.c
  rcases le_total 1 m with a | a
  · exact directSwitch (small m C S p a)
  have a0 : m ≤ ct 4142 := a.trans (by norm_num [ct,co,si])
  rcases le_total (ct 4770) m with b0 | b0
  · rcases le_total C (co 8391) with c | c
    · exact directSwitch (near m C S p b0 a c)
    have u : C ≤ co 5176 := by
      apply boundD p b0 <;> norm_num [ct,co,si]
    exact rect (rect0 t.d0) p ⟨b0,a0,c,u⟩
  rcases le_total (ct 4980) m with b1 | b1
  · have u : C ≤ co 5176 := by
      apply boundD p b1 <;> norm_num [ct,co,si]
    rcases le_total C (co 5435) with c | c
    · exact rect (rect2 t.d2) p ⟨b1,b0,base,c⟩
    exact band (band0 t.f0) p ⟨b1,b0,c,u⟩
  rcases le_total (ct 5200) m with b2 | b2
  · have u : C ≤ co 5100 := by
      apply boundD p b2 <;> norm_num [ct,co,si]
    rcases le_total C (co 5663) with c | c
    · exact rect (rect3 t.d3) p ⟨b2,b1,base,c⟩
    exact band (band1 t.f1) p ⟨b2,b1,c,u⟩
  rcases le_total (ct 5420) m with b3 | b3
  · have u : C ≤ co 4715 := by
      apply boundD p b3 <;> norm_num [ct,co,si]
    rcases le_total C (co 5892) with c | c
    · exact rect (rect4 t.d4) p ⟨b3,b2,base,c⟩
    exact band (band2 t.f2) p ⟨b3,b2,c,u⟩
  rcases le_total (ct 5660) m with b4 | b4
  · have u : C ≤ co 4315 := by
      apply boundD p b4 <;> norm_num [ct,co,si]
    rcases le_total C (co 6142) with c | c
    · exact rect (rect5 t.d5) p ⟨b4,b3,base,c⟩
    exact band (band3 t.f3) p ⟨b4,b3,c,u⟩
  rcases le_total (ct 5820) m with b5 | b5
  · have u : C ≤ co 4070 := by
      apply boundD p b5 <;> norm_num [ct,co,si]
    rcases le_total C (co 6309) with c | c
    · exact rect (rect6 t.d6) p ⟨b5,b4,base,c⟩
    exact band (band4 t.f4) p ⟨b5,b4,c,u⟩
  rcases le_total (ct 5950) m with b6 | b6
  · have u : C ≤ co 3880 := by
      apply boundD p b6 <;> norm_num [ct,co,si]
    rcases le_total C (co 6445) with c | c
    · exact rect (rect7 t.d7) p ⟨b6,b5,base,c⟩
    exact band (band5 t.f5) p ⟨b6,b5,c,u⟩
  have low : ct 7072 ≤ m := by
    have u : ct 7072 ^2 < 1/8 := by norm_num [ct,co,si]
    nlinarith [p.small,p.pos]
  have top : C ≤ co 2480 := by
    apply (sq_le_sq₀ p.c (by norm_num [co] : 0 ≤ co 2480)).mp
    apply p.bound.trans
    apply max_le (by norm_num [co])
    apply le_trans (b := 7/9) _ (by norm_num [co])
    rw [div_le_iff₀ (by positivity)]
    linarith [p.small]
  exact rect (rect1 t.d1) p ⟨low,b6,base,top⟩
#print axioms four
end
end G
