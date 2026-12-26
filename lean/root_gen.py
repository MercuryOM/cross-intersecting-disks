from table_gen import zones
from pathlib import Path
s="""import Tables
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
"""+''.join(f'  d{i} : D{i}\n' for i in range(8))+''.join(f'  f{i} : F{i}\n' for i in range(6))+"""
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
"""
for i,(l,r,d,e) in enumerate(zones):
 s+=f"""  rcases le_total (ct {r}) m with b{i+1} | b{i+1}
  · have u : C ≤ co {d} := by
      apply boundD p b{i+1} <;> norm_num [ct,co,si]
    rcases le_total C (co {e}) with c | c
    · exact rect (rect{i+2} t.d{i+2}) p ⟨b{i+1},b{i},base,c⟩
    exact band (band{i} t.f{i}) p ⟨b{i+1},b{i},c,u⟩
"""
s+="""  have low : ct 7072 ≤ m := by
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
"""
Path('Root.lean').write_text(s,encoding='utf8')

