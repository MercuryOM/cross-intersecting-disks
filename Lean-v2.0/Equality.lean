import Formula
namespace G
noncomputable section
set_option maxHeartbeats 1600000
theorem equality_E {A B C S u v c w : ℝ} (h : Base A B C S) (p : Rear A B C S u v)
    (q : Front A B C S c w) (hc : C ≤ 1/8) (hk : k B ≤ 1/10) : Etest A B C S u v c w := by
  have pc := h.c; have pk := h.k0; have pb := h.b; have pa := h.a
  have up := p.up; have vp := p.vp; have cp := q.cp; have wp := q.wp
  have ps := h.s0
  have s1 : S ≤ 1 := by nlinarith only [h.cs]
  have sl : 99/100 ≤ S := by nlinarith only [h.cs,pc,hc,ps]
  have b2 : 45/100 ≤ B^2 := by unfold k at hk; linarith
  have bl : 67/100 ≤ B := by nlinarith only [pb,b2]
  have bu : B ≤ 71/100 := by unfold k at pk; nlinarith only [pk,pb]
  have al : 70/100 ≤ A := by nlinarith only [pa,h.ab,h.ba,pb]
  have eq : A^2=(1+k B)/2 := by unfold k; linarith [h.ab]
  have e : B^2=(1-k B)/2 := by unfold k; ring
  have j : 2*A*B ≤ 1 := by nlinarith only [h.ab,sq_nonneg (A-B)]
  have u2 : 1/2 ≤ u ∧ u^2 ≤ 1/2-35/100*C := by
    rcases p.branch with ⟨l,r,_⟩|⟨l,r⟩
    · have g : u ≤ A-B*C := by nlinarith only [pa,r,s1]
      have i : 1/2 ≤ u := by nlinarith only [pa,r,al,sl,bu,pc,hc,pb]
      have y : 85/100 ≤ 2*A*B-B^2*C := by
        nlinarith only [al,bl,bu,pb,pc,hc,pa,mul_le_mul_of_nonneg_left hc (sq_nonneg B)]
      refine ⟨i,?_⟩
      linarith only [pow_le_pow_left₀ (le_trans (by norm_num) i) g 2,eq,mul_le_mul_of_nonneg_right y pc,l]
    have d := h.dunit
    have low : 0 ≤ k B*S-2*A*B*C := by
      have : 2*A*B ≤ S := by nlinarith only [h.cs,h.kunit,l,pc,ps]
      nlinarith only [this,l,pc,ps,pk]
    have high : k B*S-2*A*B*C ≤ k B := by nlinarith only [pk,s1,show 0 ≤ 2*A*B*C by positivity]
    have sm : (k B*S-2*A*B*C)^2 ≤ 1/10*k B := by nlinarith only [hk,high,low]
    have ds : 1-1/10*k B ≤ D A B C S ^ 2 := by linarith
    have d1 : D A B C S ≤ 1 := by nlinarith only [d,sq_nonneg (k B*S-2*A*B*C)]
    refine ⟨by nlinarith only [bl,r,d1,up],?_⟩
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.dp)
    rw [← mul_pow,r,e]
    have w' := mul_le_mul_of_nonneg_left ds (show 0 ≤ 1/2-35/100*C by linarith)
    nlinarith only [w',l,pk,mul_nonneg pc pk]
  obtain ⟨ul,uu⟩ := u2
  have cl : 67/100 ≤ c := by
    have : F A B C S ≤ 1 := by nlinarith only [h.funit,sq_nonneg (k B*S+2*A*B*C)]
    nlinarith only [this,q.val,cp,bl]
  have c2 : c^2 ≤ 1/2+13/100*C := by
    have b : 0 ≤ k B*S+2*A*B*C := by positivity
    have g : k B*S+2*A*B*C ≤ k B+C := by nlinarith only [s1,pk,pc,j]
    have f : 1-225/1000*(k B+C) ≤ F A B C S^2 := by nlinarith only [h.funit,b,g,hk,hc,pk,pc]
    have pf : 0 < F A B C S := by nlinarith only [q.val,cp,pb]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos pf)
    rw [← mul_pow,q.val,e]
    have t : 225/1000*(k B+C) ≤ 225/1000*(9/40) := by linarith
    linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ 1/2+13/100*C by positivity),
      mul_le_mul_of_nonneg_left t pc,pc,pk]
  have wl : 69/100 ≤ w := by nlinarith only [q.cw,c2,hc,wp]
  have vl : 70/100 ≤ v := by nlinarith only [p.uv,uu,pc,vp]
  have vh : v ≤ 1 := by nlinarith only [p.uv]
  have wh : w ≤ 1 := by nlinarith only [q.cw]
  have vgap : 48/100*C ≤ v-u := by
    by_contra! bad
    have l : v+u ≤ 142/100 := by nlinarith only [p.uv,sq_nonneg (v-u)]
    nlinarith only [mul_lt_mul_of_pos_right bad (show 0 < v+u by positivity),
      mul_le_mul_of_nonneg_left l pc,p.uv,uu,pc]
  have wgap : c-w ≤ 20/100*C := by
    by_contra! bad
    nlinarith only [mul_lt_mul_of_pos_right bad (show 0 < c+w by positivity),
      mul_le_mul_of_nonneg_left (show 135/100 ≤ c+w by linarith) pc,q.cw,c2,pc]
  have h0 : 0 ≤ slopeE u v c w := by unfold slopeE; positivity
  have hh : slopeE u v c w ≤ 1-14/100*C := by
    unfold slopeE; rw [div_le_iff₀ (by positivity)]
    nlinarith only [vgap,wgap,vh,wh,pc]
  have sh : (slopeE u v c w)^2 ≤ 1-14/100*C := by nlinarith only [hh,h0,pc]
  have ml : 0 ≤ M u v c w := div_nonneg (sub_nonneg.mpr (orderUW h p q).2) (by positivity)
  have mh : M u v c w ≤ 40/100 := by
    unfold M; rw [div_le_iff₀ (by positivity)]; nlinarith only [cl,vl,ul,wl,vh]
  have r : k B+C*B*M u v c w ≤ k B+30/100*C := by
    linarith [mul_le_mul_of_nonneg_right (show B*M u v c w ≤ 30/100 by nlinarith only [bu,mh,ml,pb]) pc]
  have t : ((k B+C*B*M u v c w)/S)^2 ≤ k B+6/100*C := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    have i : 0 ≤ k B+C*B*M u v c w := by positivity
    have o : (k B+C*B*M u v c w)^2 ≤ 14/100*(k B+30/100*C) := by nlinarith only [i,r,hk,hc,pc,pk]
    linarith only [o,pc,pk,mul_le_mul_of_nonneg_left (show 98/100 ≤ S^2 by nlinarith only [sl])
      (show 0 ≤ k B+6/100*C by positivity)]
  unfold Etest
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left sh (sq_nonneg B),mul_le_mul_of_nonneg_right b2 pc,pc,t,eq,e]
#print axioms equality_E
end
end G
