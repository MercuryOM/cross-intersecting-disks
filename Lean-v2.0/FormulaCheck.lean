import Bounds
namespace G.Grid
noncomputable section
set_option maxHeartbeats 1800000
variable {A B C S u v c w : ℝ} {p : Back} {r : Cell} {d : Aux}

theorem eSound {e : East} (h : Base A B C S) (i : Ranges r d A B C S)
    (t : Rear A B C S u v) (z : UV p u v) (q : Front A B C S c w)
    (ok : checkE r d p e) : Etest A B C S u v c w := by
  obtain ⟨fl,wl,fh,wh,hl,ml,ld,ud,low,up,j,l,g⟩ := checkE_ok _ _ _ _ ok
  have b0 := i.b0; have c0 := i.c0; have a0 := i.a0; have s0 := i.s0; have k0 := i.k0
  have ap := h.a; have bp := h.b; have cp := h.c; have sp := h.s0; have pk := h.k0
  have bh := bp.trans_le i.B'; have ch := cp.trans i.C'; have ah := ap.trans_le i.A'
  have sh := sp.trans_le i.S'; have kh := pk.trans i.kh
  have up0 := t.up; have vp0 := t.vp; have fp := q.cp; have wp := q.wp
  have ul := z.u0; have vl := z.v0
  have f : 0 < F A B C S := by nlinarith only [q.val,bp,fp]
  have l1 : val e.fl ≤ c := by
    apply le_of_mul_le_mul_right _ f
    rw [q.val]
    refine le_trans ?_ (ld.trans i.b)
    unfold F
    gcongr <;> first | exact i.A' | exact i.B' | exact i.S' | exact i.kl | exact i.c
  have l2 : c ≤ val e.fh := by
    apply le_of_mul_le_mul_right _ f
    rw [q.val]
    refine le_trans (i.B'.trans ud) ?_
    unfold F
    gcongr <;> first | exact i.a | exact i.b | exact i.s | exact i.kh | exact i.C'
  have l3 : val e.wl ≤ w := by nlinarith only [low,l2,q.cw,wp,fp]
  have a : slopeE u v c w ≤ val e.hl := by
    unfold slopeE
    rw [div_le_iff₀ (by positivity)]
    exact (add_le_add l2 z.h).trans (j.trans (mul_le_mul_of_nonneg_left (add_le_add z.s l3) hl))
  have b : M u v c w ≤ val e.ml := by
    unfold M
    rw [div_le_iff₀ (by positivity)]
    refine (show v-w ≤ val e.ml*(val e.fl*val p.vl+val p.ul*val e.wl) by
      linarith only [l,z.t,l3]).trans ?_
    gcongr <;> first | exact z.s | exact z.l
  have hm : 0 ≤ M u v c w := div_nonneg (sub_nonneg.mpr (orderUW h t q).2) (by positivity)
  have hh : 0 ≤ slopeE u v c w := by unfold slopeE; positivity
  have f' : (val r.bh*val e.hl)^2+((val d.kh+val r.ch*val r.bh*val e.ml)/val d.sl)^2 ≤
      val d.al^2 := by
    rw [div_pow,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [g]
  unfold Etest
  refine le_trans ?_ (f'.trans (pow_le_pow_left₀ a0.le i.a 2))
  gcongr <;> first | exact i.B' | exact i.C' | exact i.kh | exact i.s

theorem tSound {o : Top} (h : Base A B C S) (i : Ranges r d A B C S)
    (t : Rear A B C S u v) (z : UV p u v) (ok : checkT r d p o) : Ttest A B C S u v := by
  obtain ⟨gl,gh,ll,lh,ld,ud,low,up,t1,t2⟩ := checkT_ok _ _ _ _ ok
  have b0 := i.b0; have c0 := i.c0; have a0 := i.a0; have s0 := i.s0; have k0 := i.k0
  have ap := h.a; have bp := h.b; have cp := h.c; have sp := h.s0; have pk := h.k0
  have bh := bp.trans_le i.B'; have ch := cp.trans i.C'; have ah := ap.trans_le i.A'
  have sh := sp.trans_le i.S'; have kh := pk.trans i.kh
  have up0 := t.up; have vp0 := t.vp
  have ul := z.u0; have vl := z.v0; have uh := up0.trans_le z.h; have vh := vp0.trans_le z.t
  have d1 : B^2*v*val o.gl^2+2*A*B*u ≤ k B*v := by
    refine le_trans ?_ (ld.trans (mul_le_mul i.kl z.s vl.le pk))
    gcongr <;> first | exact z.h | exact z.t | exact i.B' | exact i.A'
  have d2 : k B*v ≤ B^2*v*val o.gh^2+2*A*B*u := by
    refine le_trans ((mul_le_mul i.kh z.t vp0.le kh).trans ud) ?_
    gcongr <;> first | exact z.l | exact z.s | exact i.b | exact i.a
  let x := (k B*v-2*A*B*u)/(B^2*v)
  have l : val o.gl^2 ≤ x := (le_div_iff₀ (by positivity)).mpr (by linarith only [d1])
  have b : x ≤ val o.gh^2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [d2])
  let g := Real.sqrt x
  have eq : g^2=x := Real.sq_sqrt ((sq_nonneg _).trans l)
  have gi : val o.gl ≤ g := by nlinarith only [l,eq,show 0 ≤ g from Real.sqrt_nonneg _]
  have gj : g ≤ val o.gh := by nlinarith only [b,eq,gh]
  have gp := gl.trans_le gi
  let L := B*g/(B*v+A*u)
  have Li : val o.ll ≤ L := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ (low.trans (mul_le_mul i.b gi gl.le bp.le))
    gcongr <;> first | exact z.h | exact z.t | exact i.B' | exact i.A'
  have Lj : L ≤ val o.lh := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine le_trans ((mul_le_mul i.B' gj gp.le bh.le).trans up) ?_
    gcongr <;> first | exact z.l | exact z.s | exact i.b | exact i.a
  have lp := ll.trans Li
  refine ⟨g,L,gp,lp,?_,div_mul_cancel₀ _ (by positivity),?_,?_⟩
  · rw [eq]
    unfold x
    rw [mul_div_cancel₀ _ (by positivity)]; ring
  · refine le_trans ?_ (le_trans t1 ?_)
    · gcongr <;> first | exact i.A' | exact z.t
    gcongr <;> first | exact i.s | exact i.c | exact i.b | exact z.l
  refine le_trans ?_ (le_trans t2 ?_)
  · gcongr <;> first | exact i.A' | exact i.C' | exact i.kh | exact z.t
  gcongr <;> first | exact i.a | exact i.s | exact i.b | exact i.c | exact z.s | exact z.l
end
end G.Grid
