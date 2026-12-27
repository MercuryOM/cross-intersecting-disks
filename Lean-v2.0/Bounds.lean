import Grid
import Equality
namespace G.Grid
noncomputable section
set_option maxHeartbeats 1600000
structure InCell (r : Cell) (B C : ℝ) : Prop where
  b : val r.bl ≤ B
  B' : B ≤ val r.bh
  c : val r.cl ≤ C
  C' : C ≤ val r.ch
structure Ranges (r : Cell) (d : Aux) (A B C S : ℝ) : Prop extends InCell r B C where
  b0 : 0 ≤ val r.bl
  c0 : 0 ≤ val r.cl
  a0 : 0 < val d.al
  s0 : 0 < val d.sl
  k0 : 0 ≤ val d.kl
  a : val d.al ≤ A
  A' : A ≤ val d.ah
  s : val d.sl ≤ S
  S' : S ≤ val d.sh
  kl : val d.kl ≤ k B
  kh : k B ≤ val d.kh

structure UV (p : Back) (u v : ℝ) : Prop where
  u0 : 0 < val p.ul
  v0 : 0 < val p.vl
  l : val p.ul ≤ u
  h : u ≤ val p.uh
  s : val p.vl ≤ v
  t : v ≤ val p.vh

variable {A B C S u v c w : ℝ} {p : Back} {r : Cell} {d : Aux}
theorem ranges (h : Base A B C S) (i : InCell r B C)
    (a : baseD r d) (b : kpos r d || kzero d) : Ranges r d A B C S := by
  obtain ⟨b0,c0,a0,s0,ah,sh,k0,al,au,sl,su,kh⟩ := baseD_ok _ _ a
  refine ⟨i,b0,c0,a0,s0,k0,?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [h.a,h.ab,al,i.B',h.b]
  · nlinarith only [ah,h.ab,au,i.b,b0]
  · nlinarith only [h.s0,h.cs,sl,i.C',h.c]
  · nlinarith only [sh,h.cs,su,i.c,c0]
  · simp only [Bool.or_eq_true] at b; rcases b with l|l
    · unfold k; nlinarith only [i.B',h.b,kpos_ok _ _ l]
    exact (kzero_ok _ l).trans h.k0
  unfold k; nlinarith only [i.b,b0,kh]

def control (r : Cell) (d : Aux) (p : Back) :=
  backD p && (skipOne r d || oneD r d p) && (skipTwo r d || twoD r d p)
theorem rearBound (h : Base A B C S) (i : Ranges r d A B C S)
    (t : Rear A B C S u v) (o : control r d p) : UV p u v := by
  simp only [control,Bool.and_eq_true,Bool.or_eq_true] at o
  obtain ⟨⟨s,a⟩,b⟩ := o
  obtain ⟨ul,vl,uh,vh,low,up⟩ := backD_ok p s
  have b0 := i.b0; have c0 := i.c0; have a0 := i.a0; have s0 := i.s0; have k0 := i.k0
  have ap := h.a; have bp := h.b; have cp := h.c; have sp := h.s0; have kp' := h.k0
  have bh := bp.trans_le i.B'; have ch := cp.trans i.C'; have ah := ap.trans_le i.A'
  have sh := sp.trans_le i.S'; have kh := kp'.trans i.kh
  have bounds : val p.ul ≤ u ∧ u ≤ val p.uh := by
    rcases t.branch with ⟨j,e,_⟩|⟨j,e⟩
    · obtain ⟨l,r'⟩ := oneD_ok _ _ _ (a.resolve_left (fun g => by
        linarith only [skipOne_ok _ _ g,i.C',i.kl,j]))
      have s1 := mul_le_mul i.a i.s s0.le ap.le
      have s2 := mul_le_mul i.A' i.S' sp.le ah.le
      have t1 := mul_le_mul i.b i.c c0 bp.le
      have t2 := mul_le_mul i.B' i.C' cp bh.le
      constructor <;> linarith only [e,l,r',s1,s2,t1,t2]
    obtain ⟨l,r'⟩ := twoD_ok _ _ _ (b.resolve_left (fun g => by
      linarith only [skipTwo_ok _ _ g,i.c,i.kh,j]))
    constructor
    · apply le_of_mul_le_mul_right _ h.dp
      rw [e]
      refine le_trans ?_ (l.trans i.b)
      unfold D
      gcongr <;> first | exact i.A' | exact i.B' | exact i.C' | exact i.S' | exact i.kh
    apply le_of_mul_le_mul_right _ h.dp
    rw [e]
    refine le_trans (i.B'.trans r') ?_
    unfold D
    gcongr <;> first | exact i.a | exact i.b | exact i.c | exact i.s | exact i.kl
  exact ⟨ul,vl,bounds.1,bounds.2,by nlinarith only [t.uv,t.vp,t.up,bounds.2,low],
    by nlinarith only [t.uv,ul,bounds.1,vh,up]⟩
end
end G.Grid
