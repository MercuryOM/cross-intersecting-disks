import SmallAngle
import Direct
import Double
import Lower
namespace G
open Grid
set_option maxHeartbeats 1600000
theorem dispatch {A B C S : ℝ} (h : Base A B C S) : Switch (B/A) C S := by
  have lo : val 333333000000 ≤ B := by norm_num [val,K]; linarith [h.small]
  have cz : val 0 ≤ C := by simpa [val] using h.c
  have top : B ≤ val 707107000000 := by norm_num [val,K]; nlinarith [h.ab,h.ba,h.b]
  have ee (g : val 631820499746 ≤ B ∨ C ≤ B*dc-A*ds) : Switch (B/A) C S := by
    have q : C^2 ≤ 1/3 ∧ C < B := by
      by_cases k' : 1/3 ≤ B^2
      · have cb := h.bound.trans (max_le le_rfl (by linarith : 1-2*B^2 ≤ 1/3))
        refine ⟨cb,?_⟩
        rcases g with l|l
        · norm_num [val,K] at l; nlinarith
        unfold dc ds at l; linarith [h.a,h.b]
      rcases g with l|l
      · norm_num [val,K] at l; nlinarith
      unfold dc ds at l
      have j : C < B := by linarith [h.a,h.b]
      exact ⟨by nlinarith [h.c],j⟩
    have z : C ≤ val 578000000000 := by norm_num [val,K]; nlinarith [q.1]
    exact directSwitch (allE A B C S h ⟨lo,top,cz,z⟩ ⟨q.2,g⟩)
  rcases le_total (val 631820499746) B with hi|hi
  · exact ee (.inl hi)
  rcases le_total C (B*dc-A*ds) with cut|cut
  · exact ee (.inr cut)
  rcases le_total (val 469290721943) B with sw|sw
  · exact doubleZoom ⟨h,cut⟩ sw hi
  norm_num [val,K] at sw
  have cb : C^2 ≤ k B := by
    unfold k
    exact h.bound.trans (max_le (by nlinarith [h.b]) le_rfl)
  have b : B ≤ val 469291000000 := by norm_num [val,K]; linarith
  have c : C ≤ val 882000000000 := by
    norm_num [val,K]; unfold k at cb; nlinarith [h.small]
  exact directSwitch (allT A B C S h ⟨lo,b,cz,c⟩ ⟨cut,cb⟩)

theorem simpleSwitch (m C S : ℝ) (p : Params m C S) : Switch m C S := by
  rcases le_total 1 m with g|g
  · exact directSwitch (smallProof _ _ _ p g)
  let A := 1/rad m
  let B := m/rad m
  have pr := rad_pos m
  have pm := p.pos
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have ab : A^2+B^2=1 := by
    unfold A B; rw [div_pow,div_pow,← add_div,rad_sq,one_pow,div_self (by positivity)]
  have e : m=B/A := by unfold A B; field_simp
  have f : (1-m^2)/(1+m^2)=1-2*B^2 := by
    unfold B; rw [div_pow,rad_sq]; field_simp; ring
  have small : 1/3 ≤ B := by
    unfold B; rw [le_div_iff₀ pr]
    nlinarith [rad_sq m,p.small]
  have bnd := p.bound
  unfold threshold at bnd
  rw [f] at bnd
  have base : Base A B C S :=
    ⟨pa,pb,p.c,p.s,ab,p.unit,div_le_div_of_nonneg_right g pr.le,small,bnd⟩
  exact e.symm ▸ dispatch base

theorem upper : Claim 4 := reduction (solveHard simpleSwitch)
theorem exactFour : Claim 4 ∧ ¬ Claim 3 := ⟨upper,Lower.sharp⟩
#print axioms simpleSwitch
#print axioms upper
#print axioms exactFour
end G
