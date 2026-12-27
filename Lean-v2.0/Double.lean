import Reflect
import Strips
namespace G
open Finset
noncomputable section
variable {A B C S : ℝ}
set_option maxHeartbeats 1200000
theorem support_pair {X : Space} (h : Base A B C S) {v : Space} {s : ℝ}
    (hb : Blue (B/A) C S v s) (hs : 0 < s)
    (z : ∀ R : Space, ∀ b T : ℝ, ‖R‖^2=b^2+T^2 → 0 ≤ b → 0 ≤ T →
      b*s ≤ inner ℝ v R + T → b ≤ inner ℝ X R + tau X*T) : ¬ PairFail A B C S X := by
  have g := h.hit hb hs
  have j := mul_le_mul_of_nonneg_left (le_abs_self (v 2)) h.s
  have k := mul_le_mul_of_nonneg_left (neg_le_abs (v 2)) h.s
  have l := z (vec C 0 S) B A (by simp [norm3,vec]; linarith [h.ab,h.cs]) h.b.le h.a.le
    (by simp [inner3,vec]; linarith)
  have r := z (vec C 0 (-S)) B A (by simp [norm3,vec]; linarith [h.ab,h.cs]) h.b.le h.a.le
    (by simp [inner3,vec]; linarith)
  simp [inner3,vec] at l r
  unfold PairFail
  rcases le_total 0 (X 2) with u|u
  · rw [abs_of_nonneg u]; linarith
  rw [abs_of_nonpos u]; linarith

theorem doubleZoom (h : Band A B C S) (lo : val 469290721943 ≤ B) (hi : B ≤ val 631820499746) :
    Switch (B/A) C S := by
  have trial := polar_ok trialOK
  refine ⟨_,trial.valid,?_⟩
  intro x t hx ht miss
  obtain ⟨pos,R,⟨edge,nr⟩,first⟩ := trial.zoom h.a h.b h.ab hx ((le_div_iff₀ h.a).mp ht) miss
  obtain ⟨e,f,he,hf,red⟩ := folded edge
  let U := flip e f R
  have nu : 1 < B^2*‖U‖^2 := by unfold U; rwa [flip_norm he hf]
  have win : Wins A B C S U := by
    rcases red with a|a|a
    · exact strip0 _ _ _ _ h lo hi U a nu
    · exact strip1 _ _ _ _ h lo hi U a nu
    exact strip2 _ _ _ _ h lo hi U a nu
  obtain ⟨P,V,p,exclude⟩ := win
  refine ⟨pos,(sites P).image (flip e f),⟨card_image_le.trans p.valid.1,?_⟩,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [flip_norm he hf,p.valid.2 _ hb]
  intro v s blue meet
  by_contra m
  have mm : ¬ Hits (sites P) (flip e f v) s := by
    rintro ⟨q,hq,u⟩
    exact m ⟨_,mem_image_of_mem _ hq,by rwa [flip_dot] at u⟩
  have bv : Blue (B/A) C S (flip e f v) s := by
    refine ⟨by rw [flip_norm he hf,blue.1],blue.2.1,?_⟩
    have ff : |f|=1 := by nlinarith [sq_abs f,abs_nonneg f]
    simpa [flip,vec,abs_mul,ff] using blue.2.2
  obtain ⟨sp,X,⟨ed,nx⟩,second⟩ := p.zoom h.a h.b h.ab bv.1 ((le_div_iff₀ h.a).mp bv.2.1) mm
  apply support_pair h.toBase bv sp second
  apply exclude X ed nx
  have big : 1 ≤ ‖U‖^2 := by
    have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.b.le h.toBase.b1 2) (sq_nonneg ‖U‖)
    linarith
  apply second U 1 (tau U) (by rw [tauSq big]; ring) (by norm_num) (tau0 _)
  have j := first v s 1 (by linarith [blue.1]) sp.le (by norm_num) (by linarith [meet sp])
  have eq : inner ℝ (flip e f v) U = inner ℝ R v := by
    unfold U; rw [flip_dot]
    have ee : flip e f (flip e f R)=R := by
      ext i; fin_cases i <;> simp [flip,vec,← mul_assoc,← sq,he,hf]
    rw [ee,real_inner_comm]
  rw [eq,show tau U=tau R by simp [tau,U,flip_norm he hf]]
  linarith
#print axioms doubleZoom
end
end G
