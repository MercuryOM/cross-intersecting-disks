import Tetra
import Support
noncomputable section
namespace G
open Finset
open scoped Classical
def threshold (m : ℝ) := max (1/3) ((1-m^2)/(1+m^2))
def Close (m : ℝ) (u v : Space) := inner ℝ u v ≤ 2*threshold m - 1
def PairIn (F : Finset Disk) (o : Space) (m : ℝ) :=
  ∃ d ∈ F, ∃ e ∈ F, cot d o = m ∧ cot e o = m ∧ Close m (axisV d o) (axisV e o)
variable {R B : Finset Disk} {m : ℝ} {o : Space}

theorem activeCross {d e : Disk} (hd : 0 < d.r) (he : 0 < e.r) (ho : 0 < o 2)
    (hm : 0 < m) (ha : cot d o = m) (hb : cot e o = m) (h : (d.body ∩ e.body).Nonempty) :
    -threshold m ≤ inner ℝ (axisV d o) (axisV e o) := by
  have t := disks_contact hd he ho (by linarith) (by linarith) h
  rw [Yeq hd ho,Yeq he ho,real_inner_smul_left,real_inner_smul_right,ha,hb,← mul_assoc,
    ← sq (rad m),rad_sq] at t
  refine le_trans (neg_le_neg (le_max_right _ _)) ?_
  rw [← neg_div,div_le_iff₀ (by positivity)]
  linarith

theorem extractPair (hc : Cross R B) (hf : ∀ d ∈ R ∪ B, 0 < d.r)
    (h : Good (R ∪ B) o m) (hm : 0 < m) : PairIn R o m ∨ PairIn B o m := by
  classical
  obtain ⟨ι,fi,d,w,hcard,hd,hw,hs,he⟩ := sparse hf h
  let color := fun i => decide (d i ∈ R)
  have dr (i) (hi : color i = true) : d i ∈ R := of_decide_eq_true hi
  have db (i) (hi : color i = false) : d i ∈ B :=
    (mem_union.mp (hd i).1).resolve_left (of_decide_eq_false hi)
  have hother : ∀ i j, color i ≠ color j →
      -threshold m ≤ inner ℝ (axisV (d i) o) (axisV (d j) o) := by
    intro i j hne
    apply activeCross (hf _ (hd i).1) (hf _ (hd j).1) h.1 hm (hd i).2 (hd j).2
    cases hi : color i <;> cases hj : color j
    · exact False.elim (hne (hi.trans hj.symm))
    · exact cross_symm hc _ (db i hi) _ (dr j hj)
    · exact hc _ (dr i hi) _ (db j hj)
    · exact False.elim (hne (hi.trans hj.symm))
  have hk : threshold m < 1 := by
    apply max_lt (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i,j,heq,hle⟩ := support (le_max_left _ _) hk (fun i => unitV (hf _ (hd i).1) h.1)
    hw hs he hcard color hother
  cases hi : color i
  · exact .inr ⟨_,db i hi,_,db j (heq.symm.trans hi),(hd i).2,(hd j).2,hle⟩
  exact .inl ⟨_,dr i hi,_,dr j (heq.symm.trans hi),(hd i).2,(hd j).2,hle⟩

def Hard (R B : Finset Disk) (o : Space) (m : ℝ) :=
  Cross R B ∧ (∀ d ∈ R ∪ B, 0 < d.r) ∧ Good (R ∪ B) o m ∧
  0 < m ∧ 1 < 8*m^2 ∧ PairIn R o m

theorem reduction (solve : ∀ R B o m, Hard R B o m → Pierce 4 R ∨ Pierce 4 B) :
    Claim 4 := by
  classical
  intro R B hc
  by_contra! bad
  have hf : ∀ d ∈ R ∪ B, 0 < d.r := by
    intro d hd
    exact (mem_union.mp hd).elim (positive hc bad.2 d) (positive (cross_symm hc) bad.1 d)
  have none : ¬ ∃ p : Plane, ∀ d ∈ R ∪ B, p ∈ d.body := by
    rintro ⟨p,hp⟩
    exact bad.1 (common p fun d hd => hp d (mem_union_left _ hd))
  have hn : (R ∪ B).Nonempty := by
    by_contra! h
    exact none ⟨0,by simp [h]⟩
  obtain ⟨o,m,h⟩ := optimum hn hf none
  have hm : 0 < m ∧ 1 < 8*m^2 := by
    by_contra hh
    exact bad.1 (tet (positive hc bad.2) h.1 (fun d hd => h.2.1 d (mem_union_left _ hd)) hh)
  rcases extractPair hc hf h hm.1 with hp | hp
  · exact (solve R B o m ⟨hc,hf,h,hm.1,hm.2,hp⟩).elim bad.1 bad.2
  rw [union_comm] at hf h
  exact (solve B R o m ⟨cross_symm hc,hf,h,hm.1,hm.2,hp⟩).elim bad.2 bad.1
#print axioms reduction
end G

