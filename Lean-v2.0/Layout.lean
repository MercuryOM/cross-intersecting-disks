import Frame
namespace G
noncomputable section
open Finset
open scoped Classical
def ValidSites (P : Finset Space) := P.card ≤ 4 ∧ ∀ p ∈ P, ‖p‖ = 1
def Hits (P : Finset Space) (v : Space) (s : ℝ) := ∃ p ∈ P, s ≤ inner ℝ v p
def Blue (m C S : ℝ) (v : Space) (s : ℝ) :=
  ‖v‖^2 = 1+s^2 ∧ s ≤ m ∧ (0 < s → m*s-1 ≤ rad m*(C*v 0-S*|v 2|))
def Layout (m C S : ℝ) (extra : Space → ℝ → Prop) :=
  ∃ P : Finset Space, ValidSites P ∧ ∀ v s, Blue m C S v s → (0 < s → extra v s) → Hits P v s
def Direct (m C S : ℝ) := Layout m C S (fun _ _ => True)
def Switch (m C S : ℝ) :=
  ∃ P : Finset Space, ValidSites P ∧ ∀ x t, ‖x‖^2 = 1+t^2 → t ≤ m → ¬Hits P x t → 0 < t ∧
  Layout m C S (fun v s => t*s-1 ≤ inner ℝ x v)
theorem directSwitch {m C S : ℝ} (h : Direct m C S) : Switch m C S := by
  obtain ⟨P,hp,hc⟩ := h
  refine ⟨P,hp,fun x t hx ht miss => ⟨?_,P,hp,fun v s hb _ => hc v s hb (fun _ => trivial)⟩⟩
  by_contra! h
  exact miss (hc x t ⟨hx,ht,fun hpos => by linarith⟩ (fun _ => trivial))

theorem sites_pull {F : Finset Disk} {o : Space} (ho : 0 < o 2)
    (hf : ∀ d ∈ F, 0 < d.r) (f : Motion) {P : Finset Space} (h : ValidSites P)
    (hits : ∀ d ∈ F, Hits P (f (Y d o)) (cot d o)) : Pierce 4 F := by
  apply pull ho hf (P.image f.symm) (card_image_le.trans h.1)
  intro d hd
  obtain ⟨p,hp,hit⟩ := hits d hd
  refine ⟨f.symm p,mem_image_of_mem _ hp,(scaled (hf d hd) ho _).mpr ⟨by simp [h.2 p hp],?_⟩⟩
  rwa [← f.inner_map_map, f.apply_symm_apply]

theorem solveHard (solve : ∀ m C S, Params m C S → Switch m C S)
    (R B : Finset Disk) (o : Space) (m : ℝ) (h : Hard R B o m) :
    Pierce 4 R ∨ Pierce 4 B := by
  obtain ⟨hc,hf,hg,hm,ht,d,hd,e,he,ad,ae,pair⟩ := h
  have hr := fun a (ha : a ∈ R) => hf a (mem_union_left B ha)
  have hb := fun a (ha : a ∈ B) => hf a (mem_union_right R ha)
  obtain ⟨C,S,params,f,fd,fe⟩ := frame hm ht (unitV (hr d hd) hg.1) (unitV (hr e he) hg.1) pair
  obtain ⟨P,hp,layout⟩ := solve m C S params
  by_cases all : ∀ a ∈ R, Hits P (f (Y a o)) (cot a o)
  · exact .inl (sites_pull hg.1 hr f hp all)
  push Not at all
  obtain ⟨a,ha,miss⟩ := all
  obtain ⟨pa,Q,hq,blue⟩ := layout _ _ (by rw [f.norm_map,Ysq (hr a ha) hg.1])
    (hg.2.1 a (mem_union_left B ha)) miss
  right
  apply sites_pull hg.1 hb f hq
  intro b hbb
  have meet (r : Disk) (hrr : r ∈ R) (hpos : 0 ≤ cot r o) (hpos' : 0 < cot b o) :
      cot r o*cot b o-1 ≤ inner ℝ (f (Y r o)) (f (Y b o)) := by
    rw [f.inner_map_map]
    exact disks_contact (hr r hrr) (hb b hbb) hg.1 hpos hpos'.le (hc r hrr b hbb)
  apply blue
  · refine ⟨by rw [f.norm_map,Ysq (hb b hbb) hg.1],hg.2.1 b (mem_union_right R hbb),?_⟩
    intro pos
    have u := meet d hd (by linarith) pos
    have v := meet e he (by linarith) pos
    rw [Yeq (hr d hd) hg.1,ad,map_smul,fd,real_inner_smul_left,inner3] at u
    rw [Yeq (hr e he) hg.1,ae,map_smul,fe,real_inner_smul_left,inner3] at v
    simp [vec] at u v
    rcases le_total 0 (f (Y b o) 2) with l | l
    · rw [abs_of_nonneg l]; linarith
    rw [abs_of_nonpos l]; linarith
  exact meet a ha pa.le
#print axioms solveHard
end
end G
