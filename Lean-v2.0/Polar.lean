import Layout
noncomputable section
namespace G
open Finset
abbrev I := Fin 4
abbrev Quad := I → Space
def sites (P : Quad) := univ.image P
structure Polar (P V : Quad) : Prop where
  unit : ∀ i, ‖P i‖ = 1
  diag : ∀ i, inner ℝ (V i) (P i) < 0
  off : ∀ i j, i ≠ j → inner ℝ (V i) (P j) = 1
variable {P V : Quad}
def coord (P : Quad) : (Space × ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun u i := u.2 - inner ℝ u.1 (P i)
  map_add' x y := by ext i; simp [inner_add_left]; ring
  map_smul' t x := by ext i; simp [real_inner_smul_left]; ring

def bary (P V : Quad) (X : Space × ℝ) (i : I) :=
  coord P X i / (1-inner ℝ (V i) (P i))
theorem Polar.valid (h : Polar P V) : ValidSites (sites P) := by
  refine ⟨card_image_le.trans (by simp [I]),?_⟩
  simp [sites,h.unit]

theorem Polar.expand (h : Polar P V) (X : Space × ℝ) :
    ∑ i, bary P V X i • (V i,(1:ℝ)) = X := by
  let F := coord P
  have inv (y : I → ℝ) :
      F (∑ i, (y i/(1-inner ℝ (V i) (P i))) • (V i,(1:ℝ))) = y := by
    ext j
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    rw [sum_eq_single j]
    · change y j / _ * (1-inner ℝ (V j) (P j)) = _
      exact div_mul_cancel₀ _ (by linarith [h.diag j])
    · intro i _ hij
      simp [F,coord,h.off i j hij]
    simp
  have inj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod,Space,I])).mpr fun y => ⟨_,inv y⟩
  exact inj (inv (F X))

theorem Polar.positive (h : Polar P V) {D : Space} (hd : D ≠ 0) :
    ∃ i, 0 < inner ℝ D (P i) := by
  by_contra! hn
  let w := bary P V (D,0)
  have e := h.expand (D,0)
  have s : ∑ i, w i = 0 := by
    simpa [w,Fin.sum_univ_four] using congrArg Prod.snd e
  have z : ∀ i, w i = 0 :=
    fun j => (sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (sub_nonneg.mpr (hn i))
      (by linarith [h.diag i] : 0 ≤ 1-inner ℝ (V i) (P i)))).mp s j (mem_univ _)
  change ∑ i, w i • (V i,(1:ℝ)) = _ at e
  simp [z] at e
  exact hd (congrArg Prod.fst e.symm)

def Inside (P : Quad) (X : Space) := ∀ i, inner ℝ X (P i) ≤ 1

theorem Polar.ray (h : Polar P V) (a D : Space) (hd : D ≠ 0)
    (hi : Inside P (a+D)) :
    ∃ t : ℝ, 1 ≤ t ∧ Inside P (a+t • D) ∧
      ∃ i, 0 < inner ℝ D (P i) ∧ inner ℝ (a+t • D) (P i) = 1 := by
  let J := univ.filter (fun i => 0 < inner ℝ D (P i))
  obtain ⟨j,hj⟩ := h.positive hd
  let f i := (1-inner ℝ a (P i))/inner ℝ D (P i)
  obtain ⟨i,hi',hm⟩ := exists_min_image J f ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hp := (mem_filter.mp hi').2
  have l : 1 ≤ f i := by
    unfold f; rw [le_div_iff₀ hp]
    have u := hi i
    rw [inner_add_left] at u
    linarith
  refine ⟨f i,l,?_,i,hp,?_⟩
  · intro k
    rw [inner_add_left,real_inner_smul_left]
    rcases lt_or_ge 0 (inner ℝ D (P k)) with a' | a'
    · have b := (le_div_iff₀ a').mp (hm k (mem_filter.mpr ⟨mem_univ _,a'⟩))
      linarith
    have b := hi k
    rw [inner_add_left] at b
    nlinarith
  unfold f; rw [inner_add_left,real_inner_smul_left,div_mul_cancel₀ _ hp.ne']
  ring

def Edge (V : Quad) (X : Space) :=
  ∃ i j, i < j ∧ X ∈ segment ℝ (V i) (V j)

theorem Polar.edge (h : Polar P V) {X : Space} (hi : Inside P X) {a b : I}
    (hne : a ≠ b) (ha : inner ℝ X (P a) = 1) (hb : inner ℝ X (P b) = 1) : Edge V X := by
  let w := bary P V (X,1)
  have hw (i) : 0 ≤ w i := div_nonneg (sub_nonneg.mpr (hi i)) (by linarith [h.diag i])
  have wa : w a = 0 := by simp [w,bary,coord,ha]
  have wb : w b = 0 := by simp [w,bary,coord,hb]
  obtain ⟨i,j,hij,hall⟩ :
      ∃ i j : I, i < j ∧ ∀ k : I, k = a ∨ k = b ∨ k = i ∨ k = j := by
    clear ha hb wa wb; revert hne; revert b; revert a; decide
  have e := h.expand (X,1)
  change ∑ k, w k • (V k,(1:ℝ)) = _ at e
  rw [← sum_subset (s₁ := {i,j}) (subset_univ _) (by
    intro k _ hk
    simp at hk
    rcases hall k with rfl | rfl | rfl | rfl <;> simp_all),sum_pair hij.ne] at e
  exact ⟨i,j,hij,w i,w j,hw i,hw j,by simpa using congrArg Prod.snd e,
    by simpa using congrArg Prod.fst e⟩
end G

