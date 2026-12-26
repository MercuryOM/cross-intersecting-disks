import Statement
import Natural
namespace AuditG
/-- Pass from a finite set to exactly n distinct sites, even when the set is empty. -/
theorem sites {F : Family} {n : ℕ} (P : Finset E) (hp : P.card ≤ n)
    (h : ∀ D ∈ F, ∃ p ∈ P, p ∈ D) :
    ∃ p : Fin n → E, Function.Injective p ∧ ∀ D ∈ F, ∃ i, p i ∈ D := by
  classical
  obtain ⟨Q,sub,hq⟩ := Infinite.exists_superset_card_eq P n hp
  let e : (↥Q) ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hq)
  refine ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective, ?_⟩
  intro D hd
  obtain ⟨p,hp',hm⟩ := h D hd
  refine ⟨e ⟨p,sub hp'⟩,?_⟩
  simpa using hm

theorem exactSites : ∀ F H : Family, Disks F → Disks H → Cross F H →
    ∃ p : Fin 4 → E, Function.Injective p ∧
      ((∀ D ∈ F, ∃ i, p i ∈ D) ∨ (∀ D ∈ H, ∃ i, p i ∈ D)) := by
  intro F H hf hh cross
  let := hf.1.fintype
  let := hh.1.fintype
  choose c r hr eq using (fun i : ↥F => hf.2 i.val i.property)
  choose d s hs eq' using (fun j : ↥H => hh.2 j.val j.property)
  have hc : ∀ i j, (Metric.closedBall (c i) (r i) ∩ Metric.closedBall (d j) (s j)).Nonempty := by
    intro i j
    rw [← eq i, ← eq' j]
    exact cross _ i.property _ j.property
  rcases G.colorful_disks c r hr d s hs hc with ⟨P,k,h⟩ | ⟨P,k,h⟩
  · have hit : ∀ D ∈ F, ∃ p ∈ P, p ∈ D := by
      intro D hd
      have g := h ⟨D,hd⟩
      rw [← eq] at g
      exact g
    obtain ⟨p,inj,cover⟩ := sites P k hit
    exact ⟨p,inj,Or.inl cover⟩
  · have hit : ∀ D ∈ H, ∃ p ∈ P, p ∈ D := by
      intro D hd
      have g := h ⟨D,hd⟩
      rw [← eq'] at g
      exact g
    obtain ⟨p,inj,cover⟩ := sites P k hit
    exact ⟨p,inj,Or.inr cover⟩

theorem solution : Upper := by
  intro F H f h x
  obtain ⟨p,_,t⟩ := exactSites F H f h x
  exact t.imp (fun a => ⟨p,a⟩) (fun a => ⟨p,a⟩)

theorem tight : Sharp := by
  classical
  obtain ⟨c,r,hr,meet,fail⟩ := G.witness
  let D : Fin 19 → Set E := fun i => Metric.closedBall (c i) (r i)
  let F := Set.range D
  have pos : Positive F := by
    refine ⟨Set.finite_range D,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨c i,r i,hr i,rfl⟩
  have x : Cross F F := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact meet i j
  have no : ¬ Pierce 3 F := by
    rintro ⟨p,h⟩
    apply fail
    refine ⟨Finset.univ.image p, Finset.card_image_le.trans (by simp),?_⟩
    intro i
    obtain ⟨j,g⟩ := h (D i) ⟨i,rfl⟩
    exact ⟨p j,Finset.mem_image_of_mem _ (Finset.mem_univ _),g⟩
  exact ⟨F,F,pos,pos,x,fun h => h.elim no no⟩

theorem both : Upper ∧ Sharp := ⟨solution,tight⟩
#print axioms exactSites
#print axioms solution
#print axioms tight
#print axioms both
#print Upper
#print Sharp
#print Pierce
#print Disks
#print Positive
#print Cross
end AuditG

