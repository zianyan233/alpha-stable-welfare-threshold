import Paths

noncomputable section
open scoped Classical
namespace Alpha.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {D : Scale} (T : Tags D (Site V E))

def target (k : ℕ) := base T - D.penalty *
    ((Fintype.card V : ℚ) + Fintype.card E - k)

theorem target_diff (p q : ℕ) :
    target T p - target T q = D.penalty * ((p : ℚ) - q) := by
  unfold target; ring

theorem target_le (p q : ℕ) : target T p ≤ target T q ↔ p ≤ q := by
  rw [← sub_nonneg, target_diff, mul_nonneg_iff_of_pos_left D.cost_pos, sub_nonneg]
  exact_mod_cast Iff.rfl

theorem recover (π : Equiv.Perm (Site V E)) (hs : Stable G.frame T π) :
    G.Independent (G.free π) ∧ SW G.frame T π = target T (G.free π).card := by
  have hm := ((stable_iff G.frame T π).mp hs).2
  exact ⟨G.extract π hm,by rw [welfare _ _ _ hs,G.count_eq π hm]; rfl⟩

theorem realize (I : Finset V) (hi : G.Independent I) :
    ∃ π, Stable G.frame T π ∧ G.free π = I ∧ SW G.frame T π = target T I.card := by
  obtain ⟨π,hs,hf⟩ := G.realized I hi T
  have he : G.free π = I := Finset.ext fun x => (G.free_iff π x).trans (hf x)
  exact ⟨π,hs,he,by rw [← he]; exact (G.recover T π hs).2⟩

theorem spectrum (z : ℚ) : (∃ π, Stable G.frame T π ∧ SW G.frame T π = z) ↔
    ∃ I, G.Independent I ∧ target T I.card = z := by
  constructor
  · rintro ⟨π,h,hz⟩
    obtain ⟨hi,hv⟩ := G.recover T π h
    exact ⟨_,hi,hv.symm.trans hz⟩
  · rintro ⟨I,h,hz⟩
    obtain ⟨π,hp,_,hv⟩ := G.realize T I h
    exact ⟨π,hp,hv.trans hz⟩

theorem decision (k : ℕ) :
    (∃ π, Stable G.frame T π ∧ target T k ≤ SW G.frame T π) ↔
    ∃ I, G.Independent I ∧ k ≤ I.card := by
  constructor
  · rintro ⟨π,h,hz⟩
    obtain ⟨hi,hv⟩ := G.recover T π h
    rw [hv, target_le] at hz
    exact ⟨_,hi,hz⟩
  · rintro ⟨I,h,hz⟩
    obtain ⟨π,hp,_,hv⟩ := G.realize T I h
    exact ⟨π,hp,by rw [hv,target_le]; exact hz⟩

theorem size : Fintype.card (Site V E) = Fintype.card V + 4 * Fintype.card E := by
  simp [Site,Port]
  ring

#print axioms target_diff
#print axioms recover
#print axioms realize
#print axioms spectrum
#print axioms decision
#print axioms size
end Alpha.Graph
