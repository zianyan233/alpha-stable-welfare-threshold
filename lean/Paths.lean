import Source
import Payoff

noncomputable section
open scoped Classical
namespace Alpha.Graph

variable {V E : Type} (G : Graph V E) (π : Equiv.Perm (Site V E))
theorem no_port (p : Port E) : ¬ Out G.frame π (.inr p) := by
  intro h
  have hm := G.frame.src h
  contradiction

theorem guard (hm : Maximal G.frame π) (e : E) : Out G.frame π (.inl (.inr e)) := by
  rcases hm (.inl (.inr e)) (.inr (e,none)) rfl with h|h
  · exact h
  unfold In at h
  have hx := π.apply_symm_apply (.inr (e,none))
  generalize π.symm (.inr (e,none)) = u at h hx
  rcases u with (v|d)|p
  · obtain ⟨b,hb,_⟩ := h
    contradiction
  · change e = d at h
    subst d
    unfold Out; rw [hx]; rfl
  · contradiction

theorem port_owner (hm : Maximal G.frame π) {e : E} {b : Bool}
    (hv : ¬ Out G.frame π (.inl (.inl (G.vertex e b)))) :
    π (.inl (.inr e)) = .inr (e,some b) := by
  have h := (hm (.inl (.inl (G.vertex e b))) (.inr (e,some b)) ⟨b,rfl,rfl⟩).resolve_left hv
  unfold In at h
  have hx := π.apply_symm_apply (.inr (e,some b))
  generalize π.symm (.inr (e,some b)) = u at h hx
  rcases u with (v|d)|p
  · obtain ⟨c,hc,hv'⟩ := h
    change some b = some c at hc
    change G.vertex e c = v at hv'
    have he := Option.some.inj hc
    subst c; subst v
    apply False.elim; apply hv; unfold Out; rw [hx]
    exact ⟨b,rfl,rfl⟩
  · change e = d at h
    subst d; exact hx
  · contradiction

variable [Fintype V]
def free : Finset V := Finset.univ.filter (fun v => ¬ Out G.frame π (.inl (.inl v)))

@[simp] theorem free_iff (v : V) : v ∈ G.free π ↔ ¬ Out G.frame π (.inl (.inl v)) := by
  simp [free]

theorem extract (hm : Maximal G.frame π) : G.Independent (G.free π) := by
  intro e h h'
  have hf := G.port_owner π hm ((G.free_iff π _).mp h)
  have ht := G.port_owner π hm ((G.free_iff π _).mp h')
  have hh := hf.symm.trans ht
  simp at hh

theorem hits :
    (∑ v : V, bit (Out G.frame π (.inl (.inl v)))) =
      (Fintype.card V : ℚ) - (G.free π).card := by
  have idv (v : V) :
      bit (Out G.frame π (.inl (.inl v))) = 1 - (if v ∈ G.free π then (1 : ℚ) else 0) := by
    by_cases h : Out G.frame π (.inl (.inl v)) <;> simp [bit,h]
  simp_rw [idv]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter]
  simp [free]

variable [Fintype E]
theorem count_eq (hm : Maximal G.frame π) :
    count G.frame π = (Fintype.card V : ℚ) + Fintype.card E - (G.free π).card := by
  have h1 (e : E) : bit (Out G.frame π (.inl (.inr e))) = 1 := bit_on (G.guard π hm e)
  have h2 (p : Port E) : bit (Out G.frame π (.inr p)) = 0 := bit_off (G.no_port π p)
  unfold count
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [h1,h2,G.hits π]
  simp
  ring

#print axioms guard
#print axioms port_owner
#print axioms extract
#print axioms count_eq
end Alpha.Graph
