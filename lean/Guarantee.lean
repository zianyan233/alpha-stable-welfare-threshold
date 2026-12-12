import Assignments

noncomputable section
open scoped Classical
namespace Alpha
variable {D : Scale} {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (T : Tags D (Site V E))

include G in
theorem endpoints : Fintype.card V ≤ 2 * Fintype.card E := by
  have h : Function.Injective G.atV := by
    intro x y h
    exact ((G.connects x).symm.trans (congrArg (fun a : E × Bool => G.vertex a.1 a.2) h)).trans (G.connects y)
  simpa [mul_comm] using Fintype.card_le_of_injective _ h

theorem floor_base :
    (Fintype.card (Site V E) : ℚ) * D.P ≤ base T := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show D.P ≤ D.P + 4 * T.t i by linarith [T.nn i])
  simpa [base,nsmul_eq_mul] using h

theorem ceiling_base :
    base T ≤ (Fintype.card (Site V E) : ℚ) * (D.P + 4 * D.d) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show D.P + 4 * T.t i ≤ D.P + 4 * D.d by linarith [T.cap i])
  simpa [base,nsmul_eq_mul] using h

include G in
theorem target_pos [Nonempty V] (k : ℕ) : 0 < Graph.target T k := by
  have hn : 0 < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  have hv : (Fintype.card V : ℚ) ≤ 2 * (Fintype.card E : ℚ) := by exact_mod_cast endpoints G
  have hp : 0 < D.P := by unfold Scale.P; linarith [D.gap,D.spos]
  have hb := floor_base T
  rw [Graph.size] at hb
  push_cast at hb
  have ht : D.penalty < 2 * D.P := by unfold Scale.penalty; linarith [D.spos]
  have hh := mul_lt_mul_of_pos_right ht
    (show 0 < (Fintype.card V : ℚ) + Fintype.card E by positivity)
  unfold Graph.target
  linarith [mul_le_mul_of_nonneg_right hv hp.le,
    mul_nonneg D.cost_pos.le (Nat.cast_nonneg (α := ℚ) k)]

/-- Uniform approximation transfer; the size premise follows for a
    largest independent set on subcubic inputs by the greedy bound. -/
theorem transfer {p : ℕ} (size : Fintype.card (Site V E) ≤ 28*p)
    (small : p ≤ Fintype.card V) {δ : ℚ} (hd : 0 ≤ δ)
    (π : Equiv.Perm (Site V E)) (hs : Stable G.frame T π)
    (good : (1 - δ) * Graph.target T p ≤ SW G.frame T π) :
    D.penalty * ((p : ℚ) - (G.free π).card) ≤ δ * (28 * (D.P + 4 * D.d)) * p := by
  have hv : (Fintype.card (Site V E) : ℚ) ≤ 28 * (p : ℚ) := by exact_mod_cast size
  have hp : 0 < D.P + 4 * D.d := by unfold Scale.P; linarith [D.gap,D.spos,D.dnn]
  have cap := (ceiling_base T).trans (mul_le_mul_of_nonneg_right hv hp.le)
  have pv : (p : ℚ) ≤ Fintype.card V := by exact_mod_cast small
  have ht : Graph.target T p ≤ 28 * (p : ℚ) * (D.P + 4 * D.d) := by
    unfold Graph.target
    exact (sub_le_self _ (mul_nonneg D.cost_pos.le (sub_nonneg.mpr (pv.trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))))).trans cap
  rw [← Graph.target_diff T,← (G.recover T π hs).2]
  linarith [mul_le_mul_of_nonneg_left ht hd]

theorem fixed_instance [Nonempty V] (μ a : ℚ) (hm : 0 < μ) (hm1 : μ ≤ 1)
    (ha : μ / (1 + μ) < a) (ha1 : a ≤ 1) :
    ∃ D : Scale, ∃ t : Tags D (Site V E), D.μ = μ ∧ D.a = a ∧
    (∀ i j, 0 < val G.frame t i j ∧ 0 < val G.frame.turn t j i ∧
      μ * val G.frame t i j ≤ val G.frame.turn t j i ∧
      μ * val G.frame.turn t j i ≤ val G.frame t i j) ∧
    (∀ i, val G.frame t i i = μ * val G.frame.turn t i i ∨
      val G.frame.turn t i i = μ * val G.frame t i i) ∧
    (a < 1 → ∀ i, Function.Injective (val G.frame t i) ∧
      Function.Injective (val G.frame.turn t i)) ∧
    (∀ k, 0 < Graph.target t k ∧
      ((∃ M, Feasible G.frame t M ∧ Graph.target t k ≤ objective G.frame t M) ↔
        ∃ I, G.Independent I ∧ k ≤ I.card)) := by
  obtain ⟨D,rfl,rfl,hd⟩ := parameters μ a hm hm1 ha ha1
  let t := labels D (Site V E) hd
  refine ⟨D,t,rfl,rfl,?_,tight _ _,?_,fun k => ⟨target_pos G t k, from_assignments G t k⟩⟩
  · intro i j
    exact ⟨positive _ _ _ _,positive _ _ _ _,(bounded _ _ _ _).symm⟩
  · intro h i
    exact ⟨rows_strict _ _ h i,rows_strict _ _ h i⟩

#print axioms endpoints
#print axioms target_pos
#print axioms transfer
#print axioms fixed_instance
end Alpha
