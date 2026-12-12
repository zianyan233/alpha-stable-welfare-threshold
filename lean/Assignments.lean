import Dichotomy

noncomputable section
open scoped Classical
namespace Alpha

/-- A possibly incomplete matching: both arrows represented, and a missing arrow is a lonely agent. -/
structure Assignment (U : Type) where
  row : U → Option U
  col : U → Option U
  paired : ∀ i j, row i = some j ↔ col j = some i

variable {D : Scale} {U : Type} (G : Frame U) (T : Tags D U)
def received (i : U) (j : Option U) : ℚ := (j.map (val G T i)).getD 0

def Feasible (M : Assignment U) := ∀ i j, D.a * val G T i j ≤ received G T i (M.row i) ∨
    D.a * val G.turn T j i ≤ received G.turn T j (M.col j)

def assignment (π : Equiv.Perm U) : Assignment U where
  row i := some (π i)
  col j := some (π.symm j)
  paired i j := by rw [Option.some.injEq,Option.some.injEq,← π.eq_symm_apply,eq_comm]

theorem full (π : Equiv.Perm U) : Feasible G T (assignment π) ↔ Stable G T π := Iff.rfl

variable [Fintype U]
theorem onto (M : Assignment U) (hs : Feasible G T M) (i : U) : ∃ j, M.row i = some j := by
  cases hi : M.row i with
  | some j => exact ⟨j,rfl⟩
  | none =>
    have hc (j : U) : ∃ k, M.col j = some k := by
      cases hj : M.col j with
      | some k => exact ⟨k,rfl⟩
      | none =>
        have bad := hs i j
        rw [hi,hj] at bad
        exact False.elim (bad.elim (not_le_of_gt (mul_pos D.apos (positive G T i j)))
          (not_le_of_gt (mul_pos D.apos (positive G.turn T j i))))
    let f := fun j => (hc j).choose
    have hf (j : U) : M.row (f j) = some j := (M.paired _ _).mpr (hc j).choose_spec
    have hinj : Function.Injective f := by
      intro a b h
      have hh := hf a
      rw [h,hf] at hh
      exact (Option.some.inj hh).symm
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective hinj i
    have hj' := hf j
    rw [hj,hi] at hj'
    contradiction

theorem complete (M : Assignment U) (hs : Feasible G T M) :
    ∃ π, M = assignment π ∧ Stable G T π := by
  let f := fun i => (onto G T M hs i).choose
  have hrow (i : U) : M.row i = some (f i) := (onto G T M hs i).choose_spec
  have hcol (i : U) : M.col (f i) = some i := (M.paired _ _).mp (hrow i)
  have hinj : Function.Injective f := by
    intro a b h
    have hh := hcol a
    rw [h,hcol] at hh
    exact (Option.some.inj hh).symm
  let π := Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
  have hr : M.row = (assignment π).row := funext hrow
  have hc : M.col = (assignment π).col := by
    funext j
    have hx : M.col (π (π.symm j)) = some (π.symm j) := hcol _
    rw [π.apply_symm_apply] at hx
    exact hx
  have he : M = assignment π := by
    cases M
    simp only [assignment] at hr hc ⊢
    simp [hr,hc]
  exact ⟨π,he,(full G T π).mp (he ▸ hs)⟩

def objective (M : Assignment U) := ∑ i, (M.row i |>.map (surplus G T i) |>.getD 0)

theorem from_assignments {V E : Type} [Fintype V] [Fintype E] (H : Graph V E)
    (t : Tags D (Site V E)) (k : ℕ) :
    (∃ M, Feasible H.frame t M ∧ Graph.target t k ≤ objective H.frame t M) ↔
    ∃ I, H.Independent I ∧ k ≤ I.card := by
  rw [← H.decision t k]
  constructor
  · rintro ⟨M,hs,hw⟩
    obtain ⟨π,rfl,hπ⟩ := complete H.frame t M hs
    exact ⟨π,hπ,hw⟩
  · rintro ⟨π,hs,hw⟩
    exact ⟨assignment π, hs,hw⟩

#print axioms full
#print axioms complete
#print axioms from_assignments
end Alpha
