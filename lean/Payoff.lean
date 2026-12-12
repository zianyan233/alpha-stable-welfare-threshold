import Blocking

noncomputable section
open scoped Classical
namespace Alpha
variable {D : Scale} {U : Type}
variable (G : Frame U) (T : Tags D U) (π : Equiv.Perm U)

def bit (p : Prop) : ℚ := if p then 1 else 0
theorem bit_on {p : Prop} (h : p) : bit p = 1 := if_pos h
theorem bit_off {p : Prop} (h : ¬ p) : bit p = 0 := if_neg h

def surplus (i j : U) : ℚ := val G T i j + val G.turn T j i
theorem diag_total (i : U) : surplus G T i i = D.P + 4 * T.t i := by
  by_cases hm : G.main i
  · simpa [surplus,diag,Frame.turn,hm] using T.total i
  · simpa [surplus,diag,Frame.turn,hm,add_comm] using T.total i

theorem profit (hn : Normal G π) (i : U) :
    surplus G T i (π i) =
    D.P + 2 * T.t i + 2 * T.t (π i) +
    (2 - D.P) * bit (Out G π i) + (2 * D.s - D.P) * bit (In G π i) := by
  rcases hn i with e|ho|hi
  · have eo : ¬ Out G π i := by unfold Out; rw [e]; exact G.loop i
    have ei : ¬ In G π i := by
      have es : π.symm i = i := by apply π.injective; rw [π.apply_symm_apply,e]
      unfold In; rw [es]; exact G.loop i
    rw [bit_off eo,bit_off ei,e,diag_total]; ring
  · have ei : ¬ In G π i := fun h => G.dst h (G.src ho)
    rw [bit_on ho,bit_off ei,surplus,high G T ho,
      high G.turn T (i := π i) (j := i) ho]
    ring
  · have eo : ¬ Out G π i := fun h => G.dst hi (G.src h)
    have h : i ≠ π i := by
      intro e
      have ee := (congrArg π.symm e).trans (π.symm_apply_apply i)
      exact G.apart hi ee
    rw [bit_off eo,bit_on hi,surplus,fill G T h eo,fill G.turn T (Ne.symm h) eo]
    ring

variable [Fintype U]
def SW := ∑ i, surplus G T i (π i)
def base := ∑ i, (D.P + 4 * T.t i)
def count := ∑ i, bit (Out G π i)

theorem welfare (hs : Stable G T π) :
    SW G T π = base T - D.penalty * count G π := by
  have hn := ((stable_iff G T π).mp hs).1
  have hcnt : (∑ i, bit (In G π i)) = count G π := by
    have fe (i : U) : bit (In G π i) = bit (Out G π (π.symm i)) := by
      simp only [In,Out,π.apply_symm_apply]
    simp_rw [fe]
    exact Equiv.sum_comp π.symm (fun i => bit (Out G π i))
  unfold SW
  simp_rw [profit G T π hn]
  unfold base Scale.penalty
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcnt,Equiv.sum_comp π T.t]
  unfold count
  ring

#print axioms profit
#print axioms welfare
end Alpha
