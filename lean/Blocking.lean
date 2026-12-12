import Market

noncomputable section
open scoped Classical
namespace Alpha
variable {D : Scale} {U : Type}
variable (G : Frame U) (T : Tags D U) (π : Equiv.Perm U)

/-- Columns use the reversed frame on the same copies. -/
def Stable : Prop := ∀ i j, D.a * val G T i j ≤ val G T i (π i) ∨
    D.a * val G.turn T j i ≤ val G.turn T j (π.symm j)
def Out (i : U) := G.edge i (π i)
def In (i : U) := G.edge (π.symm i) i
def Normal : Prop := ∀ i, π i = i ∨ Out G π i ∨ In G π i
def Maximal : Prop := ∀ i j, G.edge i j → Out G π i ∨ In G π j

theorem deviation {i j : U} (h : i ≠ j) (ne : ¬ G.edge i j) :
    val G T i j < D.a * val G T i i := by
  rw [fill G T h ne,self]
  have hh := mul_le_mul_of_nonneg_left (private_ge G T i) D.apos.le
  linarith [T.cap i,T.cap j,D.tiny]

theorem forced {i j k : U} (he : G.edge i j) (ne : ¬ G.edge i k) :
    val G T i k < D.a * val G T i j := by
  have hd : val G T i k ≤ T.small i := by
    by_cases h : i = k
    · subst k; rw [self,diag,if_pos (G.src he)]
    · have hh := fills_low G T h ne
      rw [diag,if_pos (G.src he)] at hh
      exact hh.le
  rw [high G T he]
  have hw : D.a ≤ D.a * (1 + T.t i + T.t j) := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ 1 + T.t i + T.t j by
      linarith [T.nn i,T.nn j]) D.apos.le
  exact lt_of_le_of_lt hd ((T.small_lt i).trans_le hw)

theorem high_safe {i j k : U} (he : G.edge i j) (hk : G.edge i k) :
    D.a * val G T i j ≤ val G T i k := by
  rw [high G T he,high G T hk]
  have hh := mul_le_mul_of_nonneg_left
    (show 1 + T.t i + T.t j ≤ 1 + 2 * D.d by linarith [T.cap i,T.cap j]) D.apos.le
  linarith [D.high,T.nn i,T.nn k]

theorem safe {i k : U} (hk : G.edge i k) :
    D.a * val G T i i ≤ val G T i k := by
  rw [self]
  have hpos : 0 ≤ diag G T i := by simpa using (positive G T i i).le
  have h := mul_le_mul_of_nonneg_right D.a1 hpos
  linarith [highs_above G T hk]

theorem stable_iff : Stable G T π ↔ Normal G π ∧ Maximal G π := by
  constructor
  · intro h
    constructor
    · intro i
      by_cases hfix : π i = i
      · exact Or.inl hfix
      right
      by_cases ho : Out G π i
      · exact Or.inl ho
      right
      by_contra hi
      have hsym : i ≠ π.symm i := fun e => hfix ((congrArg π e).trans (π.apply_symm_apply i))
      exact (h i i).elim (not_le_of_gt (deviation G T (Ne.symm hfix) ho))
        (not_le_of_gt (deviation G.turn T hsym hi))
    · intro i j he
      by_cases ho : Out G π i
      · exact Or.inl ho
      right
      by_contra hi
      exact (h i j).elim (not_le_of_gt (forced G T he ho))
        (not_le_of_gt (forced G.turn T (i := j) (j := i) (k := π.symm j) he hi))
  · rintro ⟨hn,hm⟩ i j
    by_cases e : i = j
    · subst j
      rcases hn i with hf|ho|hi
      · left; rw [hf]
        simpa using mul_le_mul_of_nonneg_right D.a1 (positive G T i i).le
      · exact Or.inl (safe G T ho)
      · exact Or.inr (safe G.turn T hi)
    by_cases he : G.edge i j
    · rcases hm i j he with ho|hi
      · exact Or.inl (high_safe G T he ho)
      · exact Or.inr (high_safe G.turn T he hi)
    · left
      rw [fill G T e he]
      have hh := mul_le_mul_of_nonneg_left
        (show D.s + T.t i + T.t j ≤ D.s + 2 * D.d by linarith [T.cap i,T.cap j]) D.apos.le
      exact hh.trans (D.slack.trans (above G T i (π i)))

#print axioms stable_iff
end Alpha
