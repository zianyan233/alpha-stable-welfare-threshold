import Market

noncomputable section
open scoped Classical
namespace Alpha
variable {U : Type} {D : Scale}
variable (G : Frame U) (T : Tags D U)

/-- There is one common score table, even when valuations are asymmetric.
    Lower the private value of each copy to its partner's value: the
    copies see no high edge, and still prefer that partner to all fillers. -/
def rank (i j : U) := if i = j then T.small i else val G T i j

theorem transpose (i j : U) : rank G.turn T j i = rank G T i j := by
  by_cases h : i = j
  · subst j; simp [rank]
  simp only [rank,h,Ne.symm h,if_false,val,Frame.turn]
  by_cases he : G.edge i j <;> simp [he,add_right_comm]

theorem order_diag {i j : U} (h : i ≠ j) :
    (val G T i i < val G T i j ∧ rank G T i i < rank G T i j) ∨
    (val G T i j < val G T i i ∧ rank G T i j < rank G T i i) := by
  simp only [rank,self,h,if_true,if_false]
  by_cases he : G.edge i j
  · left
    have z := highs_above G T he
    exact ⟨z,by simpa only [diag,G.src he,if_true] using z⟩
  · right
    exact ⟨fills_low G T h he,by rw [fill G T h he]; linarith [T.small_ge i,D.floor,T.cap i,T.cap j]⟩

theorem rank_rows (i j k : U) : val G T i j < val G T i k ↔ rank G T i j < rank G T i k := by
  by_cases hj : i = j
  · subst j
    by_cases hk : i = k
    · subst k; simp
    rcases order_diag G T hk with ⟨a,b⟩|⟨a,b⟩
    · exact iff_of_true a b
    · exact iff_of_false a.not_gt b.not_gt
  by_cases hk : i = k
  · subst k
    rcases order_diag G T hj with ⟨a,b⟩|⟨a,b⟩
    · exact iff_of_false a.not_gt b.not_gt
    · exact iff_of_true a b
  simp only [rank,hj,hk,if_false]

theorem rank_cols (i j k : U) :
    val G.turn T i j < val G.turn T i k ↔ rank G T j i < rank G T k i := by
  rw [rank_rows,transpose,transpose]

#print axioms rank_rows
#print axioms rank_cols
end Alpha
