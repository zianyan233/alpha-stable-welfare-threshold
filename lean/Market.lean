import Margins

noncomputable section
open scoped Classical
namespace Alpha

structure Frame (U : Type) where
  main : U → Prop
  edge : U → U → Prop
  src : ∀ {i j}, edge i j → main i
  dst : ∀ {i j}, edge i j → ¬ main j

variable {D : Scale} {U : Type}
namespace Frame
variable (G : Frame U)

def turn : Frame U where
  main i := ¬ G.main i
  edge j i := G.edge i j
  src h := G.dst h
  dst h h' := h' (G.src h)

theorem apart {i j : U} (h : G.edge i j) : i ≠ j := by
  rintro rfl
  exact G.dst h (G.src h)

theorem loop (i : U) : ¬ G.edge i i := fun h => G.apart h rfl
end Frame

namespace Tags
variable (T : Tags D U)
def large (i : U) := D.β + 4 * T.t i / (1 + D.μ)
def small (i : U) := D.μ * T.large i

theorem large_ge (i : U) : D.β ≤ T.large i := by
  have hr := T.nn i
  have hm := D.mu
  unfold large
  exact le_add_of_nonneg_right (by positivity)

theorem small_ge (i : U) : D.μ * D.β ≤ T.small i :=
  mul_le_mul_of_nonneg_left (T.large_ge i) D.mu.le

theorem small_le (i : U) : T.small i ≤ T.large i := by
  simpa [small] using mul_le_mul_of_nonneg_right D.mu1 (D.bpos.le.trans (T.large_ge i))

theorem small_lt (i : U) : T.small i < D.a := by
  have hp : 0 < 1 + D.μ := by linarith [D.mu]
  have hv : D.μ * (4 * T.t i / (1 + D.μ)) ≤ 4 * T.t i := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith [T.nn i]
  unfold small large
  linarith [T.cap i, D.weak]

theorem total (i : U) : T.small i + T.large i = D.P + 4 * T.t i := by
  have hp : 0 < 1 + D.μ := by linarith [D.mu]
  unfold small large Scale.P
  field_simp
  ring
end Tags

variable (G : Frame U) (T : Tags D U)
def diag (i : U) := if G.main i then T.small i else T.large i
def val (i j : U) : ℚ :=
  if i = j then diag G T i
  else if G.edge i j then 1 + T.t i + T.t j else D.s + T.t i + T.t j

@[simp] theorem self (i : U) : val G T i i = diag G T i := if_pos rfl

theorem private_ge (i : U) : D.μ * D.β ≤ diag G T i := by
  unfold diag
  split
  · exact T.small_ge i
  · exact (T.small_ge i).trans (T.small_le i)

theorem high {i j : U} (h : G.edge i j) :
    val G T i j = 1 + T.t i + T.t j := by
  simp [val,G.apart h,h]

theorem fill {i j : U} (h : i ≠ j) (ne : ¬ G.edge i j) :
    val G T i j = D.s + T.t i + T.t j := by
  simp [val,h,ne]

theorem above (i j : U) : D.s ≤ val G T i j := by
  by_cases h : i = j
  · subst j
    rw [self]; linarith [private_ge G T i,D.floor,D.dnn]
  by_cases he : G.edge i j
  · rw [high G T he]; linarith [T.nn i,T.nn j,D.sep,D.dnn]
  · rw [fill G T h he]; linarith [T.nn i,T.nn j]

theorem positive (i j : U) : 0 < val G T i j :=
  D.spos.trans_le (above G T i j)

theorem bounded (i j : U) : D.μ * val G.turn T j i ≤ val G T i j ∧
    D.μ * val G T i j ≤ val G.turn T j i := by
  by_cases h : i = j
  · subst j
    rw [self,self]
    have he : D.μ * T.small i ≤ T.large i :=
      (mul_le_mul_of_nonneg_left (T.small_le i) D.mu.le).trans (T.small_le i)
    have hh : D.μ * T.large i ≤ T.small i := le_rfl
    by_cases hm : G.main i
    · simp only [diag,Frame.turn,hm,not_true_eq_false,if_false,if_true]
      exact ⟨hh,he⟩
    · simp only [diag,Frame.turn,hm,not_false_eq_true,if_false,if_true]
      exact ⟨he,hh⟩
  have he : val G.turn T j i = val G T i j := by
    simp only [val,h,Ne.symm h,if_false,Frame.turn]
    by_cases hk : G.edge i j <;> simp [hk, add_right_comm]
  rw [he]
  have h1 : D.μ * val G T i j ≤ val G T i j := by
    simpa using mul_le_mul_of_nonneg_right D.mu1 (positive G T i j).le
  exact ⟨h1,h1⟩

theorem tight (i : U) : val G T i i = D.μ * val G.turn T i i ∨
    val G.turn T i i = D.μ * val G T i i := by
  by_cases h : G.main i <;> simp [diag,Frame.turn,h,Tags.small]

theorem fills_low {i j : U} (h : i ≠ j) (ne : ¬ G.edge i j) :
    val G T i j < diag G T i := by
  rw [fill G T h ne]; linarith [private_ge G T i,T.cap i,T.cap j,D.floor]

theorem highs_above {i j : U} (he : G.edge i j) : diag G T i < val G T i j := by
  rw [high G T he,diag,if_pos (G.src he)]
  linarith [T.nn i,T.nn j,T.small_lt i,D.a1]

theorem rows_strict (ha : D.a < 1) (i : U) : Function.Injective (val G T i) := by
  have nc (j : U) (h : i ≠ j) : diag G T i ≠ val G T i j := by
    by_cases he : G.edge i j
    · exact (highs_above G T he).ne
    · exact (fills_low G T h he).ne'
  intro j k he
  by_cases hj : i = j
  · subst j; rw [self] at he
    exact by_contra fun h => nc k h he
  by_cases hk : i = k
  · subst k; rw [self] at he
    exact False.elim (nc j hj he.symm)
  by_cases ej : G.edge i j
  · by_cases ek : G.edge i k
    · rw [high G T ej, high G T ek] at he
      exact T.strict ha (add_left_cancel he)
    · exact False.elim ((lt_trans (fills_low G T hk ek) (highs_above G T ej)).ne he.symm)
  · by_cases ek : G.edge i k
    · exact False.elim ((lt_trans (fills_low G T hj ej) (highs_above G T ek)).ne he)
    · rw [fill G T hj ej,fill G T hk ek] at he
      exact T.strict ha (add_left_cancel he)

#print axioms Tags.total
#print axioms positive
#print axioms bounded
#print axioms tight
#print axioms rows_strict
end Alpha
