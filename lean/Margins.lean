import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Classical
namespace Alpha

/-- Hubs have value 1; a private pair gives the original endpoint μ*β, its copy β.
    s is the filler level and d is a bound on the additive tags. -/
structure Scale where
  μ : ℚ
  a : ℚ
  β : ℚ
  s : ℚ
  d : ℚ
  mu : 0 < μ
  mu1 : μ ≤ 1
  apos : 0 < a
  a1 : a ≤ 1
  bpos : 0 < β
  spos : 0 < s
  dnn : 0 ≤ d
  gap : 1 + s < (1 + μ) * β
  weak : μ * β + 4 * d < a
  tiny : s + 2 * d < a * (μ * β)
  slack : a * (s + 2 * d) ≤ s
  high : a * (1 + 2 * d) ≤ 1

/-- All strict margins exist throughout, and only the strictification budget
    needs to vanish at a = 1. -/
theorem parameters (μ a : ℚ) (hm : 0 < μ) (hm1 : μ ≤ 1)
    (ha : μ / (1 + μ) < a) (ha1 : a ≤ 1) :
    ∃ D : Scale, D.μ = μ ∧ D.a = a ∧ (a < 1 → 0 < D.d) := by
  have hp : 0 < 1 + μ := by linarith
  have bm : 1 / (1 + μ) < a / μ := by
    apply (lt_div_iff₀ hm).mpr
    rwa [one_div, inv_mul_eq_div]
  let β := (1 / (1 + μ) + a / μ) / 2
  have b1 : 1 / (1 + μ) < β := by dsimp [β]; linarith
  have b2 : β < a / μ := by dsimp [β]; linarith
  have bp : 0 < β := lt_trans (one_div_pos.mpr hp) b1
  have ab : μ * β < a := by simpa [mul_comm] using (lt_div_iff₀ hm).mp b2
  have pb : 1 < (1 + μ) * β := by simpa [mul_comm] using (div_lt_iff₀ hp).mp b1
  have ap : 0 < a := lt_trans (mul_pos hm bp) ab
  have tg : 0 < a * (μ * β) := mul_pos ap (mul_pos hm bp)
  let s := min ((1+μ)*β - 1) (a*(μ*β)) / 2
  have sp : 0 < s := half_pos (lt_min (sub_pos.mpr pb) tg)
  have sb : 2*s ≤ (1+μ)*β - 1 := by dsimp [s]; linarith [min_le_left ((1+μ)*β-1) (a*(μ*β))]
  have st : 2*s ≤ a*(μ*β) := by dsimp [s]; linarith [min_le_right ((1+μ)*β-1) (a*(μ*β))]
  let d := min (min (a-μ*β) s) (min ((1-a)*s) (1-a)) / 8
  have d0 : 0 ≤ d := by
    have ax : 0 ≤ 1 - a := by linarith
    exact div_nonneg (le_min (le_min (sub_nonneg.mpr ab.le) sp.le)
      (le_min (mul_nonneg ax sp.le) ax)) (by norm_num)
  have dt (h : a < 1) : 0 < d := by
    exact div_pos (lt_min (lt_min (sub_pos.mpr ab) sp)
      (lt_min (mul_pos (sub_pos.mpr h) sp) (sub_pos.mpr h))) (by norm_num)
  have bounds : 8*d ≤ a-μ*β ∧ 8*d ≤ s ∧ 8*d ≤ (1-a)*s ∧ 8*d ≤ 1-a := by
    have hl : 8*d ≤ min (a-μ*β) s := by
      dsimp [d]; linarith [min_le_left (min (a-μ*β) s) (min ((1-a)*s) (1-a))]
    have hr : 8*d ≤ min ((1-a)*s) (1-a) := by
      dsimp [d]; linarith [min_le_right (min (a-μ*β) s) (min ((1-a)*s) (1-a))]
    exact ⟨(le_min_iff.mp hl).1,(le_min_iff.mp hl).2,le_min_iff.mp hr⟩
  obtain ⟨g1,g2,g3,g4⟩ := bounds
  have ad : a*d ≤ d := by simpa using mul_le_mul_of_nonneg_right ha1 d0
  exact ⟨⟨μ,a,β,s,d,hm,hm1,ap,ha1,bp,sp,d0,by linarith,by linarith,by linarith,
    by linarith,by linarith⟩,rfl,rfl,dt⟩

variable (D : Scale)
def Scale.P := (1 + D.μ) * D.β
def Scale.penalty := 2 * (D.P - 1 - D.s)
theorem Scale.cost_pos : 0 < D.penalty := by
  unfold Scale.penalty Scale.P
  linarith [D.gap]

theorem Scale.low : D.μ * D.β ≤ D.β := by
  simpa using mul_le_mul_of_nonneg_right D.mu1 D.bpos.le

theorem Scale.floor : D.s + 2 * D.d < D.μ * D.β :=
  lt_of_lt_of_le D.tiny (by simpa using mul_le_mul_of_nonneg_right D.a1 (mul_pos D.mu D.bpos).le)

theorem Scale.sep : D.s + 2 * D.d < 1 := by
  linarith [D.floor,D.weak,D.a1,D.dnn]

variable {U : Type}
structure Tags (D : Scale) (U : Type) where
  t : U → ℚ
  nn : ∀ i, 0 ≤ t i
  cap : ∀ i, t i ≤ D.d
  strict : D.a < 1 → Function.Injective t

def labels (D : Scale) (U : Type) [Fintype U] (hd : D.a < 1 → 0 < D.d) : Tags D U where
  t i := D.d * ((Fintype.equivFin U i).val : ℚ) / (Fintype.card U + 1)
  nn i := div_nonneg (mul_nonneg D.dnn (by positivity)) (by positivity)
  cap i := by
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < Fintype.card U + 1)).mpr
    have h : ((Fintype.equivFin U i).val : ℚ) < Fintype.card U := by
      exact_mod_cast (Fintype.equivFin U i).isLt
    exact mul_le_mul_of_nonneg_left (by linarith) D.dnn
  strict h i j hij := by
    have hz := hd h
    have hc : (0 : ℚ) < Fintype.card U + 1 := by positivity
    have he : ((Fintype.equivFin U i).val : ℚ) = (Fintype.equivFin U j).val := by
      exact mul_left_cancel₀ hz.ne' ((div_left_inj' hc.ne').mp hij)
    exact (Fintype.equivFin U).injective (Fin.ext (by exact_mod_cast he))

#print axioms parameters
#print axioms Scale.cost_pos
end Alpha
