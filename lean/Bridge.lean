import Blocking

noncomputable section
open scoped Classical
namespace Alpha
variable {D : Scale} {A B : Type}

def bip (E : A → B → Prop) : Frame (A ⊕ B) where
  main := fun u => u.isLeft
  edge
    | .inl a, .inr b => E a b
    | _, _ => False
  src := by rintro (a|b) (a'|b') h <;> simp_all
  dst := by rintro (a|b) (a'|b') h <;> simp_all

/-- An injection on a subset on a bipartite graph which meets every edge. -/
structure Cover (E : A → B → Prop) where
  f : A → Option B
  valid : ∀ {a b}, f a = some b → E a b
  unique : ∀ {a a' b}, f a = some b → f a' = some b → a = a'
  maximal : ∀ {a b}, E a b → (∃ y, f a = some y) ∨ (∃ x, f x = some b)

namespace Cover
variable {E : A → B → Prop} (C : Cover E)

def mate : A ⊕ B → A ⊕ B
  | .inl a => match C.f a with
    | none => .inl a
    | some b => .inr b
  | .inr b => if h : ∃ x, C.f x = some b then .inl h.choose else .inr b

theorem left {a : A} {b : B} (h : C.f a = some b) : C.mate (.inl a) = .inr b := by
  simp [mate,h]

theorem right {a : A} {b : B} (h : C.f a = some b) : C.mate (.inr b) = .inl a := by
  have hx : ∃ x, C.f x = some b := ⟨_,h⟩
  simp only [mate,dif_pos hx]
  exact congrArg Sum.inl (C.unique hx.choose_spec h)

theorem invol : Function.Involutive C.mate := by
  rintro (a|b)
  · cases h : C.f a with
    | none => simp [mate,h]
    | some b => rw [C.left h,C.right h]
  · by_cases he : ∃ a, C.f a = some b
    · obtain ⟨a,h⟩ := he
      rw [C.right h,C.left h]
    · simp [mate,he]

def perm : Equiv.Perm (A ⊕ B) := ⟨C.mate,C.mate,C.invol,C.invol⟩

theorem out {a : A} {b : B} (h : C.f a = some b) : Out (bip E) C.perm (.inl a) := by
  change (bip E).edge (.inl a) (C.mate (.inl a))
  rw [C.left h]
  exact C.valid h

theorem into {a : A} {b : B} (h : C.f a = some b) : In (bip E) C.perm (.inr b) := by
  change (bip E).edge (C.mate (.inr b)) (.inr b)
  rw [C.right h]
  exact C.valid h

theorem stable (T : Tags D (A ⊕ B)) : Stable (bip E) T C.perm := by
  apply (stable_iff _ _ _).mpr
  constructor
  · rintro (a|b)
    · cases h : C.f a with
      | none => left; change C.mate (.inl a) = _; simp [mate,h]
      | some b => exact Or.inr (Or.inl (C.out h))
    · by_cases he : ∃ x, C.f x = some b
      · exact Or.inr (Or.inr (C.into he.choose_spec))
      · left; change C.mate (.inr b) = _; simp [mate,he]
  · rintro (a|b) (a'|b') h
    · contradiction
    · rcases C.maximal (a := a) (b := b') h with ⟨_,hy⟩|⟨_,hx⟩
      · exact Or.inl (C.out hy)
      · exact Or.inr (C.into hx)
    · contradiction
    · contradiction

#print axioms invol
#print axioms stable
end Cover
end Alpha
