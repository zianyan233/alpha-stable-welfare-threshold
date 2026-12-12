import Bridge

noncomputable section
open scoped Classical
namespace Alpha

/-- Input described by incidences. We need only that no vertex is isolated. -/
structure Graph (V E : Type) where
  vertex : E → Bool → V
  atV : V → E × Bool
  connects : ∀ v, vertex (atV v).1 (atV v).2 = v

abbrev Port (E : Type) := E × Option Bool
abbrev Site (V E : Type) := (V ⊕ E) ⊕ Port E

namespace Graph
variable {V E : Type} (G : Graph V E)
def Independent (I : Finset V) : Prop :=
  ∀ e, G.vertex e false ∈ I → G.vertex e true ∉ I

def adj : V ⊕ E → Port E → Prop
  | .inl v, p => ∃ b, p.2 = some b ∧ G.vertex p.1 b = v
  | .inr e, p => p.1 = e

def frame : Frame (Site V E) := bip G.adj
variable (I : Finset V)
def port (e : E) : Option Bool :=
  if G.vertex e false ∈ I then some false
  else if G.vertex e true ∈ I then some true else none

theorem port_iff (hi : G.Independent I) (e : E) (b : Bool) :
    G.port I e = some b ↔ G.vertex e b ∈ I := by
  by_cases h : G.vertex e false ∈ I
  · cases b <;> simp [port,h,hi e h]
  · cases b <;> simp [port,h]

def choose : V ⊕ E → Option (Port E)
  | .inl v => if v ∈ I then none else some ((G.atV v).1, some (G.atV v).2)
  | .inr e => some (e,G.port I e)

theorem claims {v : V} {p : Port E} (h : G.choose I (.inl v) = some p) :
    v ∉ I ∧ G.adj (.inl v) p := by
  by_cases hv : v ∈ I
  · simp [choose,hv] at h
  · simp only [choose,hv,if_false,Option.some.injEq] at h
    subst p
    exact ⟨hv,(G.atV v).2,rfl,G.connects v⟩

theorem disjoint (hi : G.Independent I) {v : V} {e : E} {p : Port E}
    (h : G.choose I (.inl v) = some p) (h' : G.choose I (.inr e) = some p) : False := by
  simp only [choose,Option.some.injEq] at h'
  subst p
  obtain ⟨hn,b,hb,hv⟩ := G.claims I h
  apply hn
  rw [← hv]
  exact (G.port_iff I hi e b).mp hb

def route (hi : G.Independent I) : Cover G.adj where
  f := G.choose I
  valid := by
    rintro (v|e) p h
    · exact (G.claims I h).2
    · simp only [choose,Option.some.injEq] at h
      subst p; rfl
  unique := by
    rintro (v|e) (w|d) p h h'
    · obtain ⟨_,b,hb,hv⟩ := G.claims I h
      obtain ⟨_,c,hc,hw⟩ := G.claims I h'
      have he := Option.some.inj (hb.symm.trans hc)
      subst c; rw [← hv,← hw]
    · exact False.elim (G.disjoint I hi h h')
    · exact False.elim (G.disjoint I hi h' h)
    · simp only [choose,Option.some.injEq] at h h'
      have he := congrArg Prod.fst (h.trans h'.symm)
      exact congrArg Sum.inr he
  maximal := by
    rintro (v|e) ⟨d,k⟩ h
    · obtain ⟨b,hb,hv⟩ := h
      change k = some b at hb
      change G.vertex d b = v at hv
      subst k; subst v
      by_cases hm : G.vertex d b ∈ I
      · right; refine ⟨.inr d,?_⟩
        simp only [choose,(G.port_iff I hi d b).mpr hm]
      · left; simp [choose,hm]
    · exact Or.inl ⟨_,rfl⟩

theorem realized {D : Scale} (hi : G.Independent I) (T : Tags D (Site V E)) :
    ∃ π, Stable G.frame T π ∧ ∀ v, ¬ Out G.frame π (.inl (.inl v)) ↔ v ∈ I := by
  let C := G.route I hi
  refine ⟨C.perm,C.stable T,?_⟩
  intro v
  by_cases hv : v ∈ I
  · have he : C.perm (.inl (.inl v)) = .inl (.inl v) := by
      change C.mate (.inl (.inl v)) = _
      simp [Cover.mate,C,route,choose,hv]
    rw [Out,he]
    exact iff_of_true (G.frame.loop _) hv
  · have he : C.f (.inl v) = some ((G.atV v).1, some (G.atV v).2) := by
      simp [C,route,choose,hv]
    exact iff_of_false (not_not.mpr (C.out he)) hv

#print axioms port_iff
#print axioms route
#print axioms realized
end Graph
end Alpha
