import Transfer
namespace Promise
variable {I : Type} {A : Family I} {f : Fn I} {k : Nat}
def Agree (l : List I) (x y : Word I) := ∀ i ∈ l, x i = y i
def Cert {α : Type} (domain : Word I → Prop) (g : Word I → α) (x : Word I) (l : List I) :=
  ∀ y, domain y → Agree l x y → g y = g x
def TC (A : Family I) (f : Fn I) (k : Nat) :=
  ∀ x, Legal A x → ∃ l, l.length ≤ k ∧ Cert (Legal A) (output f) x l
def BC (A : Family I) (f : Fn I) (k : Nat) :=
  ∀ x, Legal A x → ∀ b, ∃ l, l.length ≤ k ∧ Cert (slice x) (test f b) x l

theorem certLower (h : TC A f k) : BC A f k := by
  intro x hx b
  obtain ⟨l,c,e⟩ := h x hx
  exact ⟨l,c,fun y hy u => congrFun (e y (by unfold Legal; rw [hy]; exact hx) u) b⟩

-- Only stable symbols need to be set in a positive certificate.
def Forces (f : Fn I) (x : Word I) (b : Bool) (l : List I) :=
  ∀ y : Word I, (∀ i ∈ l, x i ≠ none → x i = y i) → Stable f y b

theorem positive (h : BC A f k) {x b} (hx : Legal A x) (a : Stable f x b) :
    ∃ l, l.length ≤ k ∧ Forces f x b l := by
  obtain ⟨l,c,e⟩ := h x hx b
  refine ⟨l,c,?_⟩
  intro y agree z hz
  have same : Agree l x (restrictFace x z) := by
    intro i hi
    cases u : x i with
    | none => simp [restrictFace,u]
    | some v =>
      have eq := agree i hi (by simp [u])
      have := hz i v (eq.symm.trans u)
      simp [restrictFace,u,this]
  have eq := e _ (restricted x z).1 same
  have g : test f b (restrictFace x z) := eq.symm ▸ (show test f b x from a)
  exact g z (restricted x z).2

theorem negative (h : BC A f k) {x : Word I} {b} (a : ¬Stable f x b) :
    ∃ l, l.length ≤ k ∧ ∀ y, Agree l x y → ¬Stable f y b := by
  obtain ⟨z,hz,g⟩ := witness a
  obtain ⟨l,c,e⟩ := h (word z) (legalWord _ _) b
  refine ⟨l,c,?_⟩
  intro y agree st
  have eq := e (word (fill y z)) (by funext i; simp [Mask,word]) (by
    intro i hi; unfold word fill; rw [← agree i hi]
    cases u : x i with
    | none => rfl
    | some v => simp [hz i v u])
  apply g; apply pureTest.mp; rw [← eq]; exact pureTest.mpr (st _ (filled _ _))

theorem certUpper (h : BC A f k) : TC A f (2*k) := by
  intro x hx
  by_cases a : ∃ b, Stable f x b
  · obtain ⟨b,hb⟩ := a
    obtain ⟨l,c,e⟩ := positive h hx hb
    refine ⟨l,by omega,fun y _ g => ?_⟩
    have d := e y (fun i hi _ => g i hi)
    funext v; apply propext
    exact ⟨fun u => unique d u ▸ hb,fun u => unique hb u ▸ d⟩
  obtain ⟨l,c,e⟩ := negative h (x:=x) (b:=false) (fun u => a ⟨_,u⟩)
  obtain ⟨r,d,g⟩ := negative h (x:=x) (b:=true) (fun u => a ⟨_,u⟩)
  refine ⟨l++r,by rw [List.length_append]; omega,?_⟩
  intro y _ eq; funext b; apply propext
  refine ⟨fun u => ?_,fun u => (a ⟨b,u⟩).elim⟩
  cases b
  · exact (e y (fun i hi => eq i (List.mem_append.mpr (.inl hi))) u).elim
  exact (g y (fun i hi => eq i (List.mem_append.mpr (.inr hi))) u).elim
#print axioms certLower
#print axioms certUpper
end Promise

-- Reports for the named results.
#print axioms Promise.positive
#print axioms Promise.negative
