import Degree

namespace Promise.Cube
variable {I : Type} [DecidableEq I]

noncomputable def toggle (a : SetI I) (x : Total I) : Total I := by
  classical
  exact fun i => if a i then !(x i) else x i

noncomputable def change (a : SetI I) (f : Vec (Total I)) : Vec (Total I) :=
  fun x => f (toggle a x) - f x

omit [DecidableEq I] in
theorem toggles (a b : SetI I) (x : Total I) :
    toggle a (toggle b x) = toggle b (toggle a x) := by
  classical
  funext i
  by_cases p : a i <;> by_cases q : b i <;> simp [toggle,p,q]

theorem toggles_flip (a : SetI I) (i : I) (x : Total I) :
    toggle a (flip i x) = flip i (toggle a x) := by
  funext j
  by_cases h : j = i
  · subst j; by_cases u : a i <;> simp [toggle,flip,u]
  by_cases u : a j <;> simp [toggle,flip,h,u]

theorem change_alt (a : SetI I) (f : Vec (Total I)) (l : List I) (x : Total I) :
    alt l (change a f) x = alt l f (toggle a x) - alt l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [alt,alt,alt,ih,ih,toggles_flip]; omega

-- Invariance under each single flip on a finite set implies invariance
-- under any simultaneous flip there.
theorem unchanged (v : Vec (Total I)) (u : List I) (x y : Total I)
    (ag : ∀ i, i ∉ u → x i = y i)
    (h : ∀ i, x i ≠ y i → ∀ z, v z = v (flip i z)) : v x = v y := by
  induction u generalizing x with
  | nil => rw [funext (show ∀ i, x i = y i from fun i => ag i (by simp))]
  | cons i u ih =>
    by_cases a : x i = y i
    · apply ih x _ h
      intro j hj
      by_cases ne : j = i
      · exact ne ▸ a
      exact ag j (by simp [ne,hj])
    have e : flip i x i = y i := by
      rw [flip_here]
      cases r : x i <;> cases t : y i <;> simp_all
    rw [h i a x]
    apply ih
    · intro j hj
      by_cases ne : j = i
      · exact ne ▸ e
      rw [flip_other ne]; exact ag j (by simp [ne,hj])
    intro j hj
    by_cases ne : j = i
    · exact (hj (ne ▸ e)).elim
    rw [flip_other ne] at hj
    exact h j hj

def Avoid (R a : SetI I) : SetI I := fun i => R i ∧ ¬a i

theorem lowerDegree {R a : SetI I} {d : Nat} {f : Vec (Total I)}
    (u : List I) (cov : ∀ i, i ∈ u)
    (deg : Degree R d f) (ok : ∀ i, a i → R i)
    (l : List I) (nd : l.Nodup) (m : ∀ i ∈ l, Avoid R a i) (b : d ≤ l.length)
    (x : Total I) : alt l (change a f) x = 0 := by
  have eq : alt l f (toggle a x) = alt l f x := by
    apply unchanged _ u _ _ (by intro i h; exact (h (cov _)).elim)
    intro i ne z
    have t : a i := Classical.byContradiction fun h => ne (by simp [toggle,h])
    have e := deg (i::l) (List.nodup_cons.mpr ⟨fun hi => (m i hi).2 t,nd⟩) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact ok j t
      exact (m j h).1) (by rw [List.length_cons]; omega) z
    rw [alt] at e
    omega
  rw [change_alt,eq,Int.sub_self]

def Inside (R : SetI I) (l : List (SetI I)) := ∀ a ∈ l, ∀ i, a i → R i

omit [DecidableEq I] in
theorem next {R a : SetI I} {l : List (SetI I)} (h : Inside R (a::l))
    (nd : Independent (a::l)) : Inside (Avoid R a) l := by
  intro b hb i hi
  exact ⟨h b (List.mem_cons_of_mem _ hb) i hi,
    fun t => (List.pairwise_cons.mp nd).1 b hb i t hi⟩

-- Shrink each packing member to its exact difference set.
omit [DecidableEq I] in
theorem shrink {g : Total I → Prop} {x : Total I} {l : List (SetI I)}
    (sep : Independent l)
    (h : ∀ a ∈ l, AnyBlock a ∧ ∃ y, (∀ i, ¬a i → x i = y i) ∧ g y ≠ g x) :
    ∃ r : List (SetI I), Independent r ∧ r.length = l.length ∧
      (∀ a ∈ r, g (toggle a x) ≠ g x) ∧
      (∀ a ∈ r, ∃ b ∈ l, ∀ i, a i → b i) := by
  induction l with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons b l ih =>
    obtain ⟨_,y,ag,ne⟩ := h _ (by simp : b ∈ b::l)
    let a := fun i => x i ≠ y i
    have sub : ∀ i, a i → b i := fun i hi => Classical.byContradiction fun u => hi (ag _ u)
    have eq : toggle a x = y := by
      funext i
      unfold toggle a
      cases x i <;> cases y i <;> simp
    obtain ⟨d,rest⟩ := List.pairwise_cons.mp sep
    obtain ⟨r,nd,len,ch,inc⟩ := ih rest fun c hc => h c (List.mem_cons_of_mem _ hc)
    refine ⟨a::r,List.pairwise_cons.mpr ⟨?_,nd⟩,by simp [len],?_,?_⟩
    · intro c hc i hi e
      obtain ⟨p,m,u⟩ := inc c hc
      exact d p m i (sub i hi) (u i e)
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|m
      · rwa [eq]
      exact ch _ m
    intro c hc
    rcases List.mem_cons.mp hc with e|m
    · rw [e]; exact ⟨b,by simp,sub⟩
    obtain ⟨p,hp,u⟩ := inc c m
    exact ⟨p,List.mem_cons_of_mem _ hp,u⟩

#print axioms lowerDegree
#print axioms shrink
end Promise.Cube
