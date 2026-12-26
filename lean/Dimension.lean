import Std

namespace Promise.Cube
variable {X : Type}
abbrev Vec (X : Type) := X → Int
def combine (a b : Int) (v w : Vec X) : Vec X := fun x => a*v x - b*w x
def Linear (T : Vec X → Vec X) :=
  ∀ a b v w, T (combine a b v w) = combine a b (T v) (T w)
def Supported (l : List X) (v : Vec X) := ∀ i, i ∉ l → v i = 0

-- Eliminate one row over the integers without division.
theorem dimension (l r : List X) (nd : l.Nodup) (T : Vec X → Vec X)
    (lin : Linear T)
    (inj : ∀ v, Supported l v → (∀ j ∈ r, T v j = 0) → ∀ i, v i = 0) :
    l.length ≤ r.length := by
  classical
  induction r generalizing l T with
  | nil =>
    cases l with
    | nil => simp
    | cons x l =>
      have := inj (fun i => if i = x then 1 else 0)
        (by intro i hi; simp_all) (by simp) x
      simp at this
  | cons j r ih =>
    by_cases p : ∃ w, Supported l w ∧ T w j ≠ 0
    · obtain ⟨w,hw,nz⟩ := p
      have : ∃ x, w x ≠ 0 := by
        apply Classical.byContradiction
        intro no
        have e : combine 0 0 w w = w := by
          funext x
          have z : w x = 0 := Classical.byContradiction fun n => no ⟨x,n⟩
          simp [combine,z]
        have := lin 0 0 w w
        rw [e] at this
        exact nz (by rw [this]; simp [combine])
      obtain ⟨x,nx⟩ := this
      have mx : x ∈ l := Classical.byContradiction fun h => nx (hw x h)
      let U := fun v => combine (T w j) (T v j) v w
      have lu : Linear (fun v => T (U v)) := by
        intro a b v z
        have e : U (combine a b v z) = combine a b (U v) (U z) := by
          unfold U
          rw [lin]
          funext i
          simp only [combine,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
          omega
        dsimp only; rw [e,lin]
      have bound := ih (l.erase x) (nd.erase _) _ lu (by
        intro v hv t i
        have h : ∀ a, U v a = 0 := by
          apply inj
          · intro a ha
            simp [U,combine,hw a ha,hv a (fun m => ha (List.erase_subset m))]
          intro a ha
          rcases List.mem_cons.mp ha with rfl|m
          · unfold U; rw [lin]; simp [combine,Int.mul_comm]
          exact t _ m
        have e := h x
        have e0 : T v j = 0 := by
          have a : T v j * w x = 0 := by simp [U,combine,hv x nd.not_mem_erase] at e; omega
          exact (Int.mul_eq_zero.mp a).resolve_right nx
        have q := h i
        have a : T w j * v i = 0 := by simpa [U,combine,e0] using q
        exact (Int.mul_eq_zero.mp a).resolve_left nz)
      rw [List.length_erase_of_mem mx] at bound
      rw [List.length_cons]
      omega
    have bound := ih l nd T lin (by
      intro v hv t
      apply inj v hv
      intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · exact Classical.byContradiction fun n => p ⟨v,hv,n⟩
      exact t a m)
    simp; omega

#print axioms dimension
end Promise.Cube
