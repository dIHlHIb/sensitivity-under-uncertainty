import Dimension
import Polynomial

namespace Promise.Cube
variable {I : Type} [DecidableEq I]

def flip (i : I) (x : Total I) : Total I := fun j => if j = i then !(x i) else x j

@[simp] theorem flip_here (i : I) (x : Total I) : flip i x i = !(x i) := by simp [flip]
@[simp] theorem flip_other {i j : I} (ne : j ≠ i) (x : Total I) : flip i x j = x j :=
  if_neg ne
@[simp] theorem twice (i : I) (x : Total I) : flip i (flip i x) = x := by
  funext j; by_cases e : j = i <;> simp [flip,e]

theorem commute {i j : I} (h : i ≠ j) (x : Total I) :
    flip i (flip j x) = flip j (flip i x) := by
  funext a
  simp only [flip]
  split <;> split <;> simp_all

def adj : List I → Vec (Total I) → Vec (Total I)
  | [], _, _ => 0
  | i::l, v, x => v (flip i x) + (if x i then -adj l v x else adj l v x)

theorem linear (l : List I) : Linear (adj l) := by
  induction l with
  | nil => intro a b v w; funext x; simp [adj,combine]
  | cons i l ih =>
    intro a b v w
    funext x
    simp only [adj,ih a b v w,combine]
    cases x i <;> simp [Int.mul_add,Int.mul_neg] <;> omega

theorem adj_flip {l : List I} {i : I} (h : i ∉ l) (v : Vec (Total I)) (x : Total I) :
    adj l (fun y => v (flip i y)) x = adj l v (flip i x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [adj,ih h.2,commute h.1,flip_other (Ne.symm h.1)]

theorem adj_sign {l : List I} {i : I} (h : i ∉ l) (v : Vec (Total I)) (x : Total I) :
    adj l (fun y => if y i then -v y else v y) x =
      if x i then -adj l v x else adj l v x := by
  induction l with
  | nil => simp [adj]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [adj,ih h.2,flip_other h.1]
    cases x i <;> cases x j <;> simp <;> omega

theorem adj_add (l : List I) (v w : Vec (Total I)) :
    adj l (fun x => v x + w x) = fun x => adj l v x + adj l w x := by
  induction l with
  | nil => funext x; simp [adj]
  | cons i l ih =>
    funext x
    simp only [adj,ih]
    cases x i <;> simp <;> omega

theorem square {l : List I} (nd : l.Nodup) (v : Vec (Total I)) (x : Total I) :
    adj l (adj l v) x = l.length * v x := by
  induction l with
  | nil => simp [adj]
  | cons i l ih =>
    obtain ⟨a,d⟩ := List.nodup_cons.mp nd
    have e : adj (i::l) v =
        fun y => v (flip i y) + (if y i then -adj l v y else adj l v y) := rfl
    rw [e]
    simp only [adj,adj_add,adj_sign a,adj_flip a,ih d,flip_here,twice,List.length_cons]
    cases x i <;> simp [Int.add_mul] <;> omega

def vertices : List I → Total I → List (Total I)
  | [], x => [x]
  | i::l, x => vertices l (flip i x) ++ vertices l x

theorem fixed {i : I} {l : List I} {x y : Total I} (a : i ∉ l) (h : y ∈ vertices l x) :
    y i = x i := by
  induction l generalizing x with
  | nil => simp [vertices] at h; rw [h]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at a
    rcases List.mem_append.mp h with b|b
    · exact (ih a.2 b).trans (flip_other a.1 _)
    exact ih a.2 b

theorem vertex {l : List I} (d : l.Nodup) (x y : Total I)
    (h : ∀ i, i ∉ l → y i = x i) : y ∈ vertices l x := by
  induction l generalizing x with
  | nil => simp [vertices,funext (show ∀ i, y i = x i from fun i => h i (by simp))]
  | cons j l ih =>
    obtain ⟨a,e⟩ := List.nodup_cons.mp d
    apply List.mem_append.mpr
    by_cases eq : y j = x j
    · right; apply ih e
      intro i hi
      by_cases u : i = j
      · exact u ▸ eq
      exact h _ (by simp [u,hi])
    left; apply ih e
    intro i hi
    by_cases u : i = j
    · subst i; cases q : y j <;> cases r : x j <;> simp_all
    rw [flip_other u]
    exact h _ (by simp [u,hi])

theorem verticesDistinct {l : List I} (d : l.Nodup) (x : Total I) :
    (vertices l x).Nodup := by
  induction l generalizing x with
  | nil => simp [vertices]
  | cons i l ih =>
    obtain ⟨a,e⟩ := List.nodup_cons.mp d
    apply List.pairwise_append.mpr
    refine ⟨ih e _,ih e _,?_⟩
    intro y hy z hz u
    subst z
    have := (fixed a hy).symm.trans (fixed a hz)
    simp at this

#print axioms square
end Promise.Cube
