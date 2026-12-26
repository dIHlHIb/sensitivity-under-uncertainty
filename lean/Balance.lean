import Signed

namespace Promise.Cube
variable {I : Type} [DecidableEq I]

def same (c : Total I → Bool) (x : Total I) (i : I) : Bool := c (flip i x) == c x

theorem maximum {X : Type} (l : List X) (v : Vec X) :
    ∃ M : Nat, (∀ x ∈ l, (v x).natAbs ≤ M) ∧ (M = 0 ∨ ∃ x ∈ l, (v x).natAbs = M) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨M,h,e⟩ := ih
    by_cases a : (v x).natAbs ≤ M
    · refine ⟨M,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · exact a
        exact h _ m
      rcases e with u|⟨y,hy,b⟩
      · exact .inl u
      exact .inr ⟨y,List.mem_cons_of_mem _ hy,b⟩
    refine ⟨(v x).natAbs,?_,.inr ⟨x,by simp,rfl⟩⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact Nat.le_refl _
    exact Nat.le_trans (h _ m) (by omega)

theorem adjBound (v : Vec (Total I)) (x : Total I) (l : List I) (p : I → Bool) (M : Nat)
    (h : ∀ i ∈ l, (v (flip i x)).natAbs ≤ if p i then M else 0) :
    (adj l v x).natAbs ≤ (l.filter p).length * M := by
  induction l with
  | nil => simp [adj]
  | cons i l ih =>
    have e := h i (by simp)
    have b := ih fun j m => h j (List.mem_cons_of_mem _ m)
    rw [adj]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    cases a : p i <;> cases x i <;> simp [a,Nat.succ_mul] at e ⊢ <;> omega

theorem smaller {l : List I} (d : l.Nodup) (x : Total I) (c : Total I → Bool)
    (a : Bool) {s : Nat} (sparse : ∀ y, (l.filter (same c y)).length ≤ s)
    (big : s*s < l.length) :
    ((vertices l x).filter fun y => c y == a).length ≤
      ((vertices l x).filter fun y => c y == !a).length := by
  let left := (vertices l x).filter fun y => c y == a
  let right := (vertices l x).filter fun y => c y == !a
  apply dimension left right ((verticesDistinct d x).sublist List.filter_sublist) _ (linear l)
  intro v hv hz
  obtain ⟨M,m,att⟩ := maximum left v
  have mv (y) : (v y).natAbs ≤ M := by
    by_cases h : y ∈ left
    · exact m y h
    simp [hv y h]
  have bound (w : Vec (Total I)) (N : Nat)
      (nw : ∀ y ∈ right, w y = 0) (mw : ∀ y ∈ left, (w y).natAbs ≤ N)
      (y) (hy : y ∈ left) : (adj l w y).natAbs ≤ s*N := by
    obtain ⟨u,t⟩ := List.mem_filter.mp hy
    have ca : c y = a := beq_iff_eq.mp t
    apply Nat.le_trans _ (Nat.mul_le_mul_right N (sparse y))
    apply adjBound
    intro i hi
    have mem : flip i y ∈ vertices l x := by
      apply vertex d
      intro j hj
      rw [flip_other (show j ≠ i by rintro rfl; contradiction)]
      exact fixed hj u
    simp only [same,ca,beq_iff_eq]
    split
    next yes => exact mw _ (List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr yes⟩)
    next no =>
      have ne : c (flip i y) = !a := by cases a <;> cases e : c (flip i y) <;> simp_all
      rw [nw _ (List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr ne⟩)]
      decide
  have zero (y) (hy : y ∈ right) : v y = 0 := by
    apply hv
    intro e
    have := (beq_iff_eq.mp (List.mem_filter.mp hy).2).symm.trans
      (beq_iff_eq.mp (List.mem_filter.mp e).2)
    simp at this
  have small : M = 0 := by
    rcases att with a|⟨y,hy,eq⟩
    · exact a
    have b := bound (adj l v) (s*M) hz (bound v M zero m) y hy
    rw [square d,Int.natAbs_mul,eq,← Nat.mul_assoc] at b
    change l.length * M ≤ _ at b
    exact Classical.byContradiction fun ne =>
      (Nat.not_lt_of_le b) (Nat.mul_lt_mul_of_pos_right big (by omega))
  intro i
  have := mv i
  omega

def balance (l : List (Total I)) (c : Total I → Bool) : Int :=
  ((l.filter c).length : Int) - (l.filter fun y => !(c y)).length

theorem balanced {l : List I} (d : l.Nodup) (x : Total I) (c : Total I → Bool)
    {s : Nat} (sparse : ∀ y, (l.filter (same c y)).length ≤ s)
    (big : s*s < l.length) : balance (vertices l x) c = 0 := by
  have a := smaller d x c true sparse big
  have b := smaller d x c false sparse big
  simp at a b
  unfold balance
  rw [Nat.le_antisymm a b,Int.sub_self]

#print axioms balanced
end Promise.Cube
