import Sharp

namespace Promise

variable {I : Type} {A : Family I} {f : Fn I} {S B K s bs C D : Nat}

theorem shortest {P : List I → Prop} {l : List I} (h : l.Nodup) (q : P l) :
    ∃ r : List I, r.Nodup ∧ P r ∧ ∀ t : List I, t.Nodup → P t → r.length ≤ t.length := by
  obtain ⟨_,⟨r,d,u,rfl⟩,w⟩ := least
    (p:=fun n => ∃ r : List I, r.Nodup ∧ P r ∧ r.length = n) ⟨l,h,q,rfl⟩
  exact ⟨r,d,u,fun t dt ht => w _ ⟨t,dt,ht,rfl⟩⟩

def support (l : List I) : SetI I := fun i => i ∈ l

theorem smallChange (u : List I) (d : u.Nodup) (cov : ∀ i, i ∈ u)
    (sen : Boolean A f Single S) {x : Word I} (hx : Legal A x) (b : Bool)
    (l : List I) (nc : ¬Cert (slice x) (test f b) x l) :
    ∃ r : List I, r.length ≤ S ∧ (∀ i ∈ r, i ∉ l) ∧
      Change (slice x) (test f b) x (support r) := by
  classical
  let P := fun r : List I => (∀ i ∈ r, i ∉ l) ∧ Change (slice x) (test f b) x (support r)
  let t := u.filter fun i => decide (i ∉ l)
  have ht : P t := by
    refine ⟨fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2,?_⟩
    apply Classical.byContradiction
    intro no
    apply nc
    intro y hy ag
    exact Classical.byContradiction fun ne => no ⟨y,hy,by
      intro i h
      apply ag
      exact Classical.byContradiction fun a => h (List.mem_filter.mpr ⟨cov i,decide_eq_true a⟩),ne⟩
  obtain ⟨r,dr,pr,minr⟩ := shortest (P:=P) (d.sublist List.filter_sublist) ht
  refine ⟨r,?_,pr⟩
  obtain ⟨dis,y,hy,agree,diff⟩ := pr
  have ly : Legal A y := by unfold Legal; rw [hy]; exact hx
  apply countSingles (sen y ly b) r dr
  intro i hi
  let z : Word I := fun j => if j = i then x j else y j
  have hz : slice x z := by
    funext j
    by_cases e : j = i
    · simp [Mask,z,e]
    simpa [Mask,z,e] using congrFun hy j
  refine ⟨z,hz.trans hy.symm,fun j hj => (if_neg hj).symm,?_⟩
  intro same
  have sm := minr (r.erase i) (dr.erase i) ⟨fun j hj => dis _ (List.erase_subset hj),
    z,hz,by
      intro j hj
      by_cases e : j = i
      · simp [z,e]
      rw [show z j = y j from if_neg e]
      exact agree j (fun a => hj ((List.mem_erase_of_ne e).mpr a)),same ▸ diff⟩
  rw [List.length_erase_of_mem hi] at sm
  have := List.length_pos_of_mem hi
  omega

-- Accumulate a disjoint packing until its union is a certificate.
theorem booleanEstimate (u : List I) (d : u.Nodup) (cov : ∀ i, i ∈ u)
    (sen : Boolean A f Single S) (blk : Boolean A f AnyBlock B) : BC A f (S*B) := by
  intro x hx b
  have extend (fuel : Nat) (l : List I) (past : List (SetI I))
      (count : past.length + fuel = B) (size : l.length ≤ S*past.length)
      (sep : Independent past)
      (chg : ∀ a ∈ past, AnyBlock a ∧ Change (slice x) (test f b) x a)
      (used : ∀ a ∈ past, ∀ i, a i → i ∈ l) :
      ∃ r, r.length ≤ S*B ∧ Cert (slice x) (test f b) x r := by
    induction fuel generalizing l past with
    | _ =>
      by_cases c : Cert (slice x) (test f b) x l
      · exact ⟨l,Nat.le_trans size (Nat.mul_le_mul_left _ (by omega)),c⟩
      obtain ⟨r,len,free,h⟩ := smallChange u d cov sen hx b l c
      have nd : Independent (support r :: past) :=
        List.pairwise_cons.mpr ⟨fun a ha i hi v => free i hi (used a ha i v),sep⟩
      have next : ∀ a ∈ support r :: past, AnyBlock a ∧ Change (slice x) (test f b) x a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|m
        · exact ⟨trivial,h⟩
        exact chg a m
      have := blk x hx b _ nd next
      rw [List.length_cons] at this
      first
      | omega
      | rename_i j ih
        refine ih (l ++ r) (support r :: past) (by rw [List.length_cons]; omega)
          (by rw [List.length_append,List.length_cons,Nat.mul_succ]; omega) nd next ?_
        intro a ha i hi
        apply List.mem_append.mpr
        rcases List.mem_cons.mp ha with rfl|g
        · exact .inr hi
        exact .inl (used a g i hi)
  exact extend B [] [] (by simp) (by simp) .nil (by simp) (by simp)

#print axioms booleanEstimate
end Promise
