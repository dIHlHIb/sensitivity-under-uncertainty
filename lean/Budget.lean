import BooleanBound

namespace Promise
variable {I : Type} [DecidableEq I] {f : Fn I} {k S B K s bs C D : Nat}

omit [DecidableEq I] in
theorem card_subset {u l : List I} (d : l.Nodup) (h : ∀ i ∈ l, i ∈ u) :
    l.length ≤ u.length := by
  let sets := l.map (fun i j => j = i)
  have nd : Independent sets := List.pairwise_map.mpr (d.imp (by
    intro i j ne a hi hj
    exact ne (hi.symm.trans hj)))
  have b := packing (l:=u) nd (by
    intro t ht
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp ht
    exact ⟨i,h i m,rfl⟩)
  simpa [sets] using b

def face (x : Word I) (l : List I) : Word I := fun i => if i ∈ l then x i else none

theorem faceForces {x : Word I} {l : List I} {b : Bool}
    (a : Stable f (face x l) b) : Forces f x b l := by
  intro y ag z hz
  apply a
  intro i c e
  unfold face at e
  split at e
  next hi =>
    exact hz i c ((ag i hi (by simp [e])).symm.trans e)
  contradiction

theorem enlarge (u : List I) (d : u.Nodup) (cov : ∀ i, i ∈ u)
    (sens : Ternary (budget I k) f Single s) {x : Word I} {b : Bool} (h : Stable f x b) :
    ∃ l : List I, l.length ≤ max s (u.length-k-1) ∧ Forces f x b l := by
  let P := fun r : List I => (∀ i ∈ r, x i ≠ none) ∧ Stable f (face x r) b
  let t := u.filter fun i => (x i).isSome
  have ht : P t := by
    have eq : face x t = x := by
      funext i
      cases e : x i <;> simp [face,t,cov i,e]
    exact ⟨fun i hi => by intro e; have := (List.mem_filter.mp hi).2; simp [e] at this,eq.symm ▸ h⟩
  obtain ⟨l,nd,⟨obs,stable⟩,minl⟩ := shortest (P:=P) (d.sublist List.filter_sublist) ht
  refine ⟨l,?_,faceForces stable⟩
  by_cases long : l.length ≤ u.length-k-1
  · exact Nat.le_trans long (Nat.le_max_right _ _)
  have leg : Legal (budget I k) (face x l) := by
    let p := fun i => decide (i ∈ l)
    have bnd : l.length ≤ (u.filter p).length :=
      card_subset nd fun i hi => List.mem_filter.mpr ⟨cov i,decide_eq_true hi⟩
    have len := (List.filter_append_perm p u).length_eq
    rw [List.length_append] at len
    refine ⟨u.filter fun i => !p i,by omega,fun i hi => ?_⟩
    apply List.mem_filter.mpr
    refine ⟨cov i,?_⟩
    have ne : i ∉ l := by
      intro e
      exact obs i e (by simpa [Mask,face,e] using hi)
    simp [p,ne]
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  apply countSingles (sens _ leg) _ nd
  intro i hi
  have no : ¬ Stable f (face x (l.erase i)) b := by
    intro a
    have bnd := minl _ (nd.erase i) ⟨fun j hj => obs j (List.erase_subset hj),a⟩
    rw [List.length_erase_of_mem hi] at bnd
    have := List.length_pos_of_mem hi
    omega
  obtain ⟨z,hz,ne⟩ := witness no
  let y := restrictFace (face x l) z
  have ly : Legal (budget I k) y := by
    unfold Legal
    rw [(restricted (face x l) z).1]
    exact leg
  refine ⟨y,ly,?_,fun eq => ne ((show Stable f y b from
    Eq.mpr (congrFun eq b) stable) _ (restricted _ _).2)⟩
  intro j hj
  have same : face x (l.erase i) j = face x l j := by simp [face,List.mem_erase_of_ne hj]
  have e := keep hz j
  unfold restrictFace at e
  rw [same] at e
  exact e.symm

theorem budgetCert (u : List I) (d : u.Nodup) (cov : ∀ i, i ∈ u)
    (sens : Ternary (budget I k) f Single s) :
    BC (budget I k) f (max s (u.length-k-1)) := by
  intro x _ b
  by_cases a : Stable f x b
  · obtain ⟨l,bnd,t⟩ := enlarge u d cov sens a
    refine ⟨l,bnd,fun y _ ag => propext ⟨fun _ => a,fun _ => t y (fun i hi _ => ag i hi)⟩⟩
  obtain ⟨z,hz,ne⟩ := witness a
  have good : Stable f (word z) (f z) := pureTest.mpr rfl
  obtain ⟨l,bnd,t⟩ := enlarge u d cov sens good
  refine ⟨l,bnd,fun y _ ag => propext ⟨fun hy => ?_,fun hx => (a hx).elim⟩⟩
  exfalso
  apply ne
  have h : Stable f (word (fill y z)) (f z) := by
    apply t
    intro i hi _
    unfold word fill
    rw [← ag i hi]
    cases e : x i with
    | none => rfl
    | some c => simp [hz i c e]
  exact (pureTest.mp h).symm.trans (hy _ (filled _ _))

theorem budgetBounds {n : Nat} {g : Fn (Fin n)}
    (v : Values (budget (Fin n) k) g S B K s bs C D) :
    let L := max s (n-k-1)
    K ≤ L ∧ bs ≤ C ∧ C ≤ 2*L ∧ D ≤ 2*L*bs := by
  have a := budgetCert _ (finDistinct n) finCover v.singles.1
  rw [List.length_finRange] at a
  exact ⟨v.certs.2 _ a,(order v).2.2.2.1,v.costs.2 _ (certUpper a),
    v.queries.2 _ (depth a v.blocks.1)⟩

theorem fullBudget {n : Nat} {g : Fn (Fin n)}
    (v : Values (budget (Fin n) n) g S B K s bs C D) : bs ≤ 2*s := by
  have h := budgetBounds v
  simpa using Nat.le_trans h.2.1 h.2.2.1

theorem budgetExample :
    ∃ S B K s bs C D, Values (budget (Fin 2) 2) (fun z => z 0 && z 1) S B K s bs C D ∧
      bs ≤ 2*s := by
  obtain ⟨S,B,K,s,bs,C,D,v⟩ := attained (budget (Fin 2) 2)
    (fun z => z 0 && z 1) _ finCover
  exact ⟨S,B,K,s,bs,C,D,v,fullBudget v⟩

#print axioms enlarge
#print axioms budgetBounds
#print axioms fullBudget
#print axioms budgetExample
end Promise
