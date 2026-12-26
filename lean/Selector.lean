import Extrema

namespace Promise.Selector

-- Group false is the OR group, group true the AND group.
inductive Pin (m : Nat) where
  | sw
  | bit (group : Bool) (i : Fin m)
deriving DecidableEq

open Pin
variable {m : Nat}
abbrev Input (m : Nat) := Word (Pin m)

def choose (m : Nat) : Fn (Pin m) := fun z =>
  if ∀ i, z (bit (z sw) i) = z sw then z sw else !(z sw)

def allSet (x : Input m) (b : Bool) := ∀ i, x (bit b i) = some b
def found (x : Input m) (b : Bool) := ∃ i, x (bit (!b) i) = some b

theorem criterion (x : Input m) (b : Bool) :
    test (choose m) b x ↔
      (x sw ≠ some (!b) → allSet x b) ∧ (x sw ≠ some b → found x b) := by
  have agree (c : Bool) (h : x sw ≠ some (!c)) (z : Total (Pin m)) (u : z sw = c) :
      fill x z sw = c := by
    cases e : x sw with
    | none => simp [fill,e,u]
    | some a => cases a <;> cases c <;> simp_all [fill]
  constructor
  · intro h
    constructor
    · intro a i
      let z : Total (Pin m) := fun p => if p = sw then b else !b
      have e := h _ (filled x z)
      unfold choose at e
      rw [agree b a z (by simp [z])] at e
      split at e
      next u =>
        have v := u i
        cases r : x (bit b i) with
        | none => simp [fill,r,z] at v
        | some c => simp [fill,r] at v; rw [v]
      simp at e
    intro a
    apply Classical.byContradiction
    intro no
    let z : Total (Pin m) := fun _ => !b
    have u (i : Fin m) : fill x z (bit (!b) i) = !b := by
      have ne : x (bit (!b) i) ≠ some b := fun e => no ⟨i,e⟩
      cases r : x (bit (!b) i) with
      | none => simp [fill,r,z]
      | some c => cases c <;> cases b <;> simp_all [fill]
    have e := h _ (filled x z)
    unfold choose at e
    rw [agree (!b) (by simpa using a) z rfl, if_pos u] at e
    simp at e
  rintro ⟨ha,hf⟩ z hz
  unfold choose
  by_cases e : z sw = b
  · rw [e, if_pos]
    exact fun i => hz _ _ (ha (by intro a; have := (hz sw _ a).symm.trans e; simp at this) i)
  have u : z sw = !b := by cases b <;> cases h : z sw <;> simp_all
  obtain ⟨i,hi⟩ := hf fun a => e (hz sw _ a)
  rw [u, if_neg, Bool.not_not]
  intro a
  have := (a i).symm.trans (hz _ _ hi)
  simp at this

def group (m : Nat) (b : Bool) := (List.finRange m).map (bit b)
@[simp] theorem length_group (m : Nat) (b : Bool) : (group m b).length = m := by
  simp [group]
@[simp] theorem member (b : Bool) (i : Fin m) : bit b i ∈ group m b :=
  List.mem_map.mpr ⟨i, finCover _, rfl⟩
theorem distinct (m : Nat) (b : Bool) : (group m b).Nodup :=
  List.pairwise_map.mpr ((finDistinct m).imp (by intro i j a; simpa))

theorem certs (A : Family (Pin m)) : BC A (choose m) (m+1) := by
  intro x _ b
  have ag (y : Input m) (a : Agree (group m b) x y) : allSet y b ↔ allSet x b := by
    unfold allSet
    simp only [fun i => a (bit b i) (member b i)]
  have fg (y : Input m) (a : Agree (group m (!b)) x y) : found y b ↔ found x b := by
    unfold found
    simp only [fun i => a (bit (!b) i) (member (!b) i)]
  by_cases u : x sw = some b
  · refine ⟨sw :: group m b,by simp,fun y _ a => ?_⟩
    have v := (a sw (by simp)).symm.trans u
    have eq := ag y (fun i h => a i (List.mem_cons_of_mem _ h))
    apply propext
    simp [criterion,u,v,eq]
  by_cases v : x sw = some (!b)
  · refine ⟨sw :: group m (!b),by simp,fun y _ a => ?_⟩
    have w := (a sw (by simp)).symm.trans v
    have eq := fg y (fun i h => a i (List.mem_cons_of_mem _ h))
    apply propext
    simp [criterion,v,w,eq]
  have blank : x sw = none := by
    cases e : x sw with
    | none => rfl
    | some c => cases b <;> cases c <;> simp_all
  have erase (y : Input m) (h : slice x y) : y sw = none :=
    Eq.mpr (congrFun h sw) blank
  by_cases d : found x b
  · obtain ⟨i,hi⟩ := d
    refine ⟨bit (!b) i :: group m b,by simp,fun y hy a => ?_⟩
    have eq := ag y (fun j h => a j (List.mem_cons_of_mem _ h))
    have fy : found y b := ⟨i,(a _ (by simp)).symm.trans hi⟩
    have fx : found x b := ⟨i,hi⟩
    apply propext
    simp [criterion,blank,erase y hy,fx,fy,eq]
  refine ⟨group m (!b),by simp,fun y hy a => ?_⟩
  apply propext
  simp [criterion,blank,erase y hy,fg y a,d]

#print axioms criterion
#print axioms certs
end Promise.Selector
