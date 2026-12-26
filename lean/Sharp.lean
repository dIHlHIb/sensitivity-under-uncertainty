import Selector

namespace Promise

def budget (I : Type) (k : Nat) : Family I where
  allow s := ∃ l : List I, l.length ≤ k ∧ ∀ i, s i → i ∈ l
  nonempty := ⟨fun _ => False,[],Nat.zero_le _,by simp⟩
  down := by
    rintro _ _ ⟨l,h,m⟩ a
    exact ⟨l,h,fun i e => m i (a i e)⟩

theorem countSingles {I α : Type} {P : Domain I} {g : Word I → α} {x : Word I}
    {k : Nat} (h : AtMost P g x Single k) (l : List I) (d : l.Nodup)
    (moves : ∀ i ∈ l, Change P g x (fun j => j = i)) : l.length ≤ k := by
  let sets := l.map (fun i j => j = i)
  have sep : Independent sets := List.pairwise_map.mpr (d.imp (by
    intro i j ne a hi hj
    exact ne (hi.symm.trans hj)))
  have b := h sets sep (by
    intro s hs
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hs
    exact ⟨fun _ _ a b => a.trans b.symm,moves i m⟩)
  simpa [sets] using b

namespace Selector
open Pin
variable {m k : Nat}

def base (m : Nat) (a : Option Bool) : Input m
  | sw => a
  | bit b _ => some b

def flipAt (a : Option Bool) (b : Bool) (i : Fin m) : Input m :=
  fun p => if p = bit b i then some (!b) else base m a p

def pins (m : Nat) := sw :: (group m false ++ group m true)

theorem cover (p : Pin m) : p ∈ pins m := by
  cases p with
  | sw => simp [pins]
  | bit b i => cases b <;> simp [pins]

theorem pinsDistinct (m : Nat) : (pins m).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp [group],List.pairwise_append.mpr ⟨distinct _ _,distinct _ _,?_⟩⟩
  intro p hp q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  simp

theorem selected (b : Bool) : test (choose m) b (base m (some b)) := by
  simp [criterion,base,allSet]

theorem pureLower {A : Family (Pin m)} (h : Boolean A (choose m) Single k) :
    m+1 ≤ k := by
  let x := base m (some false)
  have legal : Legal A x := by
    obtain ⟨s,a⟩ := A.nonempty
    apply A.down a
    intro p hp
    cases p <;> simp [Mask,x,base] at hp
  have d : (sw :: group m false).Nodup := List.nodup_cons.mpr ⟨by simp [group],distinct _ _⟩
  suffices (sw :: group m false).length ≤ k by simpa using this
  apply countSingles (h x legal false) _ d
  intro p hp
  rcases List.mem_cons.mp hp with rfl|u
  · refine ⟨base m (some true),?_,?_,?_⟩
    · funext p; cases p <;> simp [Mask,x,base]
    · intro p ne; cases p <;> simp_all [x,base]
    intro eq
    have bad := Eq.mpr eq (selected false)
    exact Bool.noConfusion (unique (selected true) bad)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
  refine ⟨flipAt (some false) false i,?_,?_,?_⟩
  · funext p; simp [Mask,flipAt,x]; split <;> simp_all [base]
  · intro p ne; exact (if_neg ne).symm
  intro eq
  have a := ((criterion _ _).mp (Eq.mpr eq (selected false))).1 (by simp [flipAt,base]) i
  simp [flipAt] at a

theorem mixedLower {A : Family (Pin m)} (ha : Legal A (base m none))
    (h : Ternary A (choose m) Single k) : 2*m+1 ≤ k := by
  have no (b : Bool) : ¬test (choose m) b (base m none) := by
    simp [criterion,found,base]
  have diff (y : Input m) (b : Bool) (a : test (choose m) b y) :
      output (choose m) y ≠ output (choose m) (base m none) :=
    fun eq => no b (Eq.mp (congrFun eq b) a)
  suffices (pins m).length ≤ k by simp [pins] at this; omega
  apply countSingles (h _ ha) _ (pinsDistinct m)
  intro p _
  cases p with
  | sw =>
    refine ⟨base m (some true),A.down ha ?_,?_,diff _ _ (selected true)⟩
    · intro p hp; cases p <;> simp [Mask,base] at hp
    intro p ne; cases p <;> simp_all [base]
  | bit b i =>
    refine ⟨flipAt none b i,A.down ha ?_,?_,diff _ (!b) ?_⟩
    · intro p hp; simp [Mask,flipAt] at hp; split at hp <;> simp_all [Mask]
    · intro p ne; exact (if_neg ne).symm
    apply (criterion _ _).mpr
    constructor
    · intro _ j; simp [flipAt,base]
    intro _
    exact ⟨i,by simp [flipAt]⟩

theorem sharp (A : Family (Pin m)) (ha : Legal A (base m none)) :
    Values A (choose m) (m+1) (m+1) (m+1) (2*m+1) (2*m+1) (2*m+1) (2*m+1) := by
  obtain ⟨S,B,K,s,bs,C,D,v⟩ := attained A (choose m) (pins m) cover
  obtain ⟨a,b,c,d,e⟩ := order v
  have := pureLower v.tests.1
  have := mixedLower ha v.singles.1
  have := v.certs.2 _ (certs A)
  have q := v.queries.2 _ (readAll _ _ (pins m) cover)
  simp [pins] at q
  rw [show m+1 = S by omega, show 2*m+1 = s by omega]
  have : B = S := by omega
  have : K = S := by omega
  have : bs = s := by omega
  have : C = s := by omega
  have : D = s := by omega
  subst B K bs C D
  exact v

theorem everyBudget (m k : Nat) (hk : 1 ≤ k) :
    Values (budget (Pin m) k) (choose m) (m+1) (m+1) (m+1)
      (2*m+1) (2*m+1) (2*m+1) (2*m+1) := by
  apply sharp
  refine ⟨[sw],hk,?_⟩
  intro p hp
  cases p <;> simp_all [Mask,base]

theorem exampleOne : Values (budget (Pin 2) 1) (choose 2) 3 3 3 5 5 5 5 :=
  everyBudget 2 1 (by decide)

#print axioms sharp
#print axioms everyBudget
#print axioms exampleOne
end Selector
end Promise

namespace Promise.Selector

-- Cross multiplication for any proposed factor a/d strictly below two.
theorem simultaneous (a d : Nat) (hd : 0 < d) (h : a < 2*d) :
    ∃ m S B K s bs C D, 1 ≤ m ∧
      Values (budget (Pin m) 1) (choose m) S B K s bs C D ∧
      a*S < d*s ∧ a*B < d*bs ∧ a*K < d*C := by
  have u := Nat.mul_le_mul_right (d+1) h
  have v : a*(d+1) < d*(2*d+1) := by
    rw [Nat.succ_mul, Nat.mul_succ (2*d), Nat.mul_assoc] at u
    rw [Nat.mul_succ d, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
    omega
  exact ⟨d,_,_,_,_,_,_,_,hd,everyBudget d 1 (by decide),v,v,v⟩

#print axioms simultaneous
end Promise.Selector
