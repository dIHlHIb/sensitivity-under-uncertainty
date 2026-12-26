import Fourth
import Budget

namespace Promise

-- The finite comparison and polynomial bounds for the same seven extrema.
def Bounds {n : Nat} (A : Family (Fin n)) (f : Fn (Fin n)) :=
  ∃ S B K s bs C D, Values A f S B K s bs C D ∧
    S ≤ s ∧ s ≤ 2*S ∧ B ≤ bs ∧ bs ≤ 2*B ∧ K ≤ C ∧ C ≤ 2*K ∧ D ≤ 2*K*bs ∧
    bs ≤ 2*s^4 ∧ C ≤ 2*s^5 ∧ D ≤ 4*s^9

theorem main (n : Nat) (f : Fn (Fin n)) (allow : SetI (Fin n) → Prop)
    (nonempty : ∃ U, allow U)
    (down : ∀ {U V}, allow U → (∀ i, V i → U i) → allow V) :
    Bounds ⟨allow,nonempty,down⟩ f := by
  obtain ⟨S,B,K,s,bs,C,D,v,a,b,c,d,e,h,j⟩ :=
    comparison ⟨allow,nonempty,down⟩ f (List.finRange n) finCover
  obtain ⟨_,_,u,w,z⟩ := polynomial _ (finDistinct n) finCover
    (Cube.fourth (List.finRange n) finCover) v
  exact ⟨S,B,K,s,bs,C,D,v,a,b,c,d,e,h,j,u,w,z⟩

-- At most one of two bits may be erased. Both singleton masks are legal.
def atMostOne : Family (Fin 2) :=
  ⟨Single,⟨fun _ => False,fun _ _ h => h.elim⟩,fun a h i j p q => a i j (h i p) (h j q)⟩

theorem exampleMain : Bounds atMostOne (fun z => z 0 != z 1) :=
  main 2 _ atMostOne.allow atMostOne.nonempty atMostOne.down

theorem exampleSharp :
    ∃ m S B K s bs C D, 1 ≤ m ∧
      Values (budget (Selector.Pin m) 1) (Selector.choose m) S B K s bs C D ∧
      3*S < 2*s ∧ 3*B < 2*bs ∧ 3*K < 2*C :=
  Selector.simultaneous 3 2 (by decide) (by decide)

#print axioms main
#print axioms Selector.simultaneous
#print axioms exampleMain
#print axioms exampleSharp
end Promise
