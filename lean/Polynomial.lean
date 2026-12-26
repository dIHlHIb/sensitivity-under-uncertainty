import BooleanBound

namespace Promise
variable {I : Type} {A : Family I} {f : Fn I} {S B K s bs C D : Nat}

-- Only total Boolean inputs. A proposition-valued predicate represents a bit.
def CubeBound (g : Total I → Prop) (shape : SetI I → Prop) (k : Nat) :=
  ∀ z, ∀ l : List (SetI I), Independent l →
    (∀ a ∈ l, shape a ∧ ∃ w, (∀ i, ¬a i → z i = w i) ∧ g w ≠ g z) → l.length ≤ k

def FourthPower (I : Type) := ∀ (g : Total I → Prop) (k : Nat),
  CubeBound g Single k → CubeBound g AnyBlock (k^4)

theorem slicePower (h : FourthPower I) (sen : Boolean A f Single S) :
    Boolean A f AnyBlock (S^4) := by
  intro x hx b l sep ch
  let g := fun z => test f b (restrictFace x z)
  have small : CubeBound g Single S := by
    intro z r nd changes
    have e := (restricted x z).1
    have a : Legal A (restrictFace x z) := by unfold Legal; rw [e]; exact hx
    apply sen _ a b r nd
    intro t ht
    obtain ⟨u,w,ag,diff⟩ := changes t ht
    refine ⟨u,restrictFace x w,(restricted x w).1.trans e.symm,?_,diff⟩
    intro i hi
    simp [restrictFace,ag i hi]
  let z := fill x (fun _ => false)
  have eq : restrictFace x z = x := funext (keep (filled _ _))
  apply h g S small z l sep
  intro t ht
  obtain ⟨a,y,hy,e,diff⟩ := ch t ht
  refine ⟨a,fill y z,?_,?_⟩
  · intro i hi
    unfold fill
    rw [← e i hi]
    cases u : x i <;> simp [z,fill,u]
  have same : restrictFace x (fill y z) = y := by
    funext i
    have u := congrFun hy i
    cases p : x i <;> cases q : y i <;> simp_all [Mask,restrictFace,fill]
  unfold g
  rw [same,eq]
  exact diff

theorem polynomial (u : List I) (nd : u.Nodup) (cov : ∀ i, i ∈ u)
    (h : FourthPower I) (v : Values A f S B K s bs C D) :
    B ≤ S^4 ∧ K ≤ S^5 ∧ bs ≤ 2*s^4 ∧ C ≤ 2*s^5 ∧ D ≤ 4*s^9 := by
  have bs4 := slicePower h v.tests.1
  have k5 : BC A f (S^5) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact booleanEstimate u nd cov v.tests.1 bs4
  have le := v.tests.2 _ (lower v.singles.1)
  have p := Nat.le_trans (v.blocks.2 _ (upper bs4))
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 4))
  have q := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 5)
  refine ⟨v.packs.2 _ bs4,v.certs.2 _ k5,p,Nat.le_trans (v.costs.2 _ (certUpper k5)) q,?_⟩
  apply Nat.le_trans (v.queries.2 _ (depth k5 v.blocks.1))
  apply Nat.le_trans (Nat.mul_le_mul q p)
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add]
  exact Nat.le_refl _

theorem oneCube : FourthPower (Fin 1) := by
  intro g k h z l d ch
  have b := h z l d fun a ha =>
    ⟨fun i j _ _ => Fin.ext (by omega),(ch a ha).2⟩
  cases k with
  | zero => simpa using b
  | succ k =>
    rw [Nat.pow_succ]
    exact Nat.le_trans b (by simpa using Nat.mul_le_mul_right (k+1) (show 1 ≤ (k+1)^3 from Nat.pow_pos (by omega)))

theorem polynomialExample :
    ∃ S B K s bs C D, Values
      (I:=Fin 1) ⟨fun _ => True,⟨fun _ => False,trivial⟩,fun _ _ => trivial⟩
      (fun z => z 0) S B K s bs C D ∧
      (B ≤ S^4 ∧ K ≤ S^5 ∧ bs ≤ 2*s^4 ∧ C ≤ 2*s^5 ∧ D ≤ 4*s^9) := by
  obtain ⟨S,B,K,s,bs,C,D,v,_⟩ := finiteExample
  exact ⟨S,B,K,s,bs,C,D,v,polynomial _ (finDistinct 1) finCover oneCube v⟩

#print axioms slicePower
#print axioms polynomial
#print axioms polynomialExample
end Promise
