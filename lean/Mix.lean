import Blocks

namespace Promise.Cube
variable {I : Type}

-- Numerator of the expectation after toggling each block independently
-- with probability p/w. The common denominator is w^l.length.
noncomputable def mix (p w : Int) : List (SetI I) → Vec (Total I) → Vec (Total I)
  | [], f, x => f x
  | a::l, f, x => w * mix p w l f x + p * mix p w l (change a f) x

-- The divided difference from p = 0, including its value at zero.
noncomputable def slope (p w : Int) : List (SetI I) → Vec (Total I) → Vec (Total I)
  | [], _, _ => 0
  | a::l, f, x => w * slope p w l f x + mix p w l (change a f) x

theorem mixChange (p w : Int) (l : List (SetI I)) (a : SetI I)
    (f : Vec (Total I)) (x : Total I) :
    mix p w l (change a f) x = mix p w l f (toggle a x) - mix p w l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    have eq : change b (change a f) = change a (change b f) := by
      funext y; unfold change; rw [toggles a b]; omega
    rw [mix,mix,mix,eq,ih,ih,Int.mul_sub,Int.mul_sub]
    omega

theorem avgBound (w : Nat) (p : Int) (hp : 0 ≤ p) (up : p ≤ w)
    (l : List (SetI I)) (f : Vec (Total I)) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (x : Total I) : 0 ≤ mix p w l f x ∧ mix p w l f x ≤ (w : Int)^l.length := by
  induction l generalizing x with
  | nil => simpa [mix] using hf x
  | cons a l ih =>
    have e : mix p w (a::l) f x =
        (w-p) * mix p w l f x + p * mix p w l f (toggle a x) := by
      rw [mix,mixChange,Int.sub_mul,Int.mul_sub]; omega
    rw [e,List.length_cons,Int.pow_succ]
    have nu : 0 ≤ (w:Int)-p := by omega
    obtain ⟨b,c⟩ := ih x
    obtain ⟨d,t⟩ := ih (toggle a x)
    refine ⟨Int.add_nonneg (Int.mul_nonneg nu b) (Int.mul_nonneg hp d),?_⟩
    have u := Int.mul_le_mul_of_nonneg_left c nu
    have v := Int.mul_le_mul_of_nonneg_left t hp
    rw [Int.sub_mul (w : Int) p ((w:Int)^l.length)] at u
    rw [Int.mul_comm ((w:Int)^l.length)]; omega

theorem baseValue (w : Int) (l : List (SetI I)) (f : Vec (Total I)) (x : Total I) :
    mix 0 w l f x = w^l.length * f x := by
  induction l with
  | nil => simp [mix]
  | cons a l ih => simp [mix,ih,Int.pow_succ,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem divides (p w : Int) (l : List (SetI I)) (f : Vec (Total I)) (x : Total I)
    (z : f x = 0) : mix p w l f x = p * slope p w l f x := by
  induction l with
  | nil => simp [mix,slope,z]
  | cons a l ih => rw [mix,slope,ih,Int.mul_add,Int.mul_left_comm w p]

theorem slopeZero (w : Int) (l : List (SetI I)) (f : Vec (Total I)) (x : Total I)
    (z : f x = 0) (ch : ∀ a ∈ l, f (toggle a x) = 1) :
    w * slope 0 w l f x = l.length * w^l.length := by
  induction l with
  | nil => simp [slope]
  | cons a l ih =>
    rw [slope,ih (fun b hb => ch _ (List.mem_cons_of_mem _ hb)),baseValue]
    have e : change a f x = 1 := by simp [change,z,ch a (by simp)]
    simp [e,Int.pow_succ,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

#print axioms avgBound
#print axioms slopeZero
end Promise.Cube
