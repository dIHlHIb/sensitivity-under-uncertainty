import Poly
namespace Promise.Grid

def spike (a : Int) : Fn := fun x => if x = a then 1 else 0
def weight : Nat → Int → Nat
  | 0, x => if x = 0 then 1 else 0
  | d+1, x => weight d (x-1) + 2 * weight d x + weight d (x+1)

theorem positive (d : Nat) : 0 < weight d 0 := by
  induction d with
  | zero => decide
  | succ d ih => rw [weight]; omega

theorem symmetric (d : Nat) (x : Int) : weight d (-x) = weight d x := by
  induction d generalizing x with
  | zero => simp [weight]
  | succ d ih =>
    rw [weight,weight,show -x-1 = -(x+1) by omega,show -x+1 = -(x-1) by omega,
      ih,ih,ih]
    omega

theorem falling (d : Nat) (x : Int) (hx : 0 ≤ x) : weight d (x+1) ≤ weight d x := by
  induction d generalizing x with
  | zero => simp [weight,show x+1 ≠ 0 by omega]
  | succ d ih =>
    rw [weight,weight,show x+1-1=x by omega]
    have := ih x hx
    have := ih (x+1) (by omega)
    by_cases e : x = 0
    · subst x
      rw [show (0:Int)-1 = -(0+1) by decide,symmetric]
      omega
    have u := ih (x-1) (by omega)
    rw [show x-1+1=x by omega] at u
    omega

theorem peak (d : Nat) (x : Int) : weight d x ≤ weight d 0 := by
  have a (n : Nat) : weight d n ≤ weight d 0 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans (falling d n (by omega)) ih
  by_cases h : x < 0
  · rw [← symmetric]
    simpa [Int.toNat_of_nonneg (show 0 ≤ -x by omega)] using a (-x).toNat
  simpa [Int.toNat_of_nonneg (show 0 ≤ x by omega)] using a x.toNat

theorem shift (n : Nat) (f : Fn) (x : Int) :
    diff (n+1) f x = diff n f (x+1) - diff n f x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (step f)

theorem kernel (d : Nat) (a x : Int) :
    diff (2*d) (spike a) x =
      if (x-a)%2 = 0 then (weight d (x-a+d) : Int) else -(weight d (x-a+d) : Int) := by
  induction d generalizing x with
  | zero =>
    by_cases e : x = a
    · simp [e,diff,spike,weight]
    simp [spike,weight,diff,e,show x-a ≠ 0 by omega]
  | succ d ih =>
    rw [Nat.mul_succ,shift,shift,shift,ih,ih,ih]
    rw [weight]
    have e : x-a+((d+1 : Nat) : Int)-1 = x-a+d := by omega
    have u : x-a+((d+1 : Nat) : Int) = x+1-a+d := by omega
    have v : x-a+((d+1 : Nat) : Int)+1 = x+1+1-a+d := by omega
    rw [e,v,u]
    split <;> split <;> split <;> omega

theorem spikeBound (d : Nat) (a : Int) :
    (diff (2*d) (spike a) (-d)).natAbs ≤ weight d 0 := by
  rw [kernel]
  split
  · exact peak _ _
  rw [Int.natAbs_neg]; exact peak _ _

theorem center (d : Nat) :
    (diff (2*d) (spike 0) (-d)).natAbs = weight d 0 := by
  rw [kernel]
  split <;> simp [show -(d:Int)+d=0 by omega]

theorem remove (n : Nat) (f g : Fn) (a x : Int) :
    diff n (fun t => f t - a*g t) x = diff n f x - a * diff n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [shift,shift,shift,ih,ih,Int.mul_sub]; omega

theorem localZero (n : Nat) (f : Fn) (x : Int)
    (h : ∀ y, x ≤ y → y ≤ x+n → f y = 0) : diff n f x = 0 := by
  induction n generalizing x with
  | zero => exact h x (by omega) (by omega)
  | succ n ih =>
    rw [shift,ih (x+1) (by intro y a b; apply h <;> omega),
      ih x (by intro y a b; apply h <;> omega)]
    decide

#print axioms kernel
end Promise.Grid
