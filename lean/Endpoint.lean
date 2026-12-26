import Stencil

namespace Promise.Grid

def mass (f : Fn) : Nat → Nat
  | 0 => 0
  | n+1 => mass f n + (f (n+1 : Nat)).natAbs

theorem narrow {w : Nat} (f : Fn) (n : Nat)
    (h : ∀ j : Nat, 1 ≤ j → j ≤ n → j*j*(f j).natAbs ≤ w) :
    mass f n ≤ 2*w := by
  have aux (k : Nat) (hk : 0 < k) (le : k ≤ n) :
      k * mass f k + w ≤ k * (2*w) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have b := h (k+1) (by omega) le
      by_cases a : k = 0
      · subst k
        simp [mass] at b ⊢
        omega
      have u := Nat.mul_le_mul_left (k+1) (ih (by omega) (by omega))
      apply Nat.le_of_mul_le_mul_left (c:=k) _ (by omega)
      rw [mass,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm k (k+1),
        Nat.mul_left_comm k (k+1) (2*w)]
      rw [Nat.mul_add, Nat.succ_mul k w] at u
      rw [Nat.mul_assoc, Nat.succ_mul k ((k+1)*_)] at b
      omega
  by_cases p : n = 0
  · simp [p,mass]
  exact Nat.le_of_mul_le_mul_left (by have := aux n (by omega) (by omega); omega : n * _ ≤ n * _)
    (by omega)

theorem cost (d n : Nat) (f : Fn) (h : f 0 = 0)
    (supp : ∀ t, -(d:Int) ≤ t → t ≤ d → (t < -(n:Int) ∨ (n:Int) < t) → f t = 0) :
    (diff (2*d) f (-d)).natAbs ≤ (mass f n + mass (fun x => f (-x)) n) * weight d 0 := by
  induction n generalizing f with
  | zero =>
    rw [localZero]
    · exact Nat.zero_le _
    intro t a b
    by_cases e : t = 0
    · rw [e,h]
    exact supp t a (by omega) (by omega)
  | succ n ih =>
    let k : Int := ↑(n+1)
    let g := fun t => f t - f k * spike k t - f (-k) * spike (-k) t
    have out (t) (u : -(n:Int) ≤ t) (v : t ≤ n) : g t = f t := by
      simp [g,spike,show t ≠ k by unfold k; omega,show t ≠ -k by unfold k; omega]
    have e : mass g n = mass f n ∧ mass (fun t => g (-t)) n = mass (fun t => f (-t)) n := by
      have aux (j : Nat) (b : j ≤ n) :
          mass g j = mass f j ∧ mass (fun t => g (-t)) j = mass (fun t => f (-t)) j := by
        induction j with
        | zero => exact ⟨rfl,rfl⟩
        | succ j a =>
          obtain ⟨l,r⟩ := a (by omega)
          simp only [mass,l,r,out (↑(j+1)) (by omega) (by omega),out (-↑(j+1)) (by omega) (by omega)]
          simp
      exact aux n (by omega)
    have b := ih g (by rw [out 0 (by omega) (by omega),h]) (by
      intro t a b c
      by_cases p : t = k
      · simp [g,spike,p,show k ≠ -k by unfold k; omega]
      by_cases q : t = -k
      · simp [g,spike,q,show -k ≠ k by unfold k; omega]
      simp [g,spike,p,q,supp t a b (by unfold k at *; omega)])
    rw [e.1,e.2] at b
    unfold g at b
    rw [remove,remove] at b
    let D := diff (2*d) f (-d)
    let a := f k * diff (2*d) (spike k) (-d)
    let c := f (-k) * diff (2*d) (spike (-k)) (-d)
    have aa : a.natAbs ≤ (f k).natAbs * weight d 0 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (spikeBound _ _)
    have cc : c.natAbs ≤ (f (-k)).natAbs * weight d 0 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (spikeBound _ _)
    change (D - a - c).natAbs ≤ _ at b
    have t : D.natAbs ≤ (D-a-c).natAbs + a.natAbs + c.natAbs := by omega
    apply Nat.le_trans t
    simp only [mass,Nat.add_mul] at b ⊢
    unfold k at aa cc
    omega

-- A constant-factor endpoint estimate from a central finite difference.
theorem endpoint {d w : Nat} {f : Fn} (hd : 0 < d) (p : Poly (2*d-2) f)
    (h : ∀ t : Int, -(d:Int) ≤ t → t ≤ d → t.natAbs*t.natAbs*(f t).natAbs ≤ w) :
    (f 0).natAbs ≤ 4*w := by
  let g := fun t => f t - f 0 * spike 0 t
  have a := cost d d g (by simp [g,spike]) (by intro t a b c; omega)
  have u := narrow (w:=w) g d (by
    intro j b l
    simpa [g,spike,show (j:Int) ≠ 0 by omega] using h j (by omega) (by omega))
  have v := narrow (w:=w) (fun t => g (-t)) d (by
    intro j b l
    simpa [g,spike,show (j:Int) ≠ 0 by omega] using h (-↑j) (by omega) (by omega))
  unfold g at a
  rw [remove,vanish p (by omega),Int.zero_sub,Int.natAbs_neg,Int.natAbs_mul,center] at a
  apply Nat.le_of_mul_le_mul_right _ (positive d)
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (show mass g d + mass (fun x => g (-x)) d ≤ 4*w by omega))

#print axioms endpoint
end Promise.Grid
