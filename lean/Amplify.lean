import Endpoint

namespace Promise.Grid

-- t² p(t) / w is the input probability. Keeping w separate allows
-- composition, including the slope at zero, using only integers.
def Admissible (w : Nat) (p : Fn) (t : Int) :=
  0 ≤ t*t*p t ∧ t*t*p t ≤ w

def Lift (d b : Nat) :=
  ∀ (r w : Nat) (p : Fn), 0 < r → 0 < w → Poly (2*r-2) p →
    ∃ (W : Nat) (q : Fn), 0 < W ∧ Poly (2*(d*r)-2) q ∧
      w*(q 0).natAbs = b*W*(p 0).natAbs ∧
      ∀ t, Admissible w p t → Admissible W q t

theorem iterate {d b : Nat} (hd : 0 < d) (lift : Lift d b) (k w : Nat) (hw : 0 < w) :
    ∃ (W : Nat) (q : Fn), 0 < W ∧ Poly (2*d^k-2) q ∧
      w*(q 0).natAbs = b^k*W ∧
      ∀ t : Int, t*t ≤ w → Admissible W q t := by
  induction k with
  | zero =>
    refine ⟨w,fun _ => 1,hw,Poly.const _,by simp,?_⟩
    intro t ht
    simp only [Admissible,Int.mul_one]
    refine ⟨?_,ht⟩
    by_cases h : 0 ≤ t
    · exact Int.mul_nonneg h h
    simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t by omega)
  | succ k ih =>
    obtain ⟨v,p,hv,hp,s,a⟩ := ih
    obtain ⟨W,q,hW,hq,e,u⟩ := lift _ v p (Nat.pow_pos hd) hv hp
    rw [Nat.pow_succ,Nat.mul_comm (d^k),Nat.pow_succ]
    refine ⟨W,q,hW,hq,?_,fun t ht => u t (a _ ht)⟩
    apply Nat.eq_of_mul_eq_mul_left hv
    rw [Nat.mul_left_comm v w,e,Nat.mul_left_comm w (b*W),s]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem weak {d b : Nat} (hd : 0 < d) (lift : Lift d b) (k : Nat) :
    b^k ≤ 4 * (d*d)^k := by
  let n := d^k
  have hn : 0 < n := Nat.pow_pos hd
  obtain ⟨w,q,hw,hq,e,u⟩ := iterate hd lift k (n*n) (Nat.mul_pos hn hn)
  have bound := endpoint (w:=w) hn hq (by
    intro t ht le
    have a : t.natAbs ≤ n := by omega
    have v : t*t ≤ (↑(n*n) : Int) := by
      have m := Nat.mul_le_mul a a
      rw [← Int.natAbs_mul] at m
      omega
    obtain ⟨nz,upper⟩ := u t v
    rw [← Int.natAbs_mul,← Int.natAbs_mul]
    omega)
  apply Nat.le_of_mul_le_mul_right _ hw
  rw [← e,Nat.mul_pow]
  exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (by
    simp only [n,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.le_refl])

theorem exactBound {d b : Nat} (hd : 0 < d) (lift : Lift d b) : b ≤ d*d := by
  let a := d*d
  have ha : 0 < a := Nat.mul_pos hd hd
  apply Nat.le_of_not_lt
  intro bad
  have bern (k : Nat) : (a+k+1)*a^k ≤ b^(k+1) := by
    induction k with
    | zero => simpa [a] using bad
    | succ k ih =>
      rw [Nat.pow_succ b (k+1)]
      apply Nat.le_trans _ (Nat.mul_le_mul ih (show a+1 ≤ b from bad))
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_right_comm _ (a^k) a,
        Nat.mul_right_comm (a+k+1) (a^k)]
      apply Nat.mul_le_mul_right
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  have e := Nat.le_trans (bern (4*a)) (weak hd lift (4*a+1))
  change _ ≤ 4*a^(4*a+1) at e
  rw [Nat.pow_succ a, Nat.mul_comm (a^(4*a)),← Nat.mul_assoc 4 a] at e
  have := Nat.le_of_mul_le_mul_right e (Nat.pow_pos ha)
  omega

#print axioms exactBound
end Promise.Grid
