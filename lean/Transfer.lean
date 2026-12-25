import Std
namespace Promise
variable {I : Type}
abbrev Word (I : Type) := I → Option Bool
abbrev Total (I : Type) := I → Bool
abbrev SetI (I : Type) := I → Prop
abbrev Fn (I : Type) := Total I → Bool

structure Family (I : Type) where
  allow : SetI I → Prop
  nonempty : ∃ s, allow s
  down : ∀ {s t}, allow s → (∀ i, t i → s i) → allow t

def Mask (x : Word I) := fun i => x i = none
def Legal (A : Family I) (x : Word I) := A.allow (Mask x)
def Extends (z : Total I) (x : Word I) :=
  ∀ i b, x i = some b → z i = b
def Stable (f : Fn I) (x : Word I) (b : Bool) :=
  ∀ z, Extends z x → f z = b

-- An output is the pair of indicators of the two stable colours.
-- Both false represents unknown. Tests keep the mask fixed.
def output (f : Fn I) (x : Word I) : Bool → Prop := Stable f x
def test (f : Fn I) (b : Bool) (x : Word I) := Stable f x b
def slice (x y : Word I) := Mask y = Mask x

def fill (x : Word I) (z : Total I) : Total I := fun i => (x i).getD (z i)
def word (z : Total I) : Word I := fun i => some (z i)
theorem filled (x : Word I) (z) : Extends (fill x z) x := by
  intro i b h; simp [fill,h]
theorem pureExt (z : Total I) : Extends z (word z) := by
  intro i b h; exact Option.some.inj h
theorem pureTest {z : Total I} {f : Fn I} {b} : test f b (word z) ↔ f z = b := by
  constructor
  · intro h; exact h _ (pureExt z)
  intro h w hw
  have e : w = z := funext fun i => hw i _ rfl
  rw [e,h]
theorem legalWord (A : Family I) (z : Total I) : Legal A (word z) := by
  obtain ⟨s,h⟩ := A.nonempty
  exact A.down h (by intro i hi; simp [Mask,word] at hi)

theorem unique {f : Fn I} {x b c} (h : Stable f x b) (g : Stable f x c) : b = c :=
  (h _ (filled x (fun _ => false))).symm.trans (g _ (filled x (fun _ => false)))

theorem different {f : Fn I} {x y b} (a : Stable f x b) (h : output f y ≠ output f x) :
    ¬ Stable f y b := by
  intro d; apply h; funext c; apply propext
  exact ⟨fun e => unique d e ▸ a,fun e => unique a e ▸ d⟩

theorem witness {f : Fn I} {x b} (h : ¬ Stable f x b) :
    ∃ z, Extends z x ∧ f z ≠ b := by
  apply Classical.byContradiction
  intro e; apply h; intro z hz
  exact Classical.byContradiction fun ne => e ⟨z,hz,ne⟩

def restrictFace (x : Word I) (z : Total I) : Word I :=
  fun i => (x i).map fun _ => z i
theorem restricted (x : Word I) (z : Total I) :
    slice x (restrictFace x z) ∧ Extends z (restrictFace x z) := by
  constructor
  · funext i; simp [Mask,restrictFace]
  intro i b h
  cases e : x i <;> simp [restrictFace,e] at h
  exact h

theorem keep {x : Word I} {z} (h : Extends z x) (i) : restrictFace x z i = x i := by
  cases e : x i with
  | none => simp [restrictFace,e]
  | some b => simp [restrictFace,e,h i b e]

def outside (s : SetI I) (x y : Word I) := ∀ i, ¬s i → x i = y i

-- A packing block may contain redundant indices. It can always
-- be shrunk to its nonempty difference set without losing disjointness.
def Change {α : Type} (domain : Word I → Prop) (g : Word I → α) (x : Word I)
    (s : SetI I) := ∃ y, domain y ∧ outside s x y ∧ g y ≠ g x
def Independent (l : List (SetI I)) := l.Pairwise (fun a b => ∀ i, a i → ¬ b i)
def Single (s : SetI I) := ∀ i j, s i → s j → i = j

def AtMost {α : Type} (domain : Word I → Prop) (g : Word I → α) (x : Word I)
    (shape : SetI I → Prop) (k : Nat) :=
  ∀ l, Independent l → (∀ s ∈ l, shape s ∧ Change domain g x s) → l.length ≤ k

def Ternary (A : Family I) (f : Fn I) (shape : SetI I → Prop) (k : Nat) :=
  ∀ x, Legal A x → AtMost (Legal A) (output f) x shape k
def Boolean (A : Family I) (f : Fn I) (shape : SetI I → Prop) (k : Nat) :=
  ∀ x, Legal A x → ∀ b, AtMost (slice x) (test f b) x shape k

variable {A : Family I} {f : Fn I} {k : Nat} {shape : SetI I → Prop}
theorem lower (h : Ternary A f shape k) : Boolean A f shape k := by
  intro x hx b l nd hl
  apply h x hx l nd
  intro s hs
  obtain ⟨p,y,hy,e,d⟩ := hl s hs
  exact ⟨p,y,by unfold Legal; rw [hy]; exact hx,e,fun eq => d (congrFun eq b)⟩

theorem stableTransfer {x b s} (hx : Stable f x b) (ch : Change (Legal A) (output f) x s) :
    Change (slice x) (test f b) x s := by
  obtain ⟨y,_,e,d⟩ := ch
  obtain ⟨z,hz,g⟩ := witness (different hx d)
  refine ⟨restrictFace x z,(restricted x z).1,?_,?_⟩
  · intro i hi
    unfold restrictFace; rw [e i hi]
    exact (keep hz i).symm
  intro eq
  have u : test f b (restrictFace x z) := eq.symm ▸ (show test f b x from hx)
  exact g (u z (restricted x z).2)

theorem unknownTransfer {x y s b z} (e : outside s x y) (hy : Stable f y b)
    (hz : Extends z x) (ne : f z ≠ b) :
    Change (slice (word z)) (test f b) (word z) s := by
  refine ⟨word (fill y z),?_,?_,?_⟩
  · funext i; simp [Mask,word]
  · intro i hi; unfold word fill; rw [← e i hi]
    cases u : x i with
    | none => rfl
    | some c => simp [hz i c u]
  intro eq; apply ne; apply pureTest.mp
  rw [← eq]
  exact pureTest.mpr (hy _ (filled _ _))

theorem partition {α : Type} {P Q : α → Prop} {R : α → α → Prop} {l : List α}
    (ind : l.Pairwise R) (h : ∀ x ∈ l, P x ∨ Q x) :
    ∃ a b : List α, a.Pairwise R ∧ b.Pairwise R ∧
      (∀ x ∈ a, x ∈ l ∧ P x) ∧ (∀ x ∈ b, x ∈ l ∧ Q x) ∧ l.length = a.length+b.length := by
  induction l with
  | nil => exact ⟨[],[],by simp⟩
  | cons x l ih =>
    obtain ⟨r,nd⟩ := List.pairwise_cons.mp ind
    obtain ⟨a,b,pa,pb,ha,hb,eq⟩ := ih nd (fun y hy => h y (by simp [hy]))
    rcases h x (by simp) with p|q
    · refine ⟨x::a,b,List.pairwise_cons.mpr ⟨fun y hy => r y (ha y hy).1,pa⟩,pb,?_,?_,by simp [eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩
      · intro y hy; rcases List.mem_cons.mp hy with rfl|g
        · exact ⟨by simp,p⟩
        exact ⟨List.mem_cons_of_mem _ (ha y g).1,(ha y g).2⟩
      exact fun y g => ⟨List.mem_cons_of_mem _ (hb y g).1,(hb y g).2⟩
    refine ⟨a,x::b,pa,List.pairwise_cons.mpr ⟨fun y hy => r y (hb y hy).1,pb⟩,?_,?_,by simp [eq,Nat.add_assoc]⟩
    · exact fun y g => ⟨List.mem_cons_of_mem _ (ha y g).1,(ha y g).2⟩
    intro y hy; rcases List.mem_cons.mp hy with rfl|g
    · exact ⟨by simp,q⟩
    exact ⟨List.mem_cons_of_mem _ (hb y g).1,(hb y g).2⟩

theorem upper (h : Boolean A f shape k) : Ternary A f shape (2*k) := by
  intro x hx l nd hl
  by_cases a : ∃ b, Stable f x b
  · obtain ⟨b,hb⟩ := a
    have := h x hx b l nd (fun s hs => ⟨(hl s hs).1,stableTransfer hb (hl s hs).2⟩)
    omega
  let P := fun b s => ∃ y, outside s x y ∧ Stable f y b
  have casesOut (s) (hs : s ∈ l) : P false s ∨ P true s := by
    obtain ⟨y,_,e,d⟩ := (hl s hs).2
    by_cases b : ∃ c, Stable f y c
    · obtain ⟨c,hc⟩ := b; cases c
      · exact .inl ⟨y,e,hc⟩
      exact .inr ⟨y,e,hc⟩
    exact (d (by funext c; apply propext
                 exact ⟨fun g => (b ⟨c,g⟩).elim,fun g => (a ⟨c,g⟩).elim⟩)).elim
  have bound (b : Bool) (r : List (SetI I)) (pr : Independent r) (hr : ∀ s ∈ r, s ∈ l ∧ P b s) :
      r.length ≤ k := by
    obtain ⟨z,hz,g⟩ := witness (f:=f) (x:=x) (b:=b) (fun u => a ⟨_,u⟩)
    apply h (word z) (legalWord _ _) b r pr
    intro s hs
    obtain ⟨m,y,e,d⟩ := hr s hs
    exact ⟨(hl s m).1,unknownTransfer e d hz g⟩
  obtain ⟨u,v,pu,pv,hu,hv,eq⟩ := partition nd casesOut
  have := bound false u pu hu
  have := bound true v pv hv
  omega

theorem sensitivity (h : Boolean A f Single k) : Ternary A f Single (2*k) := upper h
theorem blockSensitivity (h : Boolean A f (fun _ => True) k) :
    Ternary A f (fun _ => True) (2*k) := upper h
#print axioms lower
#print axioms upper
#print axioms sensitivity
#print axioms blockSensitivity
end Promise

-- Reports for the named results.
#print axioms Promise.filled
#print axioms Promise.pureExt
#print axioms Promise.pureTest
#print axioms Promise.legalWord
#print axioms Promise.unique
#print axioms Promise.different
#print axioms Promise.witness
#print axioms Promise.restricted
#print axioms Promise.keep
#print axioms Promise.stableTransfer
#print axioms Promise.unknownTransfer
#print axioms Promise.partition
