import Depth
namespace Promise

def allMasks : Family Unit := ⟨fun _ => True, ⟨fun _ => False, trivial⟩, fun _ _ => trivial⟩
def bit : Fn Unit := fun z => z ()

theorem oneCert : BC allMasks bit 1 := by
  intro x _ b
  refine ⟨[()],by decide,?_⟩
  intro y _ same
  have eq : x = y := funext fun i => same i (by cases i; simp)
  rw [eq]

theorem oneBlock : Ternary allMasks bit (fun _ => True) 1 := by
  intro x _ l nd changes
  have mem (s) (hs : s ∈ l) : s () := by
    obtain ⟨_,y,_,e,d⟩ := changes s hs
    apply Classical.byContradiction
    intro no
    have h : x = y := funext fun i => e _ (by cases i; exact no)
    exact d (by rw [h])
  cases l with
  | nil => decide
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      exact ((List.pairwise_cons.mp nd).1 b (by simp) () (mem a (by simp)) (mem b (by simp))).elim

theorem oneDepth : Depth (output bit) (Legal allMasks) 2 := depth oneCert oneBlock

theorem mixed : Legal allMasks (fun _ => none) ∧
    ∀ b, ¬ Stable bit (fun _ => none) b := by
  refine ⟨trivial,fun b h => ?_⟩
  have := h (fun _ => !b) (by simp [Extends])
  cases b <;> simp [bit] at this
end Promise

-- Reports for the named results.
#print axioms Promise.oneCert
#print axioms Promise.oneBlock
#print axioms Promise.oneDepth
#print axioms Promise.mixed
