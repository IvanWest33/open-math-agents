import Legendre

namespace A247824Legendre

/-- Continue a Legendre sieve in ascending prime order. The input count lets a
certificate resume from the end of the preceding block without recomputing it. -/
def removeBlock (x : ℕ) : List ℕ → ℕ → List ℕ → ℕ
  | _, v, [] => v
  | ps, v, p :: more =>
    let next := if x < p then (if x = 0 then 0 else 1) else v - phi ps (x / p)
    removeBlock x (p :: ps) next more

theorem removeBlock_spec (x : ℕ) (more ps : List ℕ) :
    phi (more.reverse ++ ps) x = removeBlock x ps (phi ps x) more := by
  induction more generalizing ps with
  | nil => rfl
  | cons p more ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (p :: ps)

theorem checkedBlock {x start finish : ℕ} {ps all : List ℕ} (more : List ℕ)
    (shape : more.reverse ++ ps = all) (prev : phi ps x = start)
    (value : removeBlock x ps start more = finish) : phi all x = finish := by
  rw [←shape, removeBlock_spec, prev, value]

end A247824Legendre
