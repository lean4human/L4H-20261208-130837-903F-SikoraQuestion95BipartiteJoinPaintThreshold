import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Sigma

/-- A vertex consists of a part index and a vertex within that part. -/
abbrev SikoraPaintVertex {r : ℕ} (sizes : Fin r → ℕ) := Σ i : Fin r, Fin (sizes i)

structure SikoraPaintPosition {r : ℕ} (sizes : Fin r → ℕ) where
  remaining : Finset (SikoraPaintVertex sizes)
  tokens : SikoraPaintVertex sizes → ℕ

open scoped BigOperators

variable {r : ℕ} {sizes : Fin r → ℕ}

def sikoraPaintSafe (p : SikoraPaintPosition sizes) : Prop :=
  ∀ v ∈ p.remaining, 0 < p.tokens v

instance (p : SikoraPaintPosition sizes) : Decidable (sikoraPaintSafe p) := by
  unfold sikoraPaintSafe
  infer_instance

def sikoraPaintMark (p : SikoraPaintPosition sizes) (marked : Finset (SikoraPaintVertex sizes)) :
    Prop :=
  marked.Nonempty ∧ marked ⊆ p.remaining

def sikoraPaintGraph {r : ℕ} (sizes : Fin r → ℕ) : SimpleGraph (SikoraPaintVertex sizes) :=
  SimpleGraph.completeMultipartiteGraph (fun i => Fin (sizes i))

def sikoraPaintReply (marked painted : Finset (SikoraPaintVertex sizes)) : Prop :=
  painted ⊆ marked ∧ ∀ v ∈ painted, ∀ w ∈ painted, ¬ (sikoraPaintGraph sizes).Adj v w

def sikoraPaintNext (p : SikoraPaintPosition sizes)
    (marked painted : Finset (SikoraPaintVertex sizes)) : SikoraPaintPosition sizes where
  remaining := p.remaining \ painted
  tokens v := if v ∈ marked then p.tokens v - 1 else p.tokens v

def sikoraPaintBudget (p : SikoraPaintPosition sizes) : ℕ :=
  ∑ v : SikoraPaintVertex sizes, if v ∈ p.remaining then p.tokens v else 0

def sikoraPaintRound (q p : SikoraPaintPosition sizes) : Prop :=
  sikoraPaintSafe p ∧ ∃ marked painted,
    sikoraPaintMark p marked ∧ sikoraPaintReply marked painted ∧
      q = sikoraPaintNext p marked painted

theorem sikoraPaintRound_wellFounded : WellFounded (sikoraPaintRound (sizes := sizes)) := by
  apply (measure sikoraPaintBudget).wf.mono
  rintro _ p ⟨safe, marked, painted, legalMark, _, rfl⟩
  change sikoraPaintBudget (sikoraPaintNext p marked painted) < sikoraPaintBudget p
  unfold sikoraPaintBudget
  apply Finset.sum_lt_sum
  · intro v _
    by_cases remaining : v ∈ p.remaining
    · by_cases removed : v ∈ painted
      · simp [sikoraPaintNext, remaining, removed]
      · by_cases hit : v ∈ marked <;> simp [sikoraPaintNext, remaining, removed, hit]
    · simp [sikoraPaintNext, remaining]
  · obtain ⟨v, hit⟩ := legalMark.1
    have remaining := legalMark.2 hit
    have positive := safe v remaining
    refine ⟨v, Finset.mem_univ _, ?_⟩
    by_cases removed : v ∈ painted
    · simpa [sikoraPaintNext, remaining, removed] using positive
    · simp [sikoraPaintNext, remaining, removed, hit, positive]

/-- With no vertices left, every legal mark has a reply vacuously.
A vertex may be painted with its last token because safety applies after the reply. -/
def sikoraPaintWinning (p : SikoraPaintPosition sizes) : Prop :=
  sikoraPaintRound_wellFounded.fix
    (fun p recurse => if safe : sikoraPaintSafe p then
      ∀ marked, (legalMark : sikoraPaintMark p marked) →
        ∃ painted : {painted // sikoraPaintReply marked painted},
          recurse (sikoraPaintNext p marked painted.val)
            ⟨safe, marked, painted.val, legalMark, painted.property, rfl⟩
      else False) p

/-- The first two parts have size m, and the k singleton parts form the joined clique. -/
def sikoraPaintParts (m k : ℕ) (i : Fin (k + 2)) : ℕ :=
  if i.val < 2 then m else 1

noncomputable def sikoraPaintNumber (m k : ℕ) : ℕ :=
  sInf {n | sikoraPaintWinning (⟨Finset.univ, fun _ => n⟩ :
    SikoraPaintPosition (sikoraPaintParts m k))}

/-- Sikora's Question 9.5. Every positive side size has a least successful clique size,
and those least sizes grow linearly. Writing the lower bound as m ≤ A * k avoids division. -/
def wishpool_target_prop : Prop :=
  ∃ A B N : ℕ, 0 < A ∧ 0 < B ∧ 0 < N ∧
    ∀ m : ℕ, 0 < m →
      ∃ k : ℕ, IsLeast {j : ℕ | sikoraPaintNumber m j = j + 2} k ∧
        (N ≤ m → m ≤ A * k ∧ k ≤ B * m)
