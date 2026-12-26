import FengWangKac.HigherBernsteinTerms

/-!
# Arbitrary-order Leibniz rule for the Landau equation

The leading term differentiates only the density. Each other term
differentiates either the diffusion matrix or the reaction coefficient
at least once. The splitting recursion retains the exact multiplicities.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.HigherBernstein
open Higher Bernstein

variable {m : ℕ} {A : Entries} {f : Velocity → ℝ}

def collect (A : Entries) (f : Velocity → ℝ) (l : List Split) (v : Velocity) :=
  (l.map fun p => term A f p v).sum

@[simp] theorem collect_nil (A : Entries) (f : Velocity → ℝ) :
    collect A f [] = fun _ => 0 := rfl

@[simp] theorem collect_cons (A : Entries) (f : Velocity → ℝ) (l : List Split) (p : Split) :
    collect A f (p::l) = fun v => term A f p v + collect A f l v := rfl

theorem collect_diff (ha : Regular m A) (hf : ContDiff ℝ ∞ f)
    {l : List Split} (hl : ∀ p ∈ l, p.1.length < m) : Differentiable ℝ (collect A f l) := by
  induction l with
  | nil => exact differentiable_const 0
  | cons p l ih =>
    exact (term_diff ha hf (p := p) (hl p (by simp))).add
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

theorem collect_derivative (ha : Regular m A) (hf : ContDiff ℝ ∞ f)
    {l : List Split} (hl : ∀ p ∈ l, p.1.length < m) (i : Fin 3) (v : Velocity) :
    D (basis i) (collect A f l) v =
      collect A f (l.map (left i)) v + collect A f (l.map (right i)) v := by
  induction l with
  | nil => simp [D]
  | cons p l ih =>
    have hp := hl p (by simp)
    have hq : ∀ q ∈ l, q.1.length < m := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [collect_cons,D_add (term_diff ha hf (p := p) hp) (collect_diff ha hf hq),
      term_derivative ha hf (p := p) hp,ih hq,List.map_cons,List.map_cons,collect_cons,collect_cons]
    ring

def remainder (A : Entries) (f : Velocity → ℝ) (I : Word) := collect A f (splits I)

theorem distribute (ha : Regular m A) (hf : ContDiff ℝ ∞ f) {I : Word} (hi : I.length ≤ m) :
    partialD I (term A f ([],[])) =
      fun v => term A f ([],I) v + remainder A f I v := by
  induction I with
  | nil =>
    funext x
    simp [remainder,splits]
  | cons i I ih =>
    have hI : I.length < m := hi
    have hq : ∀ p ∈ splits I, p.1.length < m := by
      intro p hp
      have h := split_lengths hp
      omega
    have hz : ([] : Word).length < m := by simp; omega
    funext x
    rw [cons,ih hI.le,remainder,D_add (term_diff ha hf (p := ([],I)) hz) (collect_diff ha hf hq),
      term_derivative ha hf (p := ([],I)) hz,collect_derivative ha hf hq]
    simp only [remainder,splits,List.map_cons,List.sum_cons,left,right,collect,List.map_append,List.sum_append]
    ring

theorem leading (hf : ContDiff ℝ ∞ f) (σ : Velocity → DiffusionFrame) (I : Word) (v : Velocity) :
    term (entries σ) f ([],I) v =
      frameLaplacian (σ v) (partialD I f) v + 8 * π * f v * partialD I f v := by
  change contract (entries σ) (partialD I f) v + 8 * π * (f v * partialD I f v) = _
  rw [contract_entries (smooth hf I), mul_assoc (8 * π)]

theorem leibniz {σ : Velocity → DiffusionFrame} (ha : Regular m (entries σ))
    (hf : ContDiff ℝ ∞ f) (I : Fin m → Fin 3) (v : Velocity) :
    orderedD I (fun x => frameLaplacian (σ x) f x + 8 * π * f x ^ 2) v =
      frameLaplacian (σ v) (orderedD I f) v + 8 * π * f v * orderedD I f v +
      remainder (entries σ) f (List.ofFn I) v := by
  have he : (fun x => frameLaplacian (σ x) f x + 8 * π * f x ^ 2) =
      term (entries σ) f ([],[]) := by
    funext x
    rw [leading hf σ []]
    simp [sq,mul_assoc]
  rw [he,orderedD,distribute ha hf (by simp : (List.ofFn I).length ≤ m)]
  simp only [leading hf]

end FengWangKac.HigherBernstein
