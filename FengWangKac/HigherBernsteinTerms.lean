import FengWangKac.HigherBernsteinBasic

/-!
# Distributing ordered derivatives over the two factors

A split consists of two subwords, one differentiating the coefficient
and one differentiating the density. We list just the splits with a
nonempty first word. The multiplicity of identical subwords is important
when an index occurs several times.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac.HigherBernstein
open Higher Bernstein

abbrev Split := Word × Word

def left (i : Fin 3) (p : Split) : Split := (i :: p.1, p.2)

def right (i : Fin 3) (p : Split) : Split := (p.1, i :: p.2)

def splits : Word → List Split
  | [] => []
  | i :: I => ([i],I) :: ((splits I).map (left i) ++ (splits I).map (right i))

theorem splits_length (I : Word) : (splits I).length + 1 = 2 ^ I.length := by
  induction I with
  | nil => simp [splits]
  | cons i I ih =>
    simp only [splits,List.length_cons,List.length_append,List.length_map,pow_succ]
    omega

theorem split_lengths {I : Word} {p : Split} (hp : p ∈ splits I) :
    0 < p.1.length ∧ p.1.length + p.2.length = I.length := by
  induction I generalizing p with
  | nil => simp [splits] at hp
  | cons i I ih =>
    simp only [splits,List.mem_cons,List.mem_append,List.mem_map] at hp
    rcases hp with rfl | ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · simp [Nat.add_comm]
    · have h := ih hq
      simp only [left,List.length_cons]
      omega
    · have h := ih hq
      simp only [right,List.length_cons]
      omega

/-- Entrywise differentiability below order m suffices. No square root
of the diffusion matrix is differentiated. -/
def Regular (m : ℕ) (A : Entries) : Prop :=
  ∀ d, d < m → ∀ (I : Fin d → Fin 3) i j, Differentiable ℝ (orderedD I (A i j))

def jet (A : Entries) (I : Word) : Entries := fun i j => partialD I (A i j)

def term (A : Entries) (f : Velocity → ℝ) (p : Split) (v : Velocity) :=
  contract (jet A p.1) (partialD p.2 f) v +
    8 * π * (partialD p.1 f v * partialD p.2 f v)

variable {m : ℕ} {A : Entries} {f : Velocity → ℝ}

theorem Regular.jet_regular (ha : Regular m A) {I : Word} (hi : I.length < m) :
    regular (jet A I) := by
  intro i j
  simpa only [jet,orderedD_get] using ha _ hi I.get i j

theorem term_diff (ha : Regular m A) (hf : ContDiff ℝ ∞ f) {p : Split}
    (hp : p.1.length < m) : Differentiable ℝ (term A f p) :=
  (contract_diff (ha.jet_regular hp) (smooth hf p.2)).add
    ((((smooth hf p.1).mul (smooth hf p.2)).differentiable (by simp)).const_mul _)

private theorem D_times {g h : Velocity → ℝ} (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (e v : Velocity) :
    D e (fun x => 8 * π * (g x * h x)) v =
      8 * π * (D e g v * h v + g v * D e h v) := by
  rw [← D_mul hg hh]
  simp only [D,fderiv_const_mul ((hg v).fun_mul (hh v)),
    ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem term_derivative (ha : Regular m A) (hf : ContDiff ℝ ∞ f) {p : Split}
    (hp : p.1.length < m) (i : Fin 3) (v : Velocity) :
    D (basis i) (term A f p) v =
      term A f (left i p) v + term A f (right i p) v := by
  have hg := (smooth hf p.1).differentiable (by simp)
  have hh := (smooth hf p.2).differentiable (by simp)
  have he : jet A (i :: p.1) = partialEntries (basis i) (jet A p.1) := rfl
  unfold term
  rw [D_add (contract_diff (ha.jet_regular hp) (smooth hf p.2))
      ((hg.fun_mul hh).const_mul _),
    contract_derivative (ha.jet_regular hp) (smooth hf p.2),D_times hg hh]
  simp only [left,right,he,cons]
  ring

end FengWangKac.HigherBernstein
