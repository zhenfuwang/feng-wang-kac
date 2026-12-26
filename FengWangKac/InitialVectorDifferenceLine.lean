import FengWangKac.InitialVectorDifferenceBasic

/-! # Differentiating the squared centered increments along coupled lines -/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialVectorDifference
open InitialDifference

variable {ι : Type*} [Fintype ι] {g : ι → ℝ → Velocity → ℝ} {t : ℝ}

def speed (u : Velocity → ℝ) (x h p q : Velocity) : ℝ :=
  ⟪gradient u (x+h), p+q⟫_ℝ + ⟪gradient u (x-h), p-q⟫_ℝ - 2 * ⟪gradient u x,p⟫_ℝ

private theorem first_line {u : Velocity → ℝ} (hu : ContDiff ℝ (1+1) u)
    (x h p q : Velocity) :
    deriv (fun r : ℝ => diff u (x+r • p) (h+r • q)) 0 = speed u x h p q := by
  have hc (v w : Velocity) : ContDiff ℝ (1+1) (fun r : ℝ => u (v+r • w)) :=
    hu.comp (by fun_prop : ContDiff ℝ (1+1) (fun r : ℝ => v+r • w))
  have hd (v w) := (hc v w).differentiable (by simp) 0
  have hf := hu.differentiable (by simp)
  simp only [diff,show ∀ r : ℝ, x+r • p+(h+r • q) = (x+h)+r • (p+q) from
    fun r => by rw [smul_add]; abel,
    show ∀ r : ℝ, x+r • p-(h+r • q) = (x-h)+r • (p-q) from
    fun r => by rw [smul_sub]; abel]
  have h₁ := hd (x+h) (p+q)
  have h₂ := hd (x-h) (p-q)
  rw [deriv_fun_sub (h₁.fun_add h₂) ((hd x p).const_mul 2),deriv_fun_add h₁ h₂,
    deriv_const_mul 2 (hd x p),velocity_deriv_zero (hf _),velocity_deriv_zero (hf _),
    velocity_deriv_zero (hf _)]
  rfl

private theorem square_line {u : Velocity → ℝ} (hu : ContDiff ℝ (1+1) u)
    (x h p q : Velocity) :
    deriv (deriv (fun r : ℝ => diff u (x+r • p) (h+r • q) ^ 2)) 0 =
      2 * diff u x h * (directionalSecond u (x+h) (p+q) +
        directionalSecond u (x-h) (p-q) - 2 * directionalSecond u x p) +
      2 * speed u x h p q ^ 2 := by
  obtain ⟨hc,he⟩ := diff_line hu x h p q
  simp only [sq]
  rw [second_mul hc hc,he,first_line hu]
  simp only [zero_smul,add_zero]
  ring

theorem energy_line (hg : ∀ i, ContDiff ℝ (1+1) (g i t)) (x h p q : Velocity) :
    ContDiff ℝ (1+1) (fun r : ℝ => energy g t (x+r • p) (h+r • q)) :=
  ContDiff.sum fun i _ => (diff_line (hg i) x h p q).1.pow 2

theorem energy_lap (hg : ∀ i, ContDiff ℝ (1+1) (g i t))
    (x h : Velocity) (S b : DiffusionFrame) :
    (∑ k, deriv (deriv (fun r : ℝ => energy g t (x+r • S k) (h+r • b k))) 0) =
      ∑ i, (2 * diff (g i t) x h * coupled (g i t) S b x h +
        2 * ∑ k, speed (g i t) x h (S k) (b k) ^ 2) := by
  let F (k : Fin 3) (i : ι) (r : ℝ) := diff (g i t) (x+r • S k) (h+r • b k) ^ 2
  have hs (k i) : ContDiff ℝ (1+1) (F k i) :=
    (diff_line (hg i) x h (S k) (b k)).1.pow 2
  have he (k : Fin 3) :
      deriv (deriv (fun r : ℝ => energy g t (x+r • S k) (h+r • b k))) 0 =
        ∑ i, deriv (deriv (F k i)) 0 := by
    have h₁ : deriv (fun r : ℝ => energy g t (x+r • S k) (h+r • b k)) =
        fun r => ∑ i, deriv (F k i) r := funext fun r =>
      deriv_fun_sum (A := F k) (fun i _ => (hs k i).differentiable (by simp) r)
    rw [h₁]
    exact deriv_fun_sum (A := fun i => deriv (F k i))
      (fun i _ => (hs k i).deriv'.differentiable le_rfl 0)
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [F,square_line (hg i),coupled,frameLaplacian,mul_sum,sum_add_distrib,
    sum_sub_distrib,mul_add,mul_sub]

theorem energy_time {x h : Velocity}
    (hd : ∀ i, DifferentiableAt ℝ (fun s => diff (g i s) x h) t) :
    HasDerivAt (fun s => energy g s x h)
      (∑ i, 2 * diff (g i t) x h * deriv (fun s => diff (g i s) x h) t) t := by
  refine HasDerivAt.fun_sum (A := fun i s => diff (g i s) x h ^ 2) (fun i _ => ?_)
  simpa using (hd i).hasDerivAt.pow 2

end FengWangKac.InitialVectorDifference
