import FengWangKac.BoltzmannLinearSwap

/-! # The localized linear exponential estimate of Section 5 -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def linearScale (A : ℝ) := 1 / (32*(1+A))

theorem linearScale_pos (hA : 0 ≤ A) : 0 < linearScale A := by
  unfold linearScale
  positivity

theorem linearScale_eq (hA : 0 ≤ A) (hN : 0 < N) :
    32 * (linearScale A / N) * ((1+A)*N) = 1 := by
  have ha : 0 < 1+A := by positivity
  unfold linearScale
  field_simp

/-- The number of sampled coordinates can be strictly smaller than the normalization. -/
theorem localized_linear (hN : 0 < N) (hn : n ≤ N) (hG : MeasurableSet G)
    (hp : 3/4 ≤ (law μ n).real G)
    (hm : Measurable g) (hi : Integrable (fun z => g z ^ 2) μ)
    (hz : (∫ z, g z ∂μ) = 0) (ha : (∫ z, g z ^ 2 ∂μ) ≤ A)
    (hb : ∀ x ∈ G, ∑ i, g (x i)^2 ≤ A*N) :
    let f := fun x => exp ((linearScale A / N) * (single g x)^2)
    Integrable (G.indicator f) (law μ n) ∧
    (∫ x, G.indicator f x ∂law μ n) ≤ 2*exp 1 * exp (1/2) := by
  intro f
  have hA := (integral_nonneg (μ := μ) (fun z => sq_nonneg (g z))).trans ha
  let K := (1+A)*N
  let t := linearScale A / N
  have hK : 0 < K := by unfold K; positivity
  have ht : 0 ≤ t := div_nonneg (linearScale_pos hA).le (Nat.cast_nonneg _)
  have he : 32*t*K ≤ 1 := (linearScale_eq hA hN).le
  have hh : A*N ≤ K := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)
  have hcap (x : Fin n → α) (hx : x ∈ G) := (hb x hx).trans hh
  let F := fun z : Copies n α => exp (2*t*difference g z ^ 2)
  have hf : Measurable F :=
    (measurable_const.mul (((single_meas hm).comp measurable_fst).sub
      ((single_meas hm).comp measurable_snd) |>.pow_const 2)).exp
  have hu := exchange_estimate (μ := μ) (hG.prod hG) hf (fun _ => (exp_pos _).le)
    (exp_pos (1/2)).le (fun z hz => linear_swap g z (hcap _ hz.1) (hcap _ hz.2) ht he)
  obtain ⟨hi',hv⟩ := single_variance ((memLp_two_iff_integrable_sq
    hm.aestronglyMeasurable).mpr hi) hz ha n
  have hv' : (∫ y, single g y ^ 2 ∂law μ n) ≤ K := by
    refine hv.trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ N) hA) ?_)
    rw [mul_comm]
    exact hh
  exact local_comparison (f := f) (F := F) (Z := fun z => single g z.2) hG hp
    (measurable_const.mul ((single_meas hm).pow_const 2)).exp (fun _ => (exp_pos _).le)
    (fun _ => (exp_pos _).le) hK (exp_pos 1).le
    (ae_of_all _ fun _ _ => ⟨hi',hv'⟩) (fun _ _ _ _ hy => linear_close ht he hy) hu.1 hu.2

end FengWangKac.Boltzmann.Sums
