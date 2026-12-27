import FengWangKac.BoltzmannScaledVariance

/-! # Exponential comparison with a penalty for the random row sum -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def discounted (N : ℕ) (μ : Measure α) (H : α × α → ℝ) (A : ℝ) (x : Fin n → α) :=
  exp (pairScale A * |stat N H x| -
    2*pairScale A*√(varianceScale N A (rowEnergy μ H x)))

theorem Centered.discounted_meas (hc : Centered μ H) :
    Measurable (discounted (n := n) N μ H A) := by
  have hm := hc.rowEnergy_meas (n := n)
  have hv := hc.stat_meas (n := n) (N := N)
  unfold discounted varianceScale
  fun_prop

theorem Centered.discounted_bound (hc : Centered μ H) (hN : 2 ≤ N) (hn : n ≤ N)
    (hG : MeasurableSet G) (hp : 3/4 ≤ (law μ n).real G)
    (hi : MemLp H 2 (μ.prod μ)) (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ A)
    (hb : ∀ x ∈ G, ∑ i, rowSquare μ H (x i) ≤ A*N)
    (hpool : ∀ x ∈ G, ∀ y ∈ G, pool H (x,y) ≤ A*N^2) :
    Integrable (G.indicator (discounted N μ H A)) (law μ n) ∧
    (∫ x, G.indicator (discounted N μ H A) x ∂law μ n) ≤ 2*1*(2*exp (1/2)) := by
  have hA := (integral_nonneg (μ := μ.prod μ) (fun z => sq_nonneg (H z))).trans ha
  let F := fun z : Copies n α => exp (pairScale A * |doubleStat N H z|)
  have hu := exchange_estimate (μ := μ) (F := F) (hG.prod hG)
    (by have := hc.doubleStat_meas (N := N) (n := n); unfold F; fun_prop) (fun _ => (exp_pos _).le)
    (show 0 ≤ 2 * exp (1/2) by positivity)
    (fun z hz => pool_swap z hN hA (hpool _ hz.1 _ hz.2) (pairScale_small hA))
  exact local_comparison (f := discounted N μ H A) (F := F) (Z := normalizedError N μ H A)
    hG hp hc.discounted_meas (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
    zero_lt_one zero_le_one (hc.scaled_variance hN hn hi ha hb)
    (fun x _ _ _ h => scaled_close (varianceScale_pos hA (rowEnergy_nonneg μ H x) N)
      (pairScale_pos hA).le h) hu.1 hu.2

theorem recover_discount (N : ℕ) (hA : 0 ≤ A) (hV : 0 ≤ B) (s : ℝ) :
    exp (pairScale A / 2 * |s|) ≤
      exp (pairScale A * |s| - 2*pairScale A*√(varianceScale N A B)) +
      exp 1 * exp (linearScale A / N * B) := by
  rw [← exp_add]
  rcases le_total (pairScale A / 2 * |s|) (2*pairScale A*√(varianceScale N A B)) with h|h
  · exact le_add_of_nonneg_of_le (exp_pos _).le
      (exp_le_exp.mpr (h.trans (varianceScale_cost N hA hV)))
  exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith only [h])) (exp_pos _).le

end FengWangKac.Boltzmann.Sums
