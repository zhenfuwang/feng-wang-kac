import FengWangKac.BoltzmannHardRadius

/-! # Joining finite-time growth and late-time relaxation at a square-root logarithmic time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}

def switchScale (s D : ℝ) := kappa s / (2*D)
def sphereDecay (s D δ : ℝ) := min (kappa s/2 * √(log 2)) (δ/2 * switchScale s D)

theorem switchScale_pos (hs : 0 < s) (hs' : 2*s ≤ 1) (hD : 0 < D) :
    0 < switchScale s D := div_pos (kappa_pos hs (by linarith)) (by positivity)

theorem sphereDecay_pos (hs : 0 < s) (hs' : 2*s ≤ 1) (hD : 0 < D) (hδ : 0 < δ) :
    0 < sphereDecay s D δ :=
  lt_min (mul_pos (half_pos (kappa_pos hs (by linarith)))
    (Real.sqrt_pos.mpr (log_pos (by norm_num)))) (mul_pos (half_pos hδ) (switchScale_pos hs hs' hD))

theorem early_decay (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1) (hD : 0 < D)
    (δ : ℝ) (ht : t ≤ switchScale s D * √(log n)) :
    D * (n:ℝ)^(-kappa s) * exp (D*t*√(log n)) ≤ D * exp (-sphereDecay s D δ * √(log n)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk := kappa_pos hs (by linarith)
  have hl := (log_particles_pos hn).le
  have he : D*t*√(log n) ≤ kappa s/2 * log n := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hD.le)
      (sqrt_nonneg _)).trans_eq ?_
    rw [← mul_assoc,mul_assoc,← sq,Real.sq_sqrt hl,switchScale]
    field_simp
  have hm : sphereDecay s D δ * √(log n) ≤ kappa s/2 * log n := by
    have h : sphereDecay s D δ ≤ kappa s/2 * √(log n) :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (log_particles hn))
        (half_pos hk).le)
    refine (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans_eq ?_
    rw [mul_assoc,← sq,Real.sq_sqrt hl]
  rw [Real.rpow_def_of_pos hp,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [he,hm])) hD.le

theorem uniform_switch {H : ℝ → ℝ} (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1)
    (hD : 0 < D) (hM : 1 ≤ M)
    (h₁ : ∀ t, 0 ≤ t → H t ≤ D * (n:ℝ)^(-kappa s) * exp (D*t*√(log n)))
    (h₂ : ∀ r t, 0 ≤ r → r ≤ t → H t ≤ M * H r + M * exp (-(δ/2)*r)) (ht : 0 ≤ t) :
    H t ≤ (M*D+M) * exp (-sphereDecay s D δ * √(log n)) := by
  let τ := switchScale s D * √(log n)
  have hτ : 0 ≤ τ := mul_nonneg (switchScale_pos hs hs' hD).le (sqrt_nonneg _)
  have hm := zero_le_one.trans hM
  rcases le_total t τ with he|he
  · refine ((h₁ t ht).trans (early_decay hn hs hs' hD δ he)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left hD.le hM).trans (le_add_of_nonneg_right hm)) (exp_pos _).le
  have hl : exp (-(δ/2)*τ) ≤ exp (-sphereDecay s D δ * √(log n)) := by
    rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    unfold τ
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _)
  have hh := (h₁ τ hτ).trans (early_decay hn hs hs' hD δ le_rfl)
  rw [add_mul,mul_assoc]
  exact (h₂ τ t hτ he).trans
    (add_le_add (mul_le_mul_of_nonneg_left hh hm) (mul_le_mul_of_nonneg_left hl hm))

end FengWangKac.Boltzmann
