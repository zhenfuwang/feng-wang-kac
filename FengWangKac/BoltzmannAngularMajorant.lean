import FengWangKac.BoltzmannAverage

/-! # A common second-moment majorant for all cutoff angular integrals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

variable {b : Angular} {γ ε C : ℝ} {G : Configuration n → ℝ}

variable {W : Rate}

def kinetic (γ r : ℝ) := r ^ γ * (r + r^2)

theorem kinetic_nonneg (γ : ℝ) (hr : 0 ≤ r) : 0 ≤ kinetic γ r :=
  mul_nonneg (rpow_nonneg hr _) (by positivity)

def angularBound (b : Angular) (γ C : ℝ) (p : Pair) (σ : Direction) :=
  C * kinetic γ (speed p) * secondWeight b (dot (incoming p) σ)

theorem angularBound_integrable (b : Angular) (γ C : ℝ) (p : Pair) :
    Integrable (angularBound b γ C p) surface :=
  (b.second_integrable (incoming p)).const_mul _

theorem angularBound_integral (b : Angular) (γ C : ℝ) (p : Pair) :
    (∫ σ, angularBound b γ C p σ ∂surface) = C * kinetic γ (speed p) * b.betaTwo := by
  unfold angularBound
  rw [integral_const_mul,b.second_integral]

theorem full_dom (b : Angular) (γ : ℝ) (p : Pair) (σ : Direction) :
    full b γ (p,σ) ≤ speed p ^ γ * b (dot (incoming p) σ) := by
  by_cases h : speed p = 0
  · simp only [full,isotropic,h,if_true]
    exact mul_nonneg (rpow_nonneg le_rfl _) (b.nonneg _)
  exact (full_eq h b γ σ).le

theorem angular_dom (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (hg : TestBound G C) (h : i ≠ j) (V : Configuration n) (σ : Direction) :
    ‖W (extract i j V,σ) * paired i j G V σ‖ ≤ angularBound b γ C (extract i j V) σ := by
  let p := extract i j V
  let c := dot (incoming p) σ
  have hr := speed_nonneg p
  have hu := hg.nonneg
  rw [norm_mul,Real.norm_of_nonneg (W.nonneg _),Real.norm_eq_abs]
  refine (mul_le_mul ((hw _).trans (full_dom b γ p σ)) (paired_bound hg h V σ)
    (abs_nonneg _) (mul_nonneg (rpow_nonneg hr _) (b.nonneg _))).trans ?_
  change speed p ^ γ * b c * (C * (speed p + speed p ^ 2) * (1 - c)) ≤
    C * kinetic γ (speed p) * ((1-c^2)*b c)
  by_cases hz : b c = 0
  · simp only [hz,mul_zero,zero_mul,le_refl]
  have hc : 1-c ≤ 1-c^2 := gap_le_second (hb c hz).1
  have hn := b.nonneg c
  unfold kinetic
  calc
    _ ≤ speed p ^ γ * b c * (C * (speed p + speed p ^ 2) * (1 - c^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = _ := by ring

theorem average_bound (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (hg : TestBound G C) (h : i ≠ j) (V : Configuration n) :
    ‖average W i j G V‖ ≤ 1/2 * (C * kinetic γ (speed (extract i j V)) * b.betaTwo) := by
  rw [average,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    ← angularBound_integral]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact norm_integral_le_of_norm_le (angularBound_integrable b γ C _)
    (ae_of_all _ (angular_dom hb hw hg h V))

end FengWangKac.Boltzmann
