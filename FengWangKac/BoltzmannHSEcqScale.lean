import FengWangKac.BoltzmannHSEcqKernel

/-! # Charging a localized cap to a single dyadic change of potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
open Interior
def soft (f : Velocity → ℝ) (y : Velocity) (κ r : ℝ) (v : Velocity) := f v * smooth κ r (v-y)
def softened (f : Velocity → ℝ) (r κ : ℝ) (y : Velocity) :=
  ∫ v, soft f y κ r v

theorem soft_nn (hf : Density f) (hr : 0 < r) (κ : ℝ) (y v : Velocity) :
    0 ≤ soft f y κ r v :=
  mul_nonneg (hf.nonneg _) (smooth_nonneg hr _ _)

theorem soft_le (hf : Density f) (hr : 0 < r) (hk : 0 < κ) (y v : Velocity) :
    soft f y κ r v ≤ Interior.cut f y κ r v :=
  mul_le_mul_of_nonneg_left (smooth_le hr hk _) (hf.nonneg _)

theorem soft_int (hf : Density f) (hr : 0 < r) (hk : 0 < κ) (y : Velocity) :
    Integrable (soft f y κ r) := by
  have hm : Measurable (soft f y κ r) := by
    have hh := hf.measurable
    unfold soft smooth square
    fun_prop
  exact (cut_int hf hk hr y).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun v => (Real.norm_of_nonneg (soft_nn hf hr κ y v)).trans_le
      (soft_le hf hr hk y v))

theorem shifted (hr : 0 < r) (hv : ‖v-x‖ ≤ 4*r) (n : ℕ) (y : Velocity) :
    shade n (4*r) y x ≤ 48^n * (r^2 / square r (v-y))^n := by
  rw [shade,← mul_pow]
  apply pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (square_pos (by positivity) _).le)
  rw [← mul_div_assoc,div_le_div_iff₀ (square_pos (by positivity) _) (square_pos hr _)]
  have hh := (norm_sub_le_norm_sub_add_norm_sub v x y).trans
    (add_le_add_right hv ‖x-y‖)
  have hi : square r (v-y) ≤ 3 * square (4*r) (x-y) := by
    unfold square
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg (4*r-‖x-y‖)]
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg r)]

theorem charge (hr : 0 < r) (hk : 2 ≤ κ) (hu : κ ≤ 3) (hn : 3 ≤ n) (x y v : Velocity) :
    r^(-κ) * (shade n (4*r) y x * CapMass.cap (4*r) (v-x)) ≤
      48^n * (2 * (smooth κ r (v-y) - smooth κ (2*r) (v-y))) := by
  have h := kernel_step hr hk hu hn (v-y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ (48:ℝ)^n by positivity))
  rw [mul_left_comm ((48:ℝ)^n)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (4*r) ‖v-x‖ with hv|hv
  · rw [CapMass.cap_zero (by positivity) hv,mul_zero]
    have hh := square_pos hr (v-y)
    positivity
  exact (mul_le_of_le_one_right (shade_pos (by positivity) n x y).le
    (cap_mem _ _).2).trans (shifted hr hv n y)

theorem scale_charge (hf : Density f) (hr : 0 < r) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (hn : 3 ≤ n) (y : Velocity) :
    r^(-κ) * shadow n (4*r) y f ≤
      48^n * (2 * (softened f r κ y - softened f (2*r) κ y)) := by
  have hk' : 0 < κ := by linarith
  have hr' : 0 < 4*r := by positivity
  obtain ⟨x,hx⟩ := attained hf hr' (show 1 ≤ n by omega) y
  have hi := soft_int hf hr hk' y
  have hj := soft_int hf (show 0 < 2*r by positivity) hk' y
  rw [hx.eq,focus,sample,softened,softened,← integral_sub hi hj]
  simp only [← integral_const_mul]
  refine integral_mono ((((probe_cap hr').int hf x).const_mul _).const_mul _)
    (((hi.sub hj).const_mul _).const_mul _) ?_
  intro v
  dsimp only
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (charge hr hk hu hn x y v)
    (hf.nonneg v)).trans_eq ?_)
  · ring
  · unfold soft
    ring

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
