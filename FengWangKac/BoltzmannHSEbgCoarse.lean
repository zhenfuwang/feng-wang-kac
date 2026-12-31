import FengWangKac.BoltzmannHSEbgMargin

/-! # Passing from a tapered family to ordinary ball growth -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

def watch (X δ r : ℝ) (f : Velocity → ℝ) := height (rim X δ r) (smooth r) f

def Coarse (f : Velocity → ℝ) (X δ α M r : ℝ) : Prop :=
  ∀ s > (0:ℝ), 2*r ≤ s → watch X δ s f ≤ M*s^α

theorem watch_untaper (hf : Density f) (hX : 1 ≤ X) (hs : 0 < s)
    (x : Velocity) (δ : ℝ) :
    gate (rim X δ (2*s)) x * (∫ v in closedBall x s, f v) ≤ 2*watch X δ (2*s) f := by
  have hp : 0 < 2*s := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (smooth_below hf hs x) (gate_nn _ _)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (at_height hf (smooth_probe hp) (rim_high hp hX δ) x) (by norm_num)

theorem Coarse.growth (h : Coarse f X δ α M r) (hf : Density f)
    (hX : 1 ≤ X) (hr : 0 < r) (hδ : 0 < δ) (hα : 0 < α-δ*3)
    (hM : 1 ≤ M) (hx : ‖x‖ ≤ rim X δ r) :
    BallGrowth f x r (coefficient M α δ) (α-δ*3) := by
  intro s hs he
  rcases le_total 1 s with hu|hu
  · exact ((setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq
      hf.mass).trans (one_le_mul_of_one_le_of_one_le
        (coefficient_one hM (by linarith) hδ) (Real.one_le_rpow hu hα.le))
  have h₀ := mul_le_mul_of_nonneg_right (margin_gate hr he hu hδ hx)
    (show 0 ≤ ∫ v in closedBall x s, f v from integral_nonneg hf.nonneg)
  have hh := (h₀.trans (watch_untaper hf hX hs x δ)).trans
    (mul_le_mul_of_nonneg_left (h _ (by positivity : 0 < 2*s) (by linarith)) (by norm_num))
  have hp := margin_pos hδ
  rw [Real.mul_rpow (by norm_num) hs.le] at hh
  refine le_trans ((le_div_iff₀' (by positivity)).mpr hh) ?_
  rw [coefficient,Real.rpow_sub hs]
  exact le_of_eq (by ring)

theorem Coarse.cone_bound (h : Coarse f X δ α M r) (hf : Density f)
    (hX : 1 ≤ X) (hr : 0 < r) (hδ : 0 < δ)
    (hs : r ≤ s) (x : Velocity) :
    tapered (rim X δ r) (cone s) f x ≤ 2*(M*(2*s)^α) := by
  have hp := hr.trans_le hs
  exact (cone_smoothed hf hp (rim_high hr hX δ)
    (rim_mono hr (by linarith : r ≤ 2*s) hδ X) x).trans
      (mul_le_mul_of_nonneg_left (h _ (by positivity : 0 < 2*s) (by linarith)) (by norm_num))

theorem Coarse.cap (h : Coarse f X δ α M r) (hf : Density f)
    (hX : 1 ≤ X) (hr : 0 < r) (hu : r ≤ 1) (hδ : 0 < δ) (hα : α ∈ Ioc (0:ℝ) 3)
    (hB : 1 ≤ B) (hm : B ≤ M) :
    Cap f (rim X δ r) r B (2*(M*(2*r)^α)) := by
  have hM := hB.trans hm
  exact ⟨hr,by positivity,h.cone_bound hf hX hr hδ le_rfl,
    (reserve_power' hB hr hu hα hm (by linarith : r ≤ 2*r)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
