import FengWangKac.BoltzmannFocusDilation

/-! # Charging a large localized maximum to the change of an inverse moment -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

open LocalMass.Interior

theorem increase (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (hs : r ≤ s)
    (h : Budget f r κ B) : Budget f s κ B := by
  intro y
  refine (integral_mono (cut_int hf hk (hr.trans_le hs) y) (cut_int hf hk hr y) ?_).trans (h y)
  intro v
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (hr.trans_le (le_max_left _ _)) (max_le_max hs le_rfl) (by linarith : -κ ≤ 0))
      (hf.nonneg v)

theorem softened_bound (hf : Density f) (hk : 0 < κ) (hr : 0 < r)
    (h : Budget f r κ B) (y : Velocity) : softened f r κ y ≤ B :=
  (integral_mono (soft_int hf hr hk y) (cut_int hf hk hr y) (soft_le hf hr hk y)).trans (h y)

theorem softened_anti (hf : Density f) (hk : 0 < κ) (hr : 0 < r)
    (hs : r ≤ s) (y : Velocity) : softened f s κ y ≤ softened f r κ y := by
  refine integral_mono (soft_int hf (hr.trans_le hs) hk y) (soft_int hf hr hk y) ?_
  intro v
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (square_pos hr _) (add_le_add (pow_le_pow_left₀ hr.le hs 2) le_rfl)
      (by linarith : -(κ/2) ≤ 0)) (hf.nonneg v)

theorem compare_max (hf : Density f) (hr : 0 < r) (hQ : 1 ≤ Q)
    (hn : 1 ≤ n) (y : Velocity) :
    maximum n (Q*r) r y f ≤ (Q^2)^n * shadow n r y f := by
  have hq := zero_lt_one.trans_le hQ
  obtain ⟨x,hx⟩ := peak_exists hf (mul_pos hq hr) hr hn y
  have h : shade n (Q*r) y x ≤ (Q^2)^n * shade n r y x := by
    rw [shade,shade,← mul_pow]
    refine pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (square_pos (mul_pos hq hr) _).le) ?_ n
    rw [← mul_div_assoc,← mul_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (square_pos hr _)
      (add_le_add (pow_le_pow_left₀ hr.le (le_mul_of_one_le_left hr.le hQ) 2) le_rfl)
  rw [hx.eq,focused]
  refine (mul_le_mul_of_nonneg_right h (CapMass.cap_nonneg hf _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (focus_bound hf hr hn x y) (by positivity)

def price (n : ℕ) (Q : ℝ) := (Q^2)^n * 48^n * 2

theorem pay (hf : Density f) (hr : 0 < r) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (hR : 2 ≤ R) (hQ : 1 ≤ Q) (hn : 3 ≤ n)
    (hz : ε*(4*r)^κ < maximum n (Q*(4*r)) (4*r) y f) :
    ε*4^κ < price n Q * (softened f r κ y - softened f (R*r) κ y) := by
  have hq := zero_lt_one.trans_le hQ
  have hw := hz.trans_le (compare_max hf (by positivity) hQ (by omega) y)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,← mul_assoc,
    ← lt_div_iff₀ (Real.rpow_pos_of_pos hr κ),mul_div_assoc,div_eq_mul_inv,
    ← Real.rpow_neg hr.le,mul_comm (shadow _ _ _ _)] at hw
  have hh := hw.trans_le (mul_le_mul_of_nonneg_left
    (scale_charge hf hr hk hu hn y) (by positivity))
  have h := softened_anti hf (by linarith : 0 < κ) (by positivity : 0 < 2*r)
    (mul_le_mul_of_nonneg_right hR hr.le) y
  rw [price,mul_assoc _ _ (softened _ _ _ _ - _),mul_assoc]
  exact hh.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by norm_num)) (by positivity))
      (by positivity))

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
