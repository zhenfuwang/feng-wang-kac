import FengWangKac.BoltzmannCapMassData

/-! # Outer potential and position control in relative coordinates -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

def total (P j κ : ℝ) := P + invCost 128 j κ

theorem total_pos (hP : 0 < P) (hj : κ < j) : 0 < total P j κ :=
  add_pos_of_pos_of_nonneg hP (invCost_nn (by norm_num) hj)

theorem Scales.ball (h : Scales f a κ j ρ) (hf : Density f)
    (ha : 0 < a) (hρ : 0 < ρ) (x : Velocity) (hs : s ∈ Icc (a*ρ) a) :
    (∫ v in closedBall x s, f v) ≤ (128*a^(κ-j))*s^j := by
  have hp := (mul_pos ha hρ).trans_le hs.1
  have hw : s/a ∈ Icc ρ 1 :=
    ⟨(le_div_iff₀ ha).mpr ((mul_comm _ _).trans_le hs.1),(div_le_one ha).mpr hs.2⟩
  have hh := h _ hw
  rw [Scale,mul_div_cancel₀ _ ha.ne'] at hh
  refine (peak_ball hf hp x).trans ((mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 128)).trans_eq ?_)
  rw [Real.div_rpow hp.le ha.le,Real.rpow_sub ha]
  ring

theorem Scales.potential (h : Scales f a κ j ρ) (hf : Density f)
    (hc : Control f κ a P ε n) (hκ : 0 < κ) (hj : κ < j)
    (ha : 0 < a) (hρ : ρ ∈ Ioc (0:ℝ) 1) (hR : a*ρ ≤ R) (x : Velocity) :
    Expected volume (outer f x κ R) (total P j κ) := by
  refine (extend_potential hf hκ hj (show 0 ≤ 128*a^(κ-j) by positivity)
    (mul_pos ha hρ.1) (mul_le_of_le_one_right ha.le hρ.2) hR
    (fun _ hs => h.ball hf ha hρ.1 x hs) (hc.potential x)).trans ?_
  have he : a^(κ-j)*a^(j-κ) = 1 := by
    rw [← Real.rpow_add ha,show κ-j+(j-κ) = 0 by ring,Real.rpow_zero]
  unfold total invCost
  exact le_of_eq (by
    rw [show (128*a^(κ-j))*(1/2:ℝ)^(-κ)/(1-(1/2:ℝ)^(j-κ))*a^(j-κ) =
      128*(1/2:ℝ)^(-κ)/(1-(1/2:ℝ)^(j-κ))*(a^(κ-j)*a^(j-κ)) by ring,he,mul_one])

theorem Control.location (hc : Control f κ a P ε n) (hf : Density f)
    (ha : 0 < a) (hρ : ρ ∈ Ioc (0:ℝ) 1) (hε : ε ≤ 1)
    (hn : 0 < n) (hn' : j ≤ η*n) (he : a^κ*ρ^j ≤ sample (cap (a*ρ)) f x) :
    1+‖x‖ ≤ ρ^(-η) := by
  have h := hc.center hf ha hρ hε he
  refine le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg hρ.1.le _) ?_
  rw [← Real.rpow_mul_natCast hρ.1.le,neg_mul,Real.rpow_neg hρ.1.le,← one_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hρ.1 _)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2 hn')
    (by positivity)).trans h

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
