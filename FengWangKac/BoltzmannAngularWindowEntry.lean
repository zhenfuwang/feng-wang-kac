import FengWangKac.BoltzmannFarDecayPowers
import FengWangKac.BoltzmannCapMassInterval
import FengWangKac.BoltzmannWindowMassRemote

/-! # Moment bounds at the entry radius of each velocity neighborhood -/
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
namespace AngularWindow
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}
variable {w₀ : Tuning κ ν₀} {D₁ η₁ ℓ₁ σ₃ ρ₄ ρ₅ : ℝ}

theorem reserve (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ c₀ > (0:ℝ), ∀ t ≥ (0:ℝ), Reservoir (u t) c₀ := by
  obtain ⟨c₀,hc,hh⟩ := CapMass.positive_ball hl hb
  refine ⟨c₀,hc,?_⟩
  intro t ht x
  have he : good (u t) c₀ x =ᵐ[volume] background x := by
    filter_upwards [hh t ht] with w hw
    apply propext
    exact ⟨fun h => h.1,fun h => ⟨h,hw (background_geometry h).1⟩⟩
  rw [measureReal_def,measure_congr he,← measureReal_def,background,
    volume_velocity_ball _ (by norm_num)]
  exact half_le_self (by positivity)

theorem entry (hl : S.Limit φ u) (hk : 0 < κ) (ha : a ∈ Ioc (0:ℝ) 1)
    (p₁ s : ℝ) :
    ∀ᶠ Y in atTop, ∀ z : Velocity, Y ≤ 6 * bracket z → ∀ t ≥ (0:ℝ),
      ∀ r ∈ Ioc (0:ℝ) a, a ≤ Y^p₁*r →
        sample (CapMass.cap r) (u t) z ≤ Y^(-s)*r^κ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (s+p₁*κ))
  have hn₁ := (le_max_left _ _).trans_lt hn
  have hn' : 1 < n := by exact_mod_cast hn₁
  obtain ⟨M,hM,hm⟩ := hl.moment n (by omega)
  have ha' := ha.1
  have he : 0 < (n:ℝ) - s - p₁*κ := by linarith only [(le_max_right _ _).trans_lt hn]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (6^n*(2^n*M)/a^κ))] with Y hy hp
  intro z hz t ht r hr hr'
  have hd := hl.density _ ht
  have hv := bracket_pos z
  have hy' := zero_lt_one.trans_le hy
  have hr₀ := hr.1
  have hh := WindowMass.moment_ball hd ⟨hr₀,hr.2.trans ha.2⟩ (hm t ht) z
  have hh' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy'.le hz n)
    (show 0 ≤ ∫ y in closedBall z r, u t y from integral_nonneg hd.nonneg))
  rw [mul_pow,mul_assoc,← Real.rpow_natCast] at hh'
  refine (CapMass.sample_ball hd hr₀ z).trans (le_of_mul_le_mul_left
    (hh'.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)) (by positivity))
  refine ((div_le_iff₀ (by positivity : 0 < a^κ)).mp hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha'.le hr' hk.le)
    (by positivity : 0 ≤ Y^((n:ℝ)-s-p₁*κ))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hr₀.le,← Real.rpow_mul hy'.le,← mul_assoc,
    ← Real.rpow_add hy',sub_add_cancel,← mul_assoc,← Real.rpow_add hy',sub_eq_add_neg]

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
