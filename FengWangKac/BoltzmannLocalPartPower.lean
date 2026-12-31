import FengWangKac.BoltzmannLocalPartPatch

/-! # A locally square-integrable power singularity at zero relative speed -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

def radialMass (α : ℝ) := ∫ z, localPower (-2*α) z

/-- The scale R may depend on time. No uniform-in-time bound on the
density is imposed in the time-integrated criterion. -/
structure Control (W : Rate) (g : Velocity → ℝ) (r α M K L R : ℝ) : Prop where
  positive : 0 < R
  unit : r < 1
  cap : ∀ v, g v ≤ M
  power : ∀ p, speed p ≤ r → |Boltzmann.excess W g p| ≤ K * speed p ^ (-α)
  quadratic : ∀ δ, 0 < δ → δ ≤ r → ∀ p, speed p ≤ δ →
    Dissipative.coefficient W (slow g δ) g p ≤ L
  linear : R⁻¹*K ∈ Set.Icc (0:ℝ) (1/4)
  correction : R⁻¹*L ∈ Set.Icc (0:ℝ) (1/(4*volumePrice M))
  square : (R⁻¹*K)^2 * M * radialMass α ≤ 1/(16*volumePrice M)

theorem Control.power_le (he : Control W g r α M K L R) (p : Pair) (hp : speed p ≤ r) :
    |raw W g r R p| ≤ R⁻¹*K * speed p ^ (-α) := by
  rw [raw,near,if_pos hp,abs_mul,abs_of_pos (inv_pos.mpr he.positive),mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.power p hp) (inv_pos.mpr he.positive).le

theorem Control.square_le (he : Control W g r α M K L R) (p : Pair) :
    raw W g r R p ^ 2 ≤ (R⁻¹*K)^2 * localPower (-2*α) (p.1-p.2) := by
  rcases le_or_gt (speed p) r with hp|hp
  · have hs := hp.trans_lt he.unit
    have ha := pow_le_pow_left₀ (abs_nonneg _) (he.power_le p hp) 2
    rw [sq_abs,mul_pow,← Real.rpow_mul_natCast (speed_nonneg p)] at ha
    have hx : ‖p.1 - p.2‖ ∈ Iio (1:ℝ) := hs
    rw [localPower,indicator_of_mem hx]
    rw [show -α * ((2:ℕ):ℝ) = -2*α by push_cast;ring] at ha
    exact ha
  rw [raw,near,if_neg hp.not_ge,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (sq_nonneg _) (localPower_nonneg _ _)

theorem Control.second (he : Control W g r α M K L R) (hg : PositiveDensity g)
    (hm : Measurable g) (hα : 1 ≤ α) (hu : α < 3/2) (v : Velocity) :
    Expected (hg.law : Measure Velocity) (fun w => raw W g r R (v,w) ^ 2)
      (1/(16*volumePrice M)) := by
  have ha : VerySoft (-2*α) := ⟨by linarith,by linarith⟩
  have hi := (integrable_comp_sub_left _ v).mpr ha.localPower_integrable
  have hx : Measurable (fun w => raw W g r R (v,w)) :=
    measurable_const.mul ((measurable_excess hg hm _).comp (measurable_const.prodMk measurable_id))
  refine expected_density hg (hx.pow_const _) (fun _ => sq_nonneg _)
    ⟨hi.const_mul ((R⁻¹*K)^2*M),?_⟩ ?_
  · rw [integral_const_mul,integral_sub_left_eq_self]
    exact he.square
  intro w
  refine (mul_le_mul (he.square_le (v,w)) (he.cap w) (hg.pos w).le
    (mul_nonneg (sq_nonneg _) (localPower_nonneg _ _))).trans_eq ?_
  exact mul_right_comm _ _ _

theorem Control.level (he : Control W g r α M K L R) (hn : 0 < n)
    (hα : 0 ≤ α) (p : Pair) (hp : radius n < speed p) :
    |raw W g r R p| ≤ √(Growing.level (saving α) n)/4 := by
  rcases le_or_gt (speed p) r with hy|hy
  · rw [sqrt_level]
    have hpow := Real.rpow_le_rpow_of_nonpos (radius_pos hn) hp.le (neg_nonpos.mpr hα)
    refine (he.power_le p hy).trans ?_
    have h := mul_le_mul he.linear.2 hpow (Real.rpow_nonneg (speed_nonneg p) _) (by norm_num)
    exact h.trans_eq (by ring)
  rw [raw,near,if_neg hy.not_ge,mul_zero,abs_zero]
  positivity

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
