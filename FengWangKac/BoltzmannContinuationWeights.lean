import FengWangKac.BoltzmannContinuationMoments

/-! # Interpolation of the cubic density integral with polynomial moments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

theorem blend (hx : 0 ≤ X) (hy : 0 ≤ Y) (hs : s ∈ Icc (0:ℝ) 1) :
    X^s * Y^(1-s) ≤ X+Y := by
  have he := Real.geom_mean_le_arith_mean2_weighted hs.1 (sub_nonneg.mpr hs.2)
    hx hy (by ring)
  exact he.trans (add_le_add (mul_le_of_le_one_left hx hs.2)
    (mul_le_of_le_one_left hy (sub_le_self _ hs.1)))

theorem choose_order (hk : 0 < κ) (χ : ℝ) : ∃ n : ℕ, χ ≤ ((2*(n+1):ℕ):ℝ) * κ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (χ / κ)
  refine ⟨n,?_⟩
  push_cast
  linarith only [(div_lt_iff₀ hk).mp hn,mul_nonneg (Nat.cast_nonneg n) hk.le,hk]

def weighted (χ ρ : ℝ) (f : Velocity → ℝ) (v : Velocity) := bracket v ^ χ * f v ^ ρ

theorem interpolation (hf : PositiveDensity f) (hρ : ρ ∈ Ico (1:ℝ) 3)
    (hk : χ ≤ (k:ℝ)*((3-ρ)/2)) (v : Velocity) :
    weighted χ ρ f v ≤ Relaxation.weight k f v + f v^3 := by
  let s := (3-ρ)/2
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨by unfold s; linarith [hρ.2],by unfold s; linarith [hρ.1]⟩
  have hp := hf.pos v
  have hh := blend (weight_nonneg hf k v) (pow_nonneg hp.le 3) hs
  have hv := bracket_pos v
  rw [Relaxation.weight,Real.mul_rpow (pow_nonneg hv.le _) hp.le,
    ← Real.rpow_natCast,← Real.rpow_mul hv.le,mul_assoc,
    ← Real.rpow_natCast (f v) 3,← Real.rpow_mul hp.le,← Real.rpow_add hp,
    show s+(↑(3:ℕ):ℝ)*(1-s) = ρ by unfold s; push_cast; ring] at hh
  rw [Real.rpow_natCast,Real.rpow_natCast] at hh
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hk)
    (Real.rpow_nonneg hp.le ρ)).trans hh

theorem weighted_mean (hf : LogSlice f c C a A L) (hρ : ρ ∈ Ico (1:ℝ) 3)
    (hK : Expected volume (Relaxation.weight k f) K)
    (hB : Expected volume (fun v => f v^3) B) (hk : χ ≤ (k:ℝ)*((3-ρ)/2)) :
    Expected volume (weighted χ ρ f) (K+B) := by
  refine (hK.add hB).mono ?_ (fun v => mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _)
    (Real.rpow_nonneg (hf.density.pos v).le _)) (interpolation hf.density hρ hk)
  have hm := hf.continuous.measurable
  unfold weighted bracket
  fun_prop

end Continuation

end FengWangKac.Boltzmann
