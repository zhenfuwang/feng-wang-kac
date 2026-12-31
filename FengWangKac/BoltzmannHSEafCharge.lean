import FengWangKac.BoltzmannHSEafPolar
import FengWangKac.BoltzmannHSLsPower

/-! # Linear, partial and cubic angular costs -/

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

theorem cubic_kernel (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (ht : θ ∈ Ioc (0:ℝ) (π/2)) (he : 2*π*sin θ*b (cos θ) = β θ) :
    b (cos θ)*θ^3 ≤ D := by
  have hu := hb.upper_pos
  have hp := ht.1
  have h₁ : 4*θ*b (cos θ) ≤ D*θ^(-1-ν₀) := by
    have hs := mul_le_sin hp.le ht.2
    have hx := (div_le_iff₀ pi_pos).mp (by convert hs using 1; ring : 2*θ/π ≤ sin θ)
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (b.nonneg _))
      (he.trans_le (hb.upper θ ht))
  have h₂ : θ^(1-ν₀) ≤ 2 := by
    have hz := Real.rpow_le_rpow hp.le (show θ ≤ 2 by linarith [ht.2,pi_le_four])
      (by linarith : 0 ≤ 1-ν₀)
    exact hz.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-ν₀ ≤ 1 by linarith [hb.exponent.1])).trans_eq (Real.rpow_one _))
  have hi := mul_le_mul_of_nonneg_right h₁ (sq_nonneg θ)
  rw [mul_assoc D,← Real.rpow_natCast,← Real.rpow_add hp] at hi
  push_cast at hi
  rw [show -1-ν₀+2 = 1-ν₀ by ring] at hi
  rw [Real.rpow_two] at hi
  linarith [mul_le_mul_of_nonneg_left h₂ hu.le]

theorem cubic_bend (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (e : Direction) :
    ∀ᵐ σ ∂surface, b (dot e σ)*bend e σ^3 ≤ D := by
  have h := (ae_restrict_iff' measurableSet_Ioc).mp (kernel_density hb)
  filter_upwards [(angle_ac e).ae h] with σ he
  by_cases hz : b (dot e σ) = 0
  · rw [hz,zero_mul]
    exact hb.upper_pos.le
  have ht := bend_mem hb.folded hz
  have hi := cubic_kernel hb hν ht (he ht)
  rw [show cos (bend e σ) = dot e σ from cos_arccos
    (abs_le.mp (abs_dot _ _)).1 (abs_le.mp (abs_dot _ _)).2] at hi
  exact hi

structure Charges (b : Angular) (ν₀ G : ℝ) : Prop where
  folded : b.Folded
  size : 1 ≤ G
  linear : ∀ e, Expected surface (fun σ => b (dot e σ) * bend e σ) G
  minimum : ∀ e, ∀ R > (0:ℝ), Expected surface
    (fun σ => b (dot e σ)*min (bend e σ) R) (G*R^(1-ν₀))
  cubic : ∀ e, ∀ᵐ σ ∂surface, b (dot e σ)*bend e σ^3 ≤ G

theorem charges (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    ∃ G, Charges b ν₀ G := by
  let G := max (max 1 (angleMoment b 1)) (max (Modulus.angularConstant D ν₀) D)
  have hh : angleMoment b 1 ≤ G := (le_max_right _ _).trans (le_max_left _ _)
  have hm : Modulus.angularConstant D ν₀ ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have hd : D ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  have he (e : Direction) : Expected surface (fun σ => b (dot e σ) * bend e σ) G := by
    have hi : Expected surface (fun σ => powerWeight b 1 (dot e σ)) G :=
      ⟨hb.power_integrable hν e,(angleMoment_eq b 1 e).trans_le hh⟩
    simpa only [powerWeight,Real.rpow_one,bend] using hi
  refine ⟨G,hb.folded,(le_max_left _ _).trans (le_max_left _ _),he,fun e R hR => ?_,
    fun e => (cubic_bend hb hν e).mono fun _ hx => hx.trans hd⟩
  have ht : Measurable (fun s : ℝ => min s R) := by fun_prop
  have hi := (he e).mono ((b.measurable.comp (measurable_dot e)).mul (ht.comp (bend_meas e)))
    (fun σ => mul_nonneg (b.nonneg _) (le_min (bend_nn _ _) hR.le))
    (fun σ => mul_le_mul_of_nonneg_left (min_le_left _ _) (b.nonneg _))
  refine ⟨hi.integrable,?_⟩
  rw [bend_integral b e ht]
  exact (Modulus.power hb hν hR).trans (mul_le_mul_of_nonneg_right hm (by positivity))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
