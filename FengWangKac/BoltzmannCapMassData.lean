import FengWangKac.BoltzmannCapMassWindow

/-! # Data at a single outer radius for the forward iteration -/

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

/-- The smallness threshold is dimensionless. The outer potential is
allowed to be large and the exponent controlling the center can be chosen
once the kinetic and angular exponents are fixed. -/
structure Control (f : Velocity → ℝ) (κ a P ε : ℝ) (n : ℕ) : Prop where
  potential : ∀ x, Expected volume (outer f x κ a) P
  mass : ∀ x, (1+‖x‖)^n * sample (cap a) f x ≤ ε*a^κ

/-- A short interval at a single radius, with no smaller-scale assumptions. -/
def Window (u : ℝ → Velocity → ℝ) (T κ ν₀ a P δ ε : ℝ) (n : ℕ) :=
  ∀ t ∈ Icc (T-δ*a^ν₀) T, Control (u t) κ a P ε n

def Scale (f : Velocity → ℝ) (a κ j ρ : ℝ) :=
  peak f (a*ρ) ≤ a^κ * ρ^j

def Scales (f : Velocity → ℝ) (a κ j ρ : ℝ) :=
  ∀ z ∈ Icc ρ 1, Scale f a κ j z

theorem sample_mono (hf : Density f) (hr : 0 < r) (hs : r ≤ s) (x : Velocity) :
    sample (cap r) f x ≤ sample (cap s) f x :=
  integral_mono ((probe_cap hr).int hf _) ((probe_cap (hr.trans_le hs)).int hf _)
    (fun v => mul_le_mul_of_nonneg_right (cap_mono hr hs _) (hf.nonneg v))

theorem peak_mono (hf : Density f) (hr : 0 < r) (hs : r ≤ s) :
    peak f r ≤ peak f s :=
  peak_le fun x => (sample_mono hf hr hs x).trans (sample_peak hf (hr.trans_le hs) x)

theorem Control.base (hc : Control f κ a P ε n) (hf : Density f)
    (ha : 0 < a) (hr : ρ ∈ Ioc (0:ℝ) 1) (hε : ε ≤ ρ^j) :
    Scale f a κ j ρ := by
  refine peak_le fun x => ?_
  have he := mul_le_mul_of_nonneg_left (sample_mono hf (mul_pos ha hr.1)
    (mul_le_of_le_one_right ha.le hr.2) x) (show 0 ≤ (1+‖x‖)^n by positivity)
  exact (le_mul_of_one_le_left (cap_nonneg hf _ _)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))).trans
    (he.trans ((hc.mass x).trans ((mul_le_mul_of_nonneg_right hε (by positivity)).trans_eq
      (mul_comm _ _))))

theorem Control.center (hc : Control f κ a P ε n) (hf : Density f)
    (ha : 0 < a) (hr : ρ ∈ Ioc (0:ℝ) 1) (hε : ε ≤ 1)
    (he : a^κ * ρ^j ≤ sample (cap (a*ρ)) f x) :
    (1+‖x‖)^n * ρ^j ≤ 1 := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ha κ)
  rw [mul_one,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (he.trans (sample_mono hf (mul_pos ha hr.1)
    (mul_le_of_le_one_right ha.le hr.2) x)) (by positivity)).trans ?_
  exact (hc.mass x).trans (mul_le_of_le_one_left (by positivity) hε)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
