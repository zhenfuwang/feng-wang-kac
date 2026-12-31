import FengWangKac.BoltzmannHSEagCost

/-! # Absolute angular estimate for a translated probe -/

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

def gain (ψ : Velocity → ℝ) (x : Velocity) (p : Pair) (σ : Direction) :=
  ψ ((outgoing p σ).1-x)

def move (ψ : Velocity → ℝ) (x : Velocity) (p : Pair) (σ : Direction) :=
  gain ψ x p σ - ψ (p.1-x)

def swing (γ : ℝ) (ψ : Velocity → ℝ) (x : Velocity) (p : Pair) (σ : Direction) :=
  speed p^γ * move ψ x p σ

def action (b : Angular) (γ : ℝ) (ψ : Velocity → ℝ) (x : Velocity) (p : Pair)
    (σ : Direction) := b (dot (incoming p) σ)*swing γ ψ x p σ

def effect (b : Angular) (γ : ℝ) (ψ : Velocity → ℝ) (x : Velocity) (p : Pair) :=
  ∫ σ, action b γ ψ x p σ ∂surface

theorem gain_meas (hp : Probe r ψ) (x : Velocity) : Measurable (Function.uncurry (gain ψ x)) := by
  have ha : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  exact hp.cont.measurable.comp (ha.fst.sub measurable_const)

theorem move_meas (hp : Probe r ψ) (x : Velocity) : Measurable (Function.uncurry (move ψ x)) :=
  (gain_meas hp x).sub (hp.cont.measurable.comp (measurable_fst.fst.sub measurable_const))

theorem swing_meas (γ : ℝ) (hp : Probe r ψ) (x : Velocity) :
    Measurable (Function.uncurry (swing γ ψ x)) :=
  ((continuous_speed.measurable.comp measurable_fst).pow_const γ).mul (move_meas hp x)

theorem action_meas (b : Angular) (γ : ℝ) (hp : Probe r ψ) (x : Velocity) :
    Measurable (Function.uncurry (action b γ ψ x)) :=
  (b.measurable.comp measurable_cosine).mul (swing_meas γ hp x)

theorem effect_meas (b : Angular) (γ : ℝ) (hp : Probe r ψ) (x : Velocity) :
    Measurable (effect b γ ψ x) :=
  (action_meas b γ hp x).stronglyMeasurable.integral_prod_right'.measurable

theorem swing_eq (γ : ℝ) (ψ : Velocity → ℝ) (x : Velocity) (p : Pair) (σ : Direction) :
    swing γ ψ x p σ = speed p^γ * (ψ (p.1+shift p σ-x) - ψ (p.1-x)) := by
  rw [swing,move,gain,outgoing_shift]

theorem action_eq (b : Angular) (γ : ℝ) (ψ : Velocity → ℝ) (x : Velocity)
    (p : Pair) (σ : Direction) :
    action b γ ψ x p σ = full b γ (p,σ) * move ψ x p σ := by
  by_cases h : speed p = 0
  · have he : move ψ x p σ = 0 := by simp [move,gain,outgoing_shift,shift,h]
    simp [action,swing,he]
  rw [full_eq h,action,swing,cosine,dot]
  ring

theorem swing_bound (hp : Probe r ψ) (x : Velocity) (p : Pair) (σ : Direction)
    (γ : ℝ) : |swing γ ψ x p σ| ≤ (fee γ p/r)*bend (incoming p) σ := by
  have hr := hp.radius
  have hs := speed_nonneg p
  rw [swing_eq,abs_mul,abs_of_nonneg (Real.rpow_nonneg hs _)]
  rcases hs.eq_or_lt with hz|hz
  · simp [shift,← hz]
    exact mul_nonneg (div_nonneg (fee_nn _ _) hr.le) (bend_nn _ _)
  have h := hp.lip (p.1+shift p σ-x) (p.1-x)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at h
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs γ)).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bend_shift p σ) (by norm_num : (0:ℝ) ≤ 2)) hr.le)
    (Real.rpow_nonneg hs γ)).trans_eq ?_
  rw [fee,Real.rpow_add_one hz.ne']
  ring

theorem Charges.action_expected (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (γ : ℝ) (x : Velocity) (p : Pair) :
    Expected surface (fun σ => |action b γ ψ x p σ|) (fee γ p/r * G) := by
  refine ((hb.linear (incoming p)).scale (div_nonneg (fee_nn γ p) hp.radius.le)).mono
    (((action_meas b γ hp x).comp (measurable_const.prodMk measurable_id)).abs)
    (fun _ => abs_nonneg _) ?_
  intro σ
  rw [action,abs_mul,abs_of_nonneg (b.nonneg _),mul_left_comm (fee γ p/r)]
  exact mul_le_mul_of_nonneg_left (swing_bound hp x p σ γ) (b.nonneg _)

theorem Charges.effect_bound (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (γ : ℝ) (x : Velocity) (p : Pair) :
    |effect b γ ψ x p| ≤ fee γ p/r * G :=
  abs_integral_le_integral_abs.trans (hb.action_expected hp γ x p).le

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
