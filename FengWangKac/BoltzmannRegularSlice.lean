import FengWangKac.BoltzmannSoftTaylor
import FengWangKac.BoltzmannThermalTest

/-! # Positive twice differentiable perturbations of a single Maxwellian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

def relativeProfile (a : ℝ) (f : Velocity → ℝ) (v : Velocity) := f v / thermal a 0 v

structure RegularSlice (f : Velocity → ℝ) (a m L : ℝ) : Prop where
  temperature : 0 < a
  floor : 0 < m
  mass : ∫ v, f v = 1
  lower : ∀ v, m ≤ relativeProfile a f v
  regular : TestBound (relativeProfile a f) L

namespace RegularSlice

theorem profile_pos (h : RegularSlice f a m L) (v : Velocity) : 0 < relativeProfile a f v :=
  h.floor.trans_le (h.lower v)

theorem upper (h : RegularSlice f a m L) (v : Velocity) : relativeProfile a f v ≤ L :=
  (le_abs_self _).trans (h.regular.value v)

theorem bound_pos (h : RegularSlice f a m L) : 0 < L :=
  (h.profile_pos 0).trans_le (h.upper 0)

theorem factor (h : RegularSlice f a m L) (v : Velocity) :
    f v = thermal a 0 v * relativeProfile a f v :=
  (mul_div_cancel₀ _ ((thermal_density h.temperature 0).pos v).ne').symm

theorem density (h : RegularSlice f a m L) : PositiveDensity f :=
  ⟨fun v => (mul_pos ((thermal_density h.temperature 0).pos v) (h.profile_pos v)).trans_eq
    (h.factor v).symm,h.mass⟩

theorem continuous (h : RegularSlice f a m L) : Continuous f := by
  have he : f = fun v => thermal a 0 v * relativeProfile a f v := funext h.factor
  rw [he]
  exact (continuous_thermal a 0).mul h.regular.smooth.continuous

theorem bounds (h : RegularSlice f a m L) : TwoGaussians f (thermalScale a * m)
    (thermalScale a * L) (1/(2*a)) (1/(2*a)) := by
  have hp := thermalScale_pos h.temperature
  have ha := h.temperature
  refine ⟨mul_pos hp h.floor,mul_pos hp h.bound_pos,by positivity,by positivity,?_,?_⟩
  · intro v
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left (h.lower v)
      ((thermal_density ha 0).pos v).le) (h.factor v).symm.le)
    rw [thermal,sub_zero,bell,bell]
    ring
  intro v
  refine (h.factor v).trans_le ((mul_le_mul_of_nonneg_left (h.upper v)
    ((thermal_density ha 0).pos v).le).trans_eq ?_)
  rw [thermal,sub_zero,bell,bell]
  ring

theorem datum (h : RegularSlice f a m L) :
    GaussianDatum f (thermalScale a * L) (1/(2*a)) :=
  ⟨h.bounds.upper_pos,h.bounds.decay,h.density.integrable,h.mass,
    ae_of_all _ fun v => ⟨(h.density.pos v).le,h.bounds.upper v⟩⟩

theorem pair_lower (h : RegularSlice f a m L) (p : Pair) :
    m^2 ≤ product (relativeProfile a f) (relativeProfile a f) p := by
  rw [sq]
  exact mul_le_mul (h.lower _) (h.lower _) h.floor.le (h.profile_pos _).le

theorem product_eq (h : RegularSlice f a m L) (p : Pair) :
    product f f p = product (thermal a 0) (thermal a 0) p *
      product (relativeProfile a f) (relativeProfile a f) p := by
  rw [product,h.factor p.1,h.factor p.2,product,product]
  ring

theorem ratio_eq (h : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    gainRatio f (p,σ) = gainRatio (relativeProfile a f) (p,σ) := by
  rw [gainRatio,gainRatio,after,before,h.product_eq,h.product_eq,
    thermal_equilibrium a 0 p σ]
  exact mul_div_mul_left _ _ (product_pos (thermal_density h.temperature 0) p).ne'

end RegularSlice

end FengWangKac.Boltzmann
