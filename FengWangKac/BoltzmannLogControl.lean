import FengWangKac.BoltzmannLocalTheorem
import FengWangKac.Initial

/-! # Logarithmic regularity on bounded energy sets -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open scoped ContDiff

def pairSize (p : Pair) := 1 + energy p

theorem pairSize_one (p : Pair) : 1 ≤ pairSize p := le_add_of_nonneg_right (energy_nonneg _)

theorem pairSize_pos (p : Pair) : 0 < pairSize p := one_pos.trans_le (pairSize_one _)

theorem pairSize_left (p : Pair) : linearEnergy p.1 ≤ pairSize p :=
  add_le_add le_rfl (le_add_of_nonneg_right (sq_nonneg _))

theorem pairSize_right (p : Pair) : linearEnergy p.2 ≤ pairSize p :=
  add_le_add le_rfl (le_add_of_nonneg_left (sq_nonneg _))

@[simp] theorem pairSize_outgoing (p : Pair) (σ : Direction) :
    pairSize (outgoing p σ) = pairSize p := by simp [pairSize]

@[simp] theorem pairSize_swap (p : Pair) : pairSize p.swap = pairSize p := by
  simp [pairSize,energy,add_comm]

def energyBall (R : ℝ) := {v : Velocity | linearEnergy v ≤ R}

theorem energyBall_convex (hR : 1 ≤ R) : Convex ℝ (energyBall R) := by
  have he : energyBall R = Metric.closedBall (0:Velocity) (√(R-1)) := by
    ext v
    rw [energyBall,mem_setOf_eq,linearEnergy,Metric.mem_closedBall,dist_zero_right,
      Real.le_sqrt (norm_nonneg _) (sub_nonneg.mpr hR)]
    constructor <;> intro h <;> linarith
  rw [he]
  exact convex_closedBall _ _

/-- A first derivative bound and a Lipschitz bound on the log derivative.
These are meaningful also for locally Lipschitz gradients. -/
structure LogControl (f : Velocity → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  diff : Differentiable ℝ (logDensity f)
  first : ∀ v, ‖fderiv ℝ (logDensity f) v‖ ≤ L * bracket v
  variation : ∀ R : ℝ, 1 ≤ R → ∀ v ∈ energyBall R, ∀ w ∈ energyBall R,
    ‖fderiv ℝ (logDensity f) v - fderiv ℝ (logDensity f) w‖ ≤ L * R * ‖v-w‖

structure LogSlice (f : Velocity → ℝ) (c C a A L : ℝ) : Prop where
  density : PositiveDensity f
  bounds : TwoGaussians f c C a A
  logControl : LogControl f L

theorem LogSlice.continuous (hf : LogSlice f c C a A L) : Continuous f := by
  have h : (fun v => exp (logDensity f v)) = f :=
    funext fun v => Real.exp_log (hf.density.pos v)
  rw [← h]
  exact Real.continuous_exp.comp hf.logControl.diff.continuous

theorem LogControl.of_second (hL : 0 ≤ L) (hs : ContDiff ℝ 2 (logDensity f))
    (h₁ : ∀ v, ‖fderiv ℝ (logDensity f) v‖ ≤ L * bracket v)
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ L * bracket v^2) :
    LogControl f L := by
  refine ⟨hL,hs.differentiable (by norm_num),h₁,?_⟩
  intro R hR v hv w hw
  have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  refine (energyBall_convex hR).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z hz => (h₂ z).trans ?_) hw hv
  rw [bracket_sq]
  exact mul_le_mul_of_nonneg_left hz hL

end FengWangKac.Boltzmann
