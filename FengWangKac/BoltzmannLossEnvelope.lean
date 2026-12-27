import FengWangKac.BoltzmannGainMarginal

/-! # A Gaussian-integrable lower bound on every reflected collision component -/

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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

theorem linearEnergy_one (v : Velocity) : 1 ≤ linearEnergy v :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem linearEnergy_pos (v : Velocity) : 0 < linearEnergy v :=
  one_pos.trans_le (linearEnergy_one v)

theorem pairSize_mul (v w : Velocity) :
    pairSize (v,w) ≤ linearEnergy v * linearEnergy w := by
  simp only [pairSize,energy,linearEnergy]
  linarith only [mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]

theorem TwoGaussians.linear_upper (h : TwoGaussians f c C a A) (w : Velocity) :
    linearEnergy w * f w ≤ C*(1+2/a)*exp (-(a/2)*‖w‖^2) := by
  have hh := pairBell_size h.decay (0,w)
  simp only [pairBell,pairSize,energy,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add] at hh
  refine (mul_le_mul_of_nonneg_left (h.upper w) (linearEnergy_pos w).le).trans ?_
  rw [bell,mul_left_comm,mul_assoc C,mul_comm (linearEnergy w)]
  exact mul_le_mul_of_nonneg_left hh h.upper_pos.le

theorem radialBell_le (ha : 0 < a) (hγ : VerySoft γ) (v w : Velocity) :
    exp (-a*‖w‖^2) * radialFactor γ ‖v-w‖ ≤ fluxEnvelope a v w := by
  rcases le_total 1 ‖v-w‖ with h | h
  · exact (mul_le_of_le_one_right (exp_pos _).le (radialFactor_above hγ h)).trans
      (gaussian_le_fluxEnvelope _ _ _)
  have he : exp (-a*‖w‖^2) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
  refine (mul_le_of_le_one_left (radialFactor_nonneg γ (norm_nonneg _)) he).trans ?_
  have hx : v-w ∈ Metric.closedBall (0:Velocity) 1 := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  rw [fluxEnvelope,fluxSingularity,indicator_of_mem hx]
  refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
  simpa only [one_rpow,one_mul] using radialFactor_small hγ.1.le (norm_nonneg _) h

def lossScale (L C a B : ℝ) := 3*L*(C*(1+2/a))*B

theorem LogSlice.loss_bound (h : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (v w : Velocity) :
    -densityExcess W f (v,w) ≤
      f v*(lossScale L C a b.betaTwo*linearEnergy v)*fluxEnvelope (a/2) v w := by
  have hp := (h.density.pos v).le
  have hq := (h.density.pos w).le
  have hl := h.logControl.nonneg
  have ht := b.second_pos
  have hv := linearEnergy_pos v
  have hc := h.bounds.upper_pos
  have ha := h.bounds.decay
  have hr := radialFactor_nonneg γ (norm_nonneg (v-w))
  have he := angularEnergy_nonneg W (v,w)
  have hx := (neg_le.mp (h.gain_below hb hw (v,w)))
  rw [densityExcess,← neg_mul]
  refine (mul_le_mul_of_nonneg_right hx (product_pos h.density _).le).trans ?_
  have hi := mul_le_mul (pairSize_mul v w) (angularEnergy_le hb hw (v,w)) he
    (mul_nonneg hv.le (linearEnergy_pos _).le)
  have hh := mul_le_mul_of_nonneg_right (h.bounds.linear_upper w) hr
  have hy := mul_le_mul_of_nonneg_left (radialBell_le (half_pos ha) hγ v w)
    (by positivity : 0 ≤ C*(1+2/a))
  simp only [speed,relative] at hi
  simp only [lossScale,product]
  linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 3*L*f v*f w),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3*L*f v*b.betaTwo*linearEnergy v),
    mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 3*L*f v*b.betaTwo*linearEnergy v)]

end FengWangKac.Boltzmann
