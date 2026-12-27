import FengWangKac.BoltzmannShellMean

/-! # The square root gain in the error from changing the masks -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

variable {J : Pair → ℝ}

theorem perParticle_sum (J : Pair → ℝ) (V : Configuration n) :
    perParticle J V = normalization n * pairs (fun i j => J (extract i j V)) := by
  rw [perParticle,pairAverage,normalization,mul_assoc]

theorem mask_price_stat (hn : 2 ≤ n) (hD : 0 ≤ D)
    (hb : ∀ i j, c - β i j V ∈ Icc 0 D) (hj : ∀ p, |J p| ≤ A * closePair ρ p) :
    |c * perParticle J V - maskedMean β J V| ≤ D * A * perParticle (closePair ρ) V := by
  rw [perParticle_sum,maskedMean,mul_left_comm c,← mul_sub,abs_mul,
    abs_of_pos (normalization_pos hn),perParticle_sum,mul_left_comm (D*A)]
  apply mul_le_mul_of_nonneg_left _ (normalization_pos hn).le
  rw [pairs_mul _ c,← pairs_sub,pairs_mul _ (D*A),← Real.norm_eq_abs]
  apply pairs_norm
  intro i j _
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (hb i j).1,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hb i j).2 (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hj _) hD)

theorem mask_cost_factor (hn : 0 < n) (hr : 0 < r) (he : 1 ≤ (n:ℝ)*r^16)
    (hA : 0 ≤ A) :
    2/(n*r^10) * (A/r^4) * 2 ≤ 4*A*r^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  calc
    _ = 4*A*r^2 / (n*r^16) := by field_simp; ring
    _ ≤ _ := div_le_self (by positivity) he

def maskError (ρ τ : ℝ) (W : Rate) (f : Velocity → ℝ) (V : Configuration n) :=
  crowdWeight ρ τ V * perParticle (excess W f) V - maskedMean (crowdMask ρ τ) (excess W f) V

theorem SoftPart.mask_error_of_input (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : ShellInput W b f a m L) (hr : 0 < r) (hu : r ≤ 1)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16) (V : Configuration n) :
    |maskError (r^4) (r^10) W f V| ≤ 4*shellFactor m L b.betaTwo*r^2 *
      (crowded (r^4) (r^10)).indicator (ballMass (r^4)) V := by
  by_cases hv : V ∈ crowded (r^4) (r^10)
  · rw [indicator_of_mem hv]
    have hb (i j : Fin n) := crowd_price (by positivity : 0 < r^10) (r^4) V i j
    simp_rw [indicator_of_mem hv] at hb
    have hi := h.shell_kernel_of_input hs hf (by positivity) (pow_le_one₀ hr.le hu)
    have ha := shellFactor_nonneg m L b.second_pos.le
    refine (mask_price_stat hn (by positivity) hb hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (perParticle_close hn _ _) (by positivity)).trans ?_
    rw [← mul_assoc _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (mask_cost_factor (by omega) hr he ha)
      (ballMass_bounds (by omega) _ _).1
  have ht : 0 < r^10 := by positivity
  simp [maskError,crowdWeight_zero ht hv,maskedMean,pairs,crowdMask_zero ht hv,hv]

theorem SoftPart.mask_price_of_input (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : ShellInput W b f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F) (fun V => |maskError (r^4) (r^10) W f V|)
      (5*shellFactor m L b.betaTwo*r^2 * entropyScale F f) := by
  have hp := shellFactor_nonneg m L b.second_pos.le
  have hi := (hf.rare hr (by omega) he hF).scale
    (by positivity : 0 ≤ 4*shellFactor m L b.betaTwo*r^2)
  have hm : Measurable (fun V : Configuration n => maskError (r^4) (r^10) W f V) := by
    have hh := measurable_excess hf.density hf.continuous.measurable W
    have hu : Measurable (crowdWeight (n := n) (r^4) (r^10)) :=
      measurable_const.min (measurable_const.max
        (((ballMass_measurable _).div_const _).sub measurable_const))
    have hb (i j : Fin n) : Measurable (crowdMask (r^4) (r^10) i j) :=
      measurable_const.min (measurable_const.max
        (((occupancy_measurable _ _).div_const _).sub measurable_const))
    have hX := fun i j : Fin n => hh.comp (continuous_extract i j).measurable
    simp only [maskError,perParticle_sum,maskedMean,← Sums.sum_edges]
    exact (hu.mul (measurable_const.mul (Finset.measurable_sum _ fun e _ =>
      hX e.1 e.2))).sub (measurable_const.mul (Finset.measurable_sum _ fun e _ =>
        (hb e.1 e.2).mul (hX e.1 e.2)))
  exact (hi.mono hm.abs (fun _ => abs_nonneg _) (h.mask_error_of_input hs hf hr.pos hr.small hn he)).trans
    (le_of_eq (by ring))

theorem SoftPart.mask_error (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : RegularSlice f a m L) (hr : 0 < r) (hu : r ≤ 1)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16) (V : Configuration n) :
    |maskError (r^4) (r^10) W f V| ≤ 4*shellFactor m L b.betaTwo*r^2 *
      (crowded (r^4) (r^10)).indicator (ballMass (r^4)) V :=
  SoftPart.mask_error_of_input h hs (hf.shellInput h) hr hu hn he V

theorem SoftPart.mask_price (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : RegularSlice f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F) (fun V => |maskError (r^4) (r^10) W f V|)
      (5*shellFactor m L b.betaTwo*r^2 * entropyScale F f) :=
  SoftPart.mask_price_of_input h hs (hf.shellInput h) hr hn he hF

end FengWangKac.Boltzmann
