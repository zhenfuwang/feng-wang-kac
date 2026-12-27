import FengWangKac.BoltzmannPacketIndex

/-! # Choosing short times and balancing the number of newly formed pairs -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}

def observation (γ δ : ℝ) (n : ℕ) :=
  if n = 0 then 1 else δ * radius n ^ 6 / ((n:ℝ)*intensity γ (radius n))

theorem observation_pos (γ : ℝ) (hd : 0 < δ) (n : ℕ) : 0 < observation γ δ n := by
  have := intensity_pos γ (radius_pos n)
  have := radius_pos n
  unfold observation
  split
  · exact one_pos
  · positivity

theorem balance (γ δ : ℝ) (hn : 0 < n) :
    (n:ℝ)*(observation γ δ n * intensity γ (radius n)) = δ * radius n ^ 6 := by
  rw [observation,if_neg hn.ne']
  have := intensity_pos γ (radius_pos n)
  field_simp

theorem observation_lower (hγ : γ ≤ 0) (hd : 0 < δ) :
    ∀ᶠ n in atTop, exp (-16*1000^2*radius n ^ 2) ≤ observation γ δ n := by
  have h := ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp radius_top).const_mul_atTop hd
  filter_upwards [eventually_gt_atTop 0,h.eventually (eventually_ge_atTop 1)] with n hn hr
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb := intensity_pos γ (radius_pos n)
  calc
    _ ≤ exp (-log n) := exp_le_exp.mpr (by linarith only [radius_lower n])
    _ = (n:ℝ)⁻¹ := by rw [Real.exp_neg,exp_log hp]
    _ ≤ _ := by
      rw [observation,if_neg hn.ne',le_div_iff₀ (by positivity),← mul_assoc,inv_mul_cancel₀ hp.ne',
        one_mul]
      exact (intensity_le hγ (radius_one n)).trans hr

theorem observation_upper (hγ : VerySoft γ) (hd : δ ≤ 1) :
    ∀ᶠ n in atTop, observation γ δ n ≤ exp (8/3*radius n ^ 2 - log n) := by
  have h := polynomial_absorb 9 1 (show (0:ℝ) < 2/3 by norm_num) one_pos
  filter_upwards [eventually_gt_atTop 0,radius_top.eventually h] with n hn hr
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb := intensity_pos γ (radius_pos n)
  have hu := radius_pos n
  change 1*radius n ^ 9 * exp (-(2/3)*radius n ^ 2) ≤ 1 at hr
  rw [one_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at hr
  rw [observation,if_neg hn.ne',div_le_iff₀ (by positivity),mul_comm (n:ℝ),← mul_assoc,
    mul_right_comm,exp_sub,exp_log hp,div_mul_cancel₀ _ hp.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (intensity_lower hγ (radius_one n)) (exp_pos _).le)
  rw [← mul_div_assoc,← exp_add,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  convert le_trans (mul_le_of_le_one_left (by positivity : 0 ≤ radius n ^ 9) hd) hr using 1
  ring_nf

theorem observation_window (hγ : VerySoft γ) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ n in atTop, observation γ δ n ∈ window (radius n) := by
  filter_upwards [observation_lower hγ.nonpos hd.1,observation_upper hγ hd.2,radius_upper]
    with n hl hu hr
  exact ⟨hl,hu.trans (exp_le_exp.mpr (by nlinarith))⟩

theorem observation_power (hγ : VerySoft γ) (hd : δ ≤ 1) :
    ∀ᶠ n in atTop, observation γ δ n ≤ (n:ℝ)^((-5:ℝ)/6) := by
  filter_upwards [eventually_gt_atTop 0,observation_upper hγ hd,radius_upper] with n hn hu hr
  rw [rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  exact hu.trans (exp_le_exp.mpr (by linarith))

theorem observation_zero (hγ : VerySoft γ) (hd : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto (observation γ δ) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (show (0:ℝ) < 5/6 by norm_num)).comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n => (observation_pos γ hd.1 n).le)
    (by simpa only [Function.comp_def,neg_div] using observation_power hγ hd.2)

theorem observation_refined (hγ : γ ≤ 0) (hd : δ ≤ 1) :
    ∀ᶠ n in atTop, observation γ δ n ≤ (log n)^((6-γ)/2) * (n:ℝ)^((-7:ℝ)/8) := by
  filter_upwards [eventually_gt_atTop 0,radius_upper] with n hn hr
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb := intensity_pos γ (radius_pos n)
  have hu := radius_pos n
  have he : 0 ≤ (6-γ)/2 := by linarith
  calc
    _ ≤ radius n ^ (6-γ) * exp (2*radius n ^ 2 - log n) := by
      rw [observation,if_neg hn.ne',div_le_iff₀ (by positivity),intensity_eq,Real.rpow_sub hu,
        exp_sub,exp_log hp,neg_mul,Real.exp_neg,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
      have hx := rpow_pos_of_pos hu γ
      field_simp
      exact hd
    _ = (radius n ^ 2) ^ ((6-γ)/2) * exp (2*radius n ^ 2 - log n) := by
      rw [← Real.rpow_natCast_mul hu.le,show ((2:ℕ):ℝ)*((6-γ)/2) = 6-γ by push_cast; ring]
    _ ≤ _ := by
      rw [rpow_def_of_pos hp]
      exact mul_le_mul (Real.rpow_le_rpow (sq_nonneg _) (by nlinarith) he)
        (exp_le_exp.mpr (by linarith)) (exp_pos _).le
        (Real.rpow_nonneg (by nlinarith) _)

end Packets

end FengWangKac.Boltzmann
